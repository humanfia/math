import Submission.ForestRotation
import Submission.Noninterlacing

namespace Submission.ForestContour

open scoped Classical Finset

variable {α V : Type*}

/-!
The boundary permutation of a plane forest is cyclic on each connected
component.  This file cuts every such cycle at an arbitrary, but canonical,
finite-type index and thereby turns all boundary darts into one linear order.
The construction is deliberately independent of the later geometric argument:
the latter only has to say where a non-tree edge enters the appropriate
boundary cycle.
-/

/-- The finite orbit of `x` under `f`. -/
noncomputable def orbitFinset [Fintype α] (f : Equiv.Perm α) (x : α) : Finset α :=
  Finset.univ.filter fun y => f.SameCycle x y

@[simp]
lemma mem_orbitFinset [Fintype α] (f : Equiv.Perm α) (x y : α) :
    y ∈ orbitFinset f x ↔ f.SameCycle x y := by
  simp [orbitFinset]

lemma orbitFinset_nonempty [Fintype α] (f : Equiv.Perm α) (x : α) :
    (orbitFinset f x).Nonempty :=
  ⟨x, by
    rw [mem_orbitFinset]⟩

lemma orbitFinset_eq_of_sameCycle
    [Fintype α] (f : Equiv.Perm α) {x y : α}
    (hxy : f.SameCycle x y) :
    orbitFinset f x = orbitFinset f y := by
  ext z
  simp only [mem_orbitFinset]
  constructor
  · exact fun hxz => hxy.symm.trans hxz
  · exact fun hyz => hxy.trans hyz

/-- An arbitrary finite index used solely to choose one cut in each orbit. -/
noncomputable def finiteIndex [Fintype α] : α ≃ Fin (Fintype.card α) :=
  Fintype.equivFin α

/-- The least ambient finite index attained by the orbit of `x`. -/
noncomputable def orbitRootIndex [Fintype α]
    (f : Equiv.Perm α) (x : α) : Fin (Fintype.card α) :=
  ((orbitFinset f x).image (finiteIndex (α := α))).min'
    ((orbitFinset_nonempty f x).image _)

lemma orbitRootIndex_eq_of_sameCycle
    [Fintype α] (f : Equiv.Perm α) {x y : α}
    (hxy : f.SameCycle x y) :
    orbitRootIndex f x = orbitRootIndex f y := by
  simp only [orbitRootIndex, orbitFinset_eq_of_sameCycle f hxy]

/-- The chosen root of the finite orbit containing `x`. -/
noncomputable def orbitRoot [Fintype α]
    (f : Equiv.Perm α) (x : α) : α :=
  (finiteIndex (α := α)).symm (orbitRootIndex f x)

lemma orbitRoot_sameCycle
    [Fintype α] (f : Equiv.Perm α) (x : α) :
    f.SameCycle (orbitRoot f x) x := by
  have hmem :
      orbitRootIndex f x ∈
        (orbitFinset f x).image (finiteIndex (α := α)) :=
    Finset.min'_mem _ _
  obtain ⟨y, hyOrbit, hyIndex⟩ := Finset.mem_image.1 hmem
  have hyRoot : y = orbitRoot f x := by
    apply (finiteIndex (α := α)).injective
    simpa [orbitRoot] using hyIndex
  subst y
  exact (mem_orbitFinset f x (orbitRoot f x)).1 hyOrbit |>.symm

lemma orbitRoot_eq_of_sameCycle
    [Fintype α] (f : Equiv.Perm α) {x y : α}
    (hxy : f.SameCycle x y) :
    orbitRoot f x = orbitRoot f y := by
  simp only [orbitRoot, orbitRootIndex_eq_of_sameCycle f hxy]

/-- The first nonnegative iterate carrying the selected orbit root to `x`. -/
noncomputable def orbitRank [Fintype α]
    (f : Equiv.Perm α) (x : α) : ℕ :=
  Nat.find (orbitRoot_sameCycle f x).exists_nat_pow_eq

lemma pow_orbitRank_orbitRoot
    [Fintype α] (f : Equiv.Perm α) (x : α) :
    (f ^ orbitRank f x) (orbitRoot f x) = x :=
  Nat.find_spec (orbitRoot_sameCycle f x).exists_nat_pow_eq

/-- The root/rank coordinates distinguish all elements of a finite
permutation. -/
lemma orbitKey_injective [Fintype α] (f : Equiv.Perm α) :
    Function.Injective
      (fun x : α =>
        toLex (orbitRootIndex f x, orbitRank f x)) := by
  intro x y hxy
  have hpair :
      (orbitRootIndex f x, orbitRank f x) =
        (orbitRootIndex f y, orbitRank f y) :=
    congrArg ofLex hxy
  have hrootIndex :
      orbitRootIndex f x = orbitRootIndex f y :=
    congrArg Prod.fst hpair
  have hrank :
      orbitRank f x = orbitRank f y :=
    congrArg Prod.snd hpair
  have hroot :
      orbitRoot f x = orbitRoot f y := by
    simp only [orbitRoot, hrootIndex]
  calc
    x = (f ^ orbitRank f x) (orbitRoot f x) :=
      (pow_orbitRank_orbitRoot f x).symm
    _ = (f ^ orbitRank f y) (orbitRoot f y) := by
      rw [hrank, hroot]
    _ = y := pow_orbitRank_orbitRoot f y

/-- Linearize the cycles of a finite permutation, keeping every cycle in
its forward cyclic order after its selected cut. -/
@[reducible] noncomputable def orbitLinearOrder [Fintype α]
    (f : Equiv.Perm α) : LinearOrder α :=
  LinearOrder.lift'
    (fun x : α => toLex (orbitRootIndex f x, orbitRank f x))
    (orbitKey_injective f)

/-- Turn two distinct points of a finite linear order into an unordered
chord. -/
def chordOfPair [LinearOrder α] (x y : α) (hxy : x ≠ y) :
    Submission.Noninterlacing.Chord α :=
  if h : x < y then
    ⟨x, y, h⟩
  else
    ⟨y, x, lt_of_le_of_ne (le_of_not_gt h) hxy.symm⟩

lemma chordOfPair_endpoints [LinearOrder α] (x y : α) (hxy : x ≠ y) :
    s((chordOfPair x y hxy).lo, (chordOfPair x y hxy).hi) = s(x, y) := by
  by_cases h : x < y
  · simp [chordOfPair, h]
  · simp [chordOfPair, h, Sym2.eq_swap]

lemma chordOfPair_map_endpoints [LinearOrder α]
    (x y : α) (hxy : x ≠ y) (vertex : α → V) :
    s(vertex (chordOfPair x y hxy).lo,
        vertex (chordOfPair x y hxy).hi) =
      s(vertex x, vertex y) := by
  have h := congrArg (Sym2.map vertex) (chordOfPair_endpoints x y hxy)
  simpa using h

lemma chordOfPair_vertex_ne [LinearOrder α]
    (x y : α) (hxy : x ≠ y) (vertex : α → V)
    (hvertex : vertex x ≠ vertex y) :
    vertex (chordOfPair x y hxy).lo ≠
      vertex (chordOfPair x y hxy).hi := by
  by_cases h : x < y
  · simpa [chordOfPair, h] using hvertex
  · simpa [chordOfPair, h] using hvertex.symm

section ForestAttachments

variable [Fintype V] {E : Finset (Sym2 V)}

/-- The endpoints of every non-tree input edge are connected in the chosen
spanning forest. -/
lemma forest_reachable_out
    (T : Submission.SpanningForest.Selection V E)
    {e : Sym2 V} (heE : e ∈ E) (heDiag : ¬e.IsDiag) :
    T.graph.Reachable e.out.1 e.out.2 := by
  have hne : e.out.1 ≠ e.out.2 := by
    intro h
    apply heDiag
    rw [← e.out_eq, Sym2.mk_isDiag_iff]
    exact h
  have hadj :
      (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).Adj
        e.out.1 e.out.2 := by
    rw [SimpleGraph.fromEdgeSet_adj]
    exact ⟨by simpa [Sym2.mk, e.out_eq] using heE, hne⟩
  rw [T.reachable_eq]
  exact hadj.reachable

/-- A chosen forest dart leaving the first endpoint of a non-tree edge. -/
noncomputable def firstEndpointDart
    (T : Submission.SpanningForest.Selection V E)
    (hdiag : ∀ e ∈ E, ¬e.IsDiag)
    (e : ↥(E \ T.graph.edgeFinset)) : T.graph.Dart := by
  have heE : e.1 ∈ E := (Finset.mem_sdiff.1 e.2).1
  have hreach :=
    forest_reachable_out T heE (hdiag e.1 heE)
  have hne : e.1.out.1 ≠ e.1.out.2 := by
    intro h
    apply hdiag e.1 heE
    rw [← e.1.out_eq, Sym2.mk_isDiag_iff]
    exact h
  exact
    T.graph.dartOfNeighborSet e.1.out.1
      (Classical.choice
        (SimpleGraph.Reachable.nonempty_neighborSet_left
          (G := T.graph) (u := e.1.out.1) (v := e.1.out.2)
          hne hreach).to_subtype)

/-- A chosen forest dart leaving the second endpoint of a non-tree edge. -/
noncomputable def secondEndpointDart
    (T : Submission.SpanningForest.Selection V E)
    (hdiag : ∀ e ∈ E, ¬e.IsDiag)
    (e : ↥(E \ T.graph.edgeFinset)) : T.graph.Dart := by
  have heE : e.1 ∈ E := (Finset.mem_sdiff.1 e.2).1
  have hreach :=
    forest_reachable_out T heE (hdiag e.1 heE)
  have hne : e.1.out.1 ≠ e.1.out.2 := by
    intro h
    apply hdiag e.1 heE
    rw [← e.1.out_eq, Sym2.mk_isDiag_iff]
    exact h
  exact
    T.graph.dartOfNeighborSet e.1.out.2
      (Classical.choice
        (SimpleGraph.Reachable.nonempty_neighborSet_right
          (G := T.graph) (u := e.1.out.1) (v := e.1.out.2)
          hne hreach).to_subtype)

@[simp]
lemma firstEndpointDart_fst
    (T : Submission.SpanningForest.Selection V E)
    (hdiag : ∀ e ∈ E, ¬e.IsDiag)
    (e : ↥(E \ T.graph.edgeFinset)) :
    (firstEndpointDart T hdiag e).fst = e.1.out.1 := by
  rfl

@[simp]
lemma secondEndpointDart_fst
    (T : Submission.SpanningForest.Selection V E)
    (hdiag : ∀ e ∈ E, ¬e.IsDiag)
    (e : ↥(E \ T.graph.edgeFinset)) :
    (secondEndpointDart T hdiag e).fst = e.1.out.2 := by
  rfl

lemma endpointDarts_ne
    (T : Submission.SpanningForest.Selection V E)
    (hdiag : ∀ e ∈ E, ¬e.IsDiag)
    (e : ↥(E \ T.graph.edgeFinset)) :
    firstEndpointDart T hdiag e ≠ secondEndpointDart T hdiag e := by
  intro h
  have hfst := congrArg (fun d : T.graph.Dart => d.fst) h
  simp only [firstEndpointDart_fst, secondEndpointDart_fst] at hfst
  have heE : e.1 ∈ E := (Finset.mem_sdiff.1 e.2).1
  apply hdiag e.1 heE
  rw [← e.1.out_eq, Sym2.mk_isDiag_iff]
  exact hfst

/-- The finite data that the geometric part of the proof must provide.
The two chosen darts say in which local gaps the two ends of every non-tree
edge enter the forest contour.  The last field is exactly the Jordan
nonalternation assertion, stated after cutting the boundary cycles with
`orbitLinearOrder`. -/
structure Placement
    (T : Submission.SpanningForest.Selection V E)
    (hdiag : ∀ e ∈ E, ¬e.IsDiag) where
  rotation : Submission.ForestRotation.RotationSystem T.graph
  firstCorner : ↥(E \ T.graph.edgeFinset) → T.graph.Dart
  secondCorner : ↥(E \ T.graph.edgeFinset) → T.graph.Dart
  firstCorner_fst : ∀ e, (firstCorner e).fst = e.1.out.1
  secondCorner_fst : ∀ e, (secondCorner e).fst = e.1.out.2
  independently_noninterlacing :
    letI : LinearOrder T.graph.Dart :=
      orbitLinearOrder rotation.boundaryStep
    ∀ e f,
      e ≠ f →
      (∀ v, v ∈ (e.1 : Sym2 V) → v ∉ (f.1 : Sym2 V)) →
      ¬Submission.Noninterlacing.Crosses
        (chordOfPair (firstCorner e) (secondCorner e) <| by
          intro h
          have hfst := congrArg (fun d : T.graph.Dart => d.fst) h
          rw [firstCorner_fst, secondCorner_fst] at hfst
          have heE : e.1 ∈ E := (Finset.mem_sdiff.1 e.2).1
          exact hdiag e.1 heE <| by
            rw [← e.1.out_eq, Sym2.mk_isDiag_iff]
            exact hfst)
        (chordOfPair (firstCorner f) (secondCorner f) <| by
          intro h
          have hfst := congrArg (fun d : T.graph.Dart => d.fst) h
          rw [firstCorner_fst, secondCorner_fst] at hfst
          have hfE : f.1 ∈ E := (Finset.mem_sdiff.1 f.2).1
          exact hdiag f.1 hfE <| by
            rw [← f.1.out_eq, Sym2.mk_isDiag_iff]
            exact hfst)

namespace Placement

variable
    (T : Submission.SpanningForest.Selection V E)
    (hdiag : ∀ e ∈ E, ¬e.IsDiag)

lemma corners_ne (D : Placement T hdiag)
    (e : ↥(E \ T.graph.edgeFinset)) :
    D.firstCorner e ≠ D.secondCorner e := by
  intro h
  have hfst := congrArg (fun d : T.graph.Dart => d.fst) h
  rw [D.firstCorner_fst, D.secondCorner_fst] at hfst
  have heE : e.1 ∈ E := (Finset.mem_sdiff.1 e.2).1
  apply hdiag e.1 heE
  rw [← e.1.out_eq, Sym2.mk_isDiag_iff]
  exact hfst

/-- The chord determined by the two contour gaps of a non-tree edge. -/
noncomputable def chord (D : Placement T hdiag)
    (e : ↥(E \ T.graph.edgeFinset)) :
    @Submission.Noninterlacing.Chord T.graph.Dart
      (orbitLinearOrder D.rotation.boundaryStep).toLT := by
  letI : LinearOrder T.graph.Dart :=
    orbitLinearOrder D.rotation.boundaryStep
  exact chordOfPair (D.firstCorner e) (D.secondCorner e)
    (D.corners_ne T hdiag e)

lemma chord_endpoints (D : Placement T hdiag)
    (e : ↥(E \ T.graph.edgeFinset)) :
    letI : LinearOrder T.graph.Dart :=
      orbitLinearOrder D.rotation.boundaryStep
    (e.1 : Sym2 V) =
      s((D.chord T hdiag e).lo.fst,
        (D.chord T hdiag e).hi.fst) := by
  letI : LinearOrder T.graph.Dart :=
    orbitLinearOrder D.rotation.boundaryStep
  have hmap :=
    chordOfPair_map_endpoints
      (D.firstCorner e) (D.secondCorner e)
      (D.corners_ne T hdiag e) (fun d : T.graph.Dart => d.fst)
  rw [D.firstCorner_fst, D.secondCorner_fst] at hmap
  rw [← e.1.out_eq]
  exact hmap.symm

lemma chord_endpoint_ne (D : Placement T hdiag)
    (e : ↥(E \ T.graph.edgeFinset)) :
    letI : LinearOrder T.graph.Dart :=
      orbitLinearOrder D.rotation.boundaryStep
    (D.chord T hdiag e).lo.fst ≠
      (D.chord T hdiag e).hi.fst := by
  letI : LinearOrder T.graph.Dart :=
    orbitLinearOrder D.rotation.boundaryStep
  apply chordOfPair_vertex_ne
      (D.firstCorner e) (D.secondCorner e)
      (D.corners_ne T hdiag e) (fun d : T.graph.Dart => d.fst)
  rw [D.firstCorner_fst, D.secondCorner_fst]
  intro hout
  have heE : e.1 ∈ E := (Finset.mem_sdiff.1 e.2).1
  apply hdiag e.1 heE
  rw [← e.1.out_eq, Sym2.mk_isDiag_iff]
  exact hout

/-- A geometrically valid placement supplies the independent contour
certificate consumed by the finite counting theorem. -/
noncomputable def certificate (D : Placement T hdiag) :
    Submission.Noninterlacing.IndependentContourCertificate
      V E where
  treeEdges := T.graph.edgeFinset
  treeEdges_subset := T.edgeFinset_subset
  card_treeEdges_le := T.card_edgeFinset_le
  Corner := T.graph.Dart
  cornerFintype := inferInstance
  cornerLinearOrder := orbitLinearOrder D.rotation.boundaryStep
  vertex := fun d : T.graph.Dart => d.fst
  chord := D.chord T hdiag
  chord_endpoints := D.chord_endpoints T hdiag
  endpoint_ne := D.chord_endpoint_ne T hdiag
  card_corners_le :=
    Submission.ForestRotation.card_dart_le_two_mul_card
      T.graph T.acyclic
  independently_noninterlacing := by
    simpa [chord] using D.independently_noninterlacing

end Placement

end ForestAttachments

end Submission.ForestContour
