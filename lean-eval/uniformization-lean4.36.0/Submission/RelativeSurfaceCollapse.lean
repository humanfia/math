/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in `Submission/ThirdParty/LeanPool/LICENSE`.
-/
import Submission.LayerComponentSurface
import Submission.BoundaryComponentCircleC1
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Topology.Homotopy.Equiv

noncomputable section


/-!
# Relative collapse of a boundary-regular surface triangulation

This file turns the finite Radó triangulation of a connected compact layer component into the
relative finite topology needed by the exhaustion argument.  The first local fact is that an
edge shared by two triangles has a genuine plane neighborhood and hence cannot be part of the
intrinsic manifold boundary.
-/

open scoped Manifold
open LeanEval.Topology.ClassificationOfSurfaces

namespace LeanEval.Topology.ClassificationOfSurfaces.TriangleFamily

variable {V : Type*} [DecidableEq V]

/-- The finite graph dual to a family of triangles.  Loops are discarded explicitly by
`SimpleGraph.fromRel`. -/
def dualGraph (F : Finset (Finset V)) : SimpleGraph (Face F) :=
  SimpleGraph.fromRel (FaceAdjacent F)

omit [DecidableEq V] in
theorem dualGraph_adj_iff {F : Finset (Finset V)} {f g : Face F} :
    (dualGraph F).Adj f g ↔ f ≠ g ∧ FaceAdjacent F f g := by
  rw [dualGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hfg, h | h⟩
    · exact ⟨hfg, h⟩
    · exact ⟨hfg, faceAdjacent_symm h⟩
  · rintro ⟨hfg, h⟩
    exact ⟨hfg, Or.inl h⟩

/-- Dual connectivity in the Radó certificate is connectivity of the associated simple graph. -/
theorem dualGraph_connected {F : Finset (Finset V)}
    (hdual : IsDualConnected F) (root : Face F) :
    (dualGraph F).Connected := by
  rw [SimpleGraph.connected_iff]
  constructor
  · intro f g
    rw [SimpleGraph.reachable_eq_reflTransGen]
    have hpath := hdual f g
    apply hpath.lift' id
    intro a b hab
    by_cases heq : a = b
    · subst b
      exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single
        (dualGraph_adj_iff.mpr ⟨heq, hab⟩)
  · exact ⟨root⟩

/-- A shortest dual walk from a face to a fixed root. -/
noncomputable def shortestWalkToRoot {F : Finset (Finset V)}
    (hdual : IsDualConnected F) (root f : Face F) :
    (dualGraph F).Walk f root :=
  Classical.choose ((dualGraph_connected hdual root).exists_path_of_dist f root)

theorem shortestWalkToRoot_length {F : Finset (Finset V)}
    (hdual : IsDualConnected F) (root f : Face F) :
    (shortestWalkToRoot hdual root f).length = (dualGraph F).dist f root :=
  (Classical.choose_spec
    ((dualGraph_connected hdual root).exists_path_of_dist f root)).2

/-- The next face along a shortest walk toward the root. -/
noncomputable def parentFace {F : Finset (Finset V)}
    (hdual : IsDualConnected F) (root f : Face F) : Face F :=
  (shortestWalkToRoot hdual root f).snd

theorem parentFace_adj {F : Finset (Finset V)}
    (hdual : IsDualConnected F) (root f : Face F) (hf : f ≠ root) :
    (dualGraph F).Adj f (parentFace hdual root f) := by
  exact (shortestWalkToRoot hdual root f).adj_snd
    (SimpleGraph.Walk.not_nil_of_ne hf)

/-- The parent relation is well founded, measured by dual-graph distance to the root. -/
theorem parentFace_dist_lt {F : Finset (Finset V)}
    (hdual : IsDualConnected F) (root f : Face F) (hf : f ≠ root) :
    (dualGraph F).dist (parentFace hdual root f) root <
      (dualGraph F).dist f root := by
  let p := shortestWalkToRoot hdual root f
  have hpNotNil : ¬p.Nil := SimpleGraph.Walk.not_nil_of_ne hf
  have hdist : (dualGraph F).dist p.snd root ≤ p.tail.length :=
    SimpleGraph.dist_le p.tail
  have htail : p.tail.length + 1 = p.length :=
    p.length_tail_add_one hpNotNil
  have hlen : p.length = (dualGraph F).dist f root :=
    shortestWalkToRoot_length hdual root f
  change (dualGraph F).dist p.snd root < (dualGraph F).dist f root
  omega

/-- The shared edge selected by the first step toward the root. -/
noncomputable def parentEdge {F : Finset (Finset V)}
    (hdual : IsDualConnected F) (root f : Face F) (hf : f ≠ root) : Finset V :=
  Classical.choose
    ((dualGraph_adj_iff.mp (parentFace_adj hdual root f hf)).2)

theorem parentEdge_card {F : Finset (Finset V)}
    (hdual : IsDualConnected F) (root f : Face F) (hf : f ≠ root) :
    (parentEdge hdual root f hf).card = 2 :=
  (Classical.choose_spec
    ((dualGraph_adj_iff.mp (parentFace_adj hdual root f hf)).2)).1

theorem parentEdge_subset_face {F : Finset (Finset V)}
    (hdual : IsDualConnected F) (root f : Face F) (hf : f ≠ root) :
    parentEdge hdual root f hf ⊆ f.1 :=
  (Classical.choose_spec
    ((dualGraph_adj_iff.mp (parentFace_adj hdual root f hf)).2)).2.1

theorem parentEdge_subset_parent {F : Finset (Finset V)}
    (hdual : IsDualConnected F) (root f : Face F) (hf : f ≠ root) :
    parentEdge hdual root f hf ⊆ (parentFace hdual root f).1 :=
  (Classical.choose_spec
    ((dualGraph_adj_iff.mp (parentFace_adj hdual root f hf)).2)).2.2

/-- A parent edge is incident to exactly its child and parent faces. -/
theorem parentEdge_incidence_eq_two {F : Finset (Finset V)}
    (hdual : IsDualConnected F)
    (hval : ∀ e ∈ TriangleFamily.edges F,
      (F.filter fun t => e ⊆ t).card ≤ 2)
    (root f : Face F) (hf : f ≠ root) :
    (F.filter fun t => parentEdge hdual root f hf ⊆ t).card = 2 := by
  let e := parentEdge hdual root f hf
  let p := parentFace hdual root f
  have hfp : f ≠ p := (parentFace_adj hdual root f hf).ne
  have heEdges : e ∈ TriangleFamily.edges F := by
    rw [TriangleFamily.edges, Finset.mem_biUnion]
    exact ⟨f.1, f.2, Finset.mem_powersetCard.mpr
      ⟨parentEdge_subset_face hdual root f hf,
        parentEdge_card hdual root f hf⟩⟩
  have hfMem : f.1 ∈ F.filter fun t => e ⊆ t :=
    Finset.mem_filter.mpr ⟨f.2, parentEdge_subset_face hdual root f hf⟩
  have hpMem : p.1 ∈ F.filter fun t => e ⊆ t :=
    Finset.mem_filter.mpr ⟨p.2, parentEdge_subset_parent hdual root f hf⟩
  have hlower : 1 < (F.filter fun t => e ⊆ t).card := by
    apply Finset.one_lt_card.mpr
    exact ⟨f.1, hfMem, p.1, hpMem, Subtype.coe_ne_coe.mpr hfp⟩
  have hupper := hval e heEdges
  have heq : (F.filter fun t => e ⊆ t).card = 2 := by omega
  simpa only [e] using heq

/-- All triangles ordered by nondecreasing dual distance from the selected root. -/
noncomputable def collapseOrder {F : Finset (Finset V)}
    (root : Face F) : List (Face F) :=
  (Finset.univ.toList).mergeSort fun f g =>
    decide ((dualGraph F).dist f root ≤ (dualGraph F).dist g root)

omit [DecidableEq V] in
theorem collapseOrder_perm {F : Finset (Finset V)} (root : Face F) :
    (collapseOrder root).Perm Finset.univ.toList := by
  exact List.mergeSort_perm _ _

omit [DecidableEq V] in
theorem collapseOrder_nodup {F : Finset (Finset V)} (root : Face F) :
    (collapseOrder root).Nodup :=
  (collapseOrder_perm root).nodup_iff.mpr
    (Finset.univ : Finset (Face F)).nodup_toList

omit [DecidableEq V] in
theorem collapseOrder_pairwise_rank {F : Finset (Finset V)} (root : Face F) :
    (collapseOrder root).Pairwise fun f g =>
      (dualGraph F).dist f root ≤ (dualGraph F).dist g root := by
  have hpair := List.pairwise_mergeSort
    (l := Finset.univ.toList)
    (le := fun f g : Face F =>
      decide ((dualGraph F).dist f root ≤ (dualGraph F).dist g root))
    (fun a b c hab hbc => by
      simp only [decide_eq_true_eq] at hab hbc ⊢
      omega)
    (fun a b => by
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      omega)
  simpa only [collapseOrder, decide_eq_true_eq] using hpair

/-- Every nonroot face occurs strictly after its parent in the distance-ordered collapse list. -/
theorem parentFace_mem_collapseOrder_prefix {F : Finset (Finset V)}
    (hdual : IsDualConnected F) (root f : Face F) (hf : f ≠ root) :
    parentFace hdual root f ∈
      (collapseOrder root).take ((collapseOrder root).idxOf f) := by
  let l := collapseOrder root
  let p := parentFace hdual root f
  have hfMem : f ∈ l := by
    rw [show l = collapseOrder root by rfl,
      (collapseOrder_perm root).mem_iff]
    simp
  have hpMem : p ∈ l := by
    rw [show l = collapseOrder root by rfl,
      (collapseOrder_perm root).mem_iff]
    simp
  rw [List.mem_take_iff_idxOf_lt hpMem]
  have hfIdx : l.idxOf f < l.length := List.idxOf_lt_length_of_mem hfMem
  have hpIdx : l.idxOf p < l.length := List.idxOf_lt_length_of_mem hpMem
  have hpRank : (dualGraph F).dist p root < (dualGraph F).dist f root :=
    parentFace_dist_lt hdual root f hf
  by_contra hnot
  have hge : l.idxOf f ≤ l.idxOf p := Nat.le_of_not_gt hnot
  rcases hge.eq_or_lt with heq | hlt
  · have hfp : f = p := by
      have hfin : (⟨l.idxOf f, hfIdx⟩ : Fin l.length) =
          ⟨l.idxOf p, hpIdx⟩ := Fin.ext heq
      calc
        f = l.get ⟨l.idxOf f, hfIdx⟩ := (List.getElem_idxOf hfIdx).symm
        _ = l.get ⟨l.idxOf p, hpIdx⟩ := congrArg l.get hfin
        _ = p := List.getElem_idxOf hpIdx
    exact (parentFace_adj hdual root f hf).ne hfp
  · have hrel := (collapseOrder_pairwise_rank root).rel_get_of_lt
        (a := ⟨l.idxOf f, hfIdx⟩) (b := ⟨l.idxOf p, hpIdx⟩) hlt
    change (dualGraph F).dist l[l.idxOf f] root ≤
      (dualGraph F).dist l[l.idxOf p] root at hrel
    rw [List.getElem_idxOf hfIdx, List.getElem_idxOf hpIdx] at hrel
    omega

/-- The finite combinatorial data needed to collapse a triangulated connected surface from an
exposed boundary edge.  The root edge is incident only to the root triangle; all other paired
edges point one step toward the root in the dual graph. -/
structure RootedCollapseData (F : Finset (Finset V)) where
  root : Face F
  rootEdge : Finset V
  face_card : ∀ t ∈ F, t.card = 3
  rootEdge_card : rootEdge.card = 2
  rootEdge_subset : rootEdge ⊆ root.1
  rootEdge_incidence : (F.filter fun t => rootEdge ⊆ t).card = 1
  edge_valence : ∀ e ∈ TriangleFamily.edges F,
    (F.filter fun t => e ⊆ t).card ≤ 2
  dual_connected : IsDualConnected F

/-- The edge paired with a triangle in the rooted dual-tree collapse. -/
noncomputable def RootedCollapseData.pairedEdge
    {F : Finset (Finset V)} (D : RootedCollapseData F) (f : Face F) : Finset V :=
  if hf : f = D.root then D.rootEdge
  else parentEdge D.dual_connected D.root f hf

theorem RootedCollapseData.pairedEdge_card
    {F : Finset (Finset V)} (D : RootedCollapseData F) (f : Face F) :
    (D.pairedEdge f).card = 2 := by
  by_cases hf : f = D.root
  · simp [RootedCollapseData.pairedEdge, hf, D.rootEdge_card]
  · simp [RootedCollapseData.pairedEdge, hf,
      parentEdge_card D.dual_connected D.root f hf]

theorem RootedCollapseData.pairedEdge_subset
    {F : Finset (Finset V)} (D : RootedCollapseData F) (f : Face F) :
    D.pairedEdge f ⊆ f.1 := by
  by_cases hf : f = D.root
  · simpa [RootedCollapseData.pairedEdge, hf] using D.rootEdge_subset
  · simp [RootedCollapseData.pairedEdge, hf,
      parentEdge_subset_face D.dual_connected D.root f hf]

theorem RootedCollapseData.rootEdge_incidence_eq
    {F : Finset (Finset V)} (D : RootedCollapseData F) :
    F.filter (fun t => D.rootEdge ⊆ t) = {D.root.1} := by
  have hroot : D.root.1 ∈ F.filter (fun t => D.rootEdge ⊆ t) :=
    Finset.mem_filter.mpr ⟨D.root.2, D.rootEdge_subset⟩
  apply Finset.eq_of_subset_of_card_le
  · intro t ht
    have hcard := D.rootEdge_incidence
    have hsingle : (F.filter fun u => D.rootEdge ⊆ u) = {D.root.1} := by
      obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hcard
      have hroot' : D.root.1 ∈ ({u} : Finset (Finset V)) := hu ▸ hroot
      have hru : D.root.1 = u := Finset.mem_singleton.mp hroot'
      simpa [hru] using hu
    rw [hsingle] at ht
    exact ht
  · simp [D.rootEdge_incidence]

theorem RootedCollapseData.pairedEdge_incidence_eq
    {F : Finset (Finset V)} (D : RootedCollapseData F) (f : Face F) :
    F.filter (fun t => D.pairedEdge f ⊆ t) =
      if f = D.root then {f.1}
      else {f.1, (parentFace D.dual_connected D.root f).1} := by
  by_cases hf : f = D.root
  · simp only [hf, if_pos]
    simpa [RootedCollapseData.pairedEdge, hf] using D.rootEdge_incidence_eq
  · simp only [hf, if_false]
    have hcard :
        (F.filter fun t => D.pairedEdge f ⊆ t).card = 2 := by
      simpa [RootedCollapseData.pairedEdge, hf] using
        parentEdge_incidence_eq_two D.dual_connected D.edge_valence D.root f hf
    have hfmem : f.1 ∈ F.filter (fun t => D.pairedEdge f ⊆ t) :=
      Finset.mem_filter.mpr ⟨f.2, D.pairedEdge_subset f⟩
    have hpmem : (parentFace D.dual_connected D.root f).1 ∈
        F.filter (fun t => D.pairedEdge f ⊆ t) := by
      refine Finset.mem_filter.mpr ⟨(parentFace D.dual_connected D.root f).2, ?_⟩
      simpa [RootedCollapseData.pairedEdge, hf] using
        parentEdge_subset_parent D.dual_connected D.root f hf
    have hne : f.1 ≠ (parentFace D.dual_connected D.root f).1 :=
      Subtype.coe_ne_coe.mpr (parentFace_adj D.dual_connected D.root f hf).ne
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact hfmem
      · exact hpmem
    · rw [hcard, Finset.card_pair hne]

/-- In collapse order, every nonroot pairing points to a triangle already removed. -/
theorem RootedCollapseData.parent_mem_prefix
    {F : Finset (Finset V)} (D : RootedCollapseData F) (f : Face F)
    (hf : f ≠ D.root) :
    parentFace D.dual_connected D.root f ∈
      (collapseOrder D.root).take ((collapseOrder D.root).idxOf f) :=
  parentFace_mem_collapseOrder_prefix D.dual_connected D.root f hf

/-- Distinct triangles are paired with distinct edges. -/
theorem RootedCollapseData.pairedEdge_injective
    {F : Finset (Finset V)} (D : RootedCollapseData F) :
    Function.Injective D.pairedEdge := by
  intro f g he
  by_cases hf : f = D.root
  · by_cases hg : g = D.root
    · exact hf.trans hg.symm
    · have hcards := congrArg Finset.card (congrArg
          (fun e => F.filter fun t => e ⊆ t) he)
      rw [D.pairedEdge_incidence_eq f, D.pairedEdge_incidence_eq g,
        if_pos hf, if_neg hg] at hcards
      have hne : g.1 ≠ (parentFace D.dual_connected D.root g).1 :=
        Subtype.coe_ne_coe.mpr (parentFace_adj D.dual_connected D.root g hg).ne
      simp [hne] at hcards
  · by_cases hg : g = D.root
    · have hcards := congrArg Finset.card (congrArg
          (fun e => F.filter fun t => e ⊆ t) he)
      rw [D.pairedEdge_incidence_eq f, D.pairedEdge_incidence_eq g,
        if_neg hf, if_pos hg] at hcards
      have hne : f.1 ≠ (parentFace D.dual_connected D.root f).1 :=
        Subtype.coe_ne_coe.mpr (parentFace_adj D.dual_connected D.root f hf).ne
      simp [hne] at hcards
    · by_contra hfg
      have hsets := congrArg (fun e => F.filter fun t => e ⊆ t) he
      rw [D.pairedEdge_incidence_eq f, D.pairedEdge_incidence_eq g,
        if_neg hf, if_neg hg] at hsets
      have hfmem : f.1 ∈
          ({g.1, (parentFace D.dual_connected D.root g).1} : Finset (Finset V)) := by
        rw [← hsets]
        simp
      have hgmem : g.1 ∈
          ({f.1, (parentFace D.dual_connected D.root f).1} : Finset (Finset V)) := by
        rw [hsets]
        simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hfmem hgmem
      have hfp : f = parentFace D.dual_connected D.root g := by
        rcases hfmem with h | h
        · exact (hfg (Subtype.coe_injective h)).elim
        · exact Subtype.coe_injective h
      have hgp : g = parentFace D.dual_connected D.root f := by
        rcases hgmem with h | h
        · exact (hfg (Subtype.coe_injective h).symm).elim
        · exact Subtype.coe_injective h
      have hltgf := parentFace_dist_lt D.dual_connected D.root f hf
      have hltfg := parentFace_dist_lt D.dual_connected D.root g hg
      rw [← hgp] at hltgf
      rw [← hfp] at hltfg
      omega

end LeanEval.Topology.ClassificationOfSurfaces.TriangleFamily

namespace LeanEval.Topology.ClassificationOfSurfaces.Moise

/-- An explicit positive-coordinate chart from the plane to the interior of the standard
two-dimensional half-space. -/
noncomputable def planeExpToHalfSpace :
    OpenPartialHomeomorph Plane (EuclideanHalfSpace 2) where
  toFun x := ⟨WithLp.toLp 2 (Function.update x.ofLp 0 (Real.exp (x 0))),
    le_of_lt (Real.exp_pos _)⟩
  invFun y := WithLp.toLp 2 (Function.update y.1.ofLp 0 (Real.log (y.1 0)))
  source := Set.univ
  target := {y | 0 < y.1 0}
  map_source' x _ := Real.exp_pos _
  map_target' y _ := Set.mem_univ _
  left_inv' x _ := by
    apply (WithLp.equiv 2 _).injective
    funext i
    fin_cases i <;> simp
  right_inv' y hy := by
    apply Subtype.ext
    apply (WithLp.equiv 2 _).injective
    funext i
    fin_cases i
    · simpa using Real.exp_log hy
    · simp
  open_source := isOpen_univ
  open_target := isOpen_lt continuous_const (by fun_prop)
  continuousOn_toFun := by
    apply Continuous.continuousOn
    apply Continuous.subtype_mk
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
    fun_prop
  continuousOn_invFun := by
    intro y hy
    apply ContinuousAt.continuousWithinAt
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).continuousAt.comp
    apply continuousAt_pi.mpr
    intro i
    have hcoord (j : Fin 2) : Continuous fun z : EuclideanHalfSpace 2 => z.1.ofLp j :=
      (continuous_apply j).comp
        ((PiLp.continuous_ofLp 2 (fun _ : Fin 2 => ℝ)).comp continuous_subtype_val)
    fin_cases i
    · change ContinuousAt (fun z : EuclideanHalfSpace 2 => Real.log (z.1 0)) y
      simpa only [Function.comp_def] using
        (Real.continuousAt_log hy.ne').comp (hcoord 0).continuousAt
    · change ContinuousAt (fun z : EuclideanHalfSpace 2 => z.1.ofLp 1) y
      simpa using (hcoord 1).continuousAt

variable {S : Type*} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S]

/-- A point admitting an open plane chart is an intrinsic interior point of a surface modeled on
the closed half-space. -/
theorem isInteriorPoint_of_openPlaneChart
    {U : Set Plane} (hU : IsOpen U) (u : U) (f : U → S)
    (hf : _root_.Topology.IsOpenEmbedding f) :
    (modelWithCornersEuclideanHalfSpace 2).IsInteriorPoint (f u) := by
  let _ : Nonempty U := ⟨u⟩
  let e₀ : OpenPartialHomeomorph U S := hf.toOpenPartialHomeomorph f
  let e₁ : OpenPartialHomeomorph U Plane :=
    hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val
  let e : OpenPartialHomeomorph S (EuclideanHalfSpace 2) :=
    e₀.symm.trans e₁ |>.trans planeExpToHalfSpace
  have hsource : f u ∈ e.source := by
    simp [e, e₀, e₁, planeExpToHalfSpace]
  apply ((modelWithCornersEuclideanHalfSpace 2).isInteriorPoint_iff_not_isBoundaryPoint
    (f u)).mpr
  intro hb
  have hboundary := (InvarianceOfDomain.isBoundaryPoint_iff_any_chart
    (modelWithCornersEuclideanHalfSpace 2) (f := e) hsource).mp hb
  rw [frontier_range_modelWithCornersEuclideanHalfSpace] at hboundary
  have he₀ : e₀.symm (f u) = u := by
    change e₀.symm (e₀ u) = u
    exact e₀.left_inv (by simp [e₀])
  have he₁ : e₁ u = u.1 := rfl
  have happly : (e (f u)).1 0 = Real.exp (u.1 0) := by
    change (planeExpToHalfSpace (e₁ (e₀.symm (f u)))).1 0 = _
    rw [he₀, he₁]
    change (Function.update u.1.ofLp 0 (Real.exp (u.1 0))) 0 = _
    simp
  change (0 : ℝ) = (e (f u)).1 0 at hboundary
  rw [happly] at hboundary
  exact Real.exp_ne_zero _ hboundary.symm

/-- The relative midpoint of an edge shared by two distinct triangles is an intrinsic manifold
interior point.  The proof uses the two-page plane chart rather than merely edge-valence
combinatorics. -/
theorem exists_interior_edgeMidpoint_of_two_faces
    (T : PartialTriangulation S) {e t u : Finset T.Vertex}
    (hecard : e.card = 2) (ht : t ∈ T.faces) (hu : u ∈ T.faces)
    (het : e ⊆ t) (heu : e ⊆ u) (htu : t ≠ u) :
    ∃ m : T.toIntrinsic.realization,
      m ∈ T.toIntrinsic.faceCarrier e ∧
        (modelWithCornersEuclideanHalfSpace 2).IsInteriorPoint (T.embed m) := by
  classical
  obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.mp hecard
  have extra_vertex
      (s : Finset T.Vertex) (hs : s ∈ T.faces) (hes : e ⊆ s) :
      ∃ c : T.Vertex, c ∉ e ∧ s = insert c e := by
    have hdiffcard : (s \ e).card = 1 := by
      rw [Finset.card_sdiff_of_subset hes, T.faces_card s hs, hecard]
    obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hdiffcard
    refine ⟨c, ?_, ?_⟩
    · have hcMem : c ∈ s \ e := by rw [hc]; simp
      exact (Finset.mem_sdiff.mp hcMem).2
    · symm
      rw [← Finset.sdiff_union_of_subset hes, hc]
      simp
  obtain ⟨c, hce, htc⟩ := extra_vertex t ht het
  obtain ⟨d, hde, hud⟩ := extra_vertex u hu heu
  have hac : a ≠ c := by
    intro h
    apply hce
    rw [← h]
    simp [he]
  have hbc : b ≠ c := by
    intro h
    apply hce
    rw [← h]
    simp [he]
  have had : a ≠ d := by
    intro h
    apply hde
    rw [← h]
    simp [he]
  have hbd : b ≠ d := by
    intro h
    apply hde
    rw [← h]
    simp [he]
  have hcd : c ≠ d := by
    intro h
    apply htu
    rw [htc, hud, h]
  obtain ⟨m, _W, _hW, hm, _hsupport, U, hU, z, f, hf, hfm⟩ :=
    exists_pairPages_open_neighborhood T.faces T.embed T.isEmbedding t u ht hu
      a b c d hab hac hbc had hbd hcd
      (by simpa [he] using htc) (by simpa [he] using hud)
  refine ⟨m, ?_, ?_⟩
  · intro v hv
    rw [hm]
    have hva : v ≠ a := by
      intro hva
      apply hv
      rw [he, hva]
      simp
    have hvb : v ≠ b := by
      intro hvb
      apply hv
      rw [he, hvb]
      simp
    simp [hva, hvb]
  · rw [← hfm]
    exact isInteriorPoint_of_openPlaneChart hU z f hf

/-- An edge exposed as the entire boundary face in one triangle has exactly one incident
triangle.  The nontrivial direction excludes valence two using the plane-neighborhood theorem. -/
theorem incident_faces_card_eq_one_of_boundary_face
    (T : PartialTriangulation S)
    (hval : ∀ e ∈ T.edges, (T.faces.filter fun t => e ⊆ t).card ≤ 2)
    {t e : Finset T.Vertex} (ht : t ∈ T.faces) (het : e ⊆ t)
    (hecard : e.card = 2)
    (hboundary : ∀ x : T.toIntrinsic.realization,
      x ∈ T.toIntrinsic.faceCarrier t →
        (T.embed x ∈ (modelWithCornersEuclideanHalfSpace 2).boundary S ↔
          x ∈ T.toIntrinsic.faceCarrier e)) :
    (T.faces.filter fun u => e ⊆ u).card = 1 := by
  classical
  have heEdges : e ∈ T.edges := by
    rw [PartialTriangulation.edges, Finset.mem_biUnion]
    exact ⟨t, ht, Finset.mem_powersetCard.mpr ⟨het, hecard⟩⟩
  have htFilter : t ∈ T.faces.filter fun u => e ⊆ u :=
    Finset.mem_filter.mpr ⟨ht, het⟩
  have hpositive : 0 < (T.faces.filter fun u => e ⊆ u).card :=
    Finset.card_pos.mpr ⟨t, htFilter⟩
  have hle := hval e heEdges
  by_contra hne
  have hcard : (T.faces.filter fun u => e ⊆ u).card = 2 := by omega
  obtain ⟨u, v, huv, huvFilter⟩ := Finset.card_eq_two.mp hcard
  have huFilter : u ∈ T.faces.filter fun w => e ⊆ w := by
    rw [huvFilter]
    simp
  have hvFilter : v ∈ T.faces.filter fun w => e ⊆ w := by
    rw [huvFilter]
    simp
  have hu := Finset.mem_filter.mp huFilter
  have hv := Finset.mem_filter.mp hvFilter
  obtain ⟨m, hme, hmInterior⟩ :=
    exists_interior_edgeMidpoint_of_two_faces T hecard hu.1 hv.1 hu.2 hv.2 huv
  have hmt : m ∈ T.toIntrinsic.faceCarrier t := by
    intro z hzt
    exact hme z (fun hze => hzt (het hze))
  have hmBoundary :
      T.embed m ∈ (modelWithCornersEuclideanHalfSpace 2).boundary S :=
    (hboundary m hmt).mpr hme
  exact ((modelWithCornersEuclideanHalfSpace 2).isInteriorPoint_iff_not_isBoundaryPoint
    (T.embed m)).mp hmInterior hmBoundary

variable {V : Type*} [Fintype V] [DecidableEq V]
  {F : Finset (Finset V)}

/-- Ordered barycentric coordinates for a triangle together with one of its edges. -/
structure TriangleEdgeCoordinates (t e : Finset V) where
  a : V
  b : V
  c : V
  hab : a ≠ b
  hac : a ≠ c
  hbc : b ≠ c
  edge_eq : e = {a, b}
  face_eq : t = insert c e
  a_mem_edge : a ∈ e
  b_mem_edge : b ∈ e
  edge_subset_face : e ⊆ t
  c_mem_face : c ∈ t

omit [Fintype V] in
theorem exists_triangleEdgeCoordinates {t e : Finset V}
    (htcard : t.card = 3) (hecard : e.card = 2) (het : e ⊆ t) :
    Nonempty (TriangleEdgeCoordinates t e) := by
  classical
  obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.mp hecard
  have hdiffcard : (t \ e).card = 1 := by
    rw [Finset.card_sdiff_of_subset het, htcard, hecard]
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hdiffcard
  have hce : c ∉ e := by
    have hcMem : c ∈ t \ e := by rw [hc]; simp
    exact (Finset.mem_sdiff.mp hcMem).2
  have hac : a ≠ c := by
    intro h
    apply hce
    rw [← h, he]
    simp
  have hbc : b ≠ c := by
    intro h
    apply hce
    rw [← h, he]
    simp
  have htEq : t = insert c e := by
    symm
    rw [← Finset.sdiff_union_of_subset het, hc]
    simp
  refine ⟨⟨a, b, c, hab, hac, hbc, he, htEq, ?_, ?_, het, ?_⟩⟩
  · rw [he]
    simp
  · rw [he]
    simp
  · rw [htEq]
    exact Finset.mem_insert_self _ _

noncomputable def triangleEdgeCoordinates {t e : Finset V}
    (htcard : t.card = 3) (hecard : e.card = 2) (het : e ⊆ t) :
    TriangleEdgeCoordinates t e :=
  Classical.choice (exists_triangleEdgeCoordinates htcard hecard het)

/-- The amount shifted off both endpoints of the collapsing edge. -/
def triangleCollapseWeight {t e : Finset V} (C : TriangleEdgeCoordinates t e)
    (x : V → ℝ) : ℝ := min (x C.a) (x C.b)

/-- The barycentric elementary-collapse formula. -/
def triangleCollapseCoordinates {t e : Finset V} (C : TriangleEdgeCoordinates t e)
    (s : ℝ) (x : V → ℝ) : V → ℝ :=
  x + (-s * triangleCollapseWeight C x) • Pi.single C.a 1 +
    (-s * triangleCollapseWeight C x) • Pi.single C.b 1 +
      (2 * s * triangleCollapseWeight C x) • Pi.single C.c 1

theorem triangleCollapseCoordinates_nonneg
    {t e : Finset V} (C : TriangleEdgeCoordinates t e) (s : unitInterval)
    {x : V → ℝ} (hx : x ∈ stdSimplex ℝ V) (v : V) :
    0 ≤ triangleCollapseCoordinates C s.1 x v := by
  have hs0 : 0 ≤ s.1 := s.2.1
  have hs1 : s.1 ≤ 1 := s.2.2
  have hm0 : 0 ≤ triangleCollapseWeight C x :=
    le_min (hx.1 C.a) (hx.1 C.b)
  have hma : triangleCollapseWeight C x ≤ x C.a := min_le_left _ _
  have hmb : triangleCollapseWeight C x ≤ x C.b := min_le_right _ _
  by_cases hva : v = C.a
  · subst v
    simp [triangleCollapseCoordinates, C.hab, C.hac]
    nlinarith
  by_cases hvb : v = C.b
  · subst v
    simp [triangleCollapseCoordinates, C.hab, C.hbc]
    nlinarith
  by_cases hvc : v = C.c
  · subst v
    simp [triangleCollapseCoordinates, C.hac, C.hbc]
    nlinarith [hx.1 C.c]
  · simpa [triangleCollapseCoordinates, hva, hvb, hvc] using hx.1 v

theorem triangleCollapseCoordinates_sum
    {t e : Finset V} (C : TriangleEdgeCoordinates t e) (s : ℝ) (x : V → ℝ)
    (hxsum : ∑ v, x v = 1) :
    ∑ v, triangleCollapseCoordinates C s x v = 1 := by
  classical
  rw [← hxsum]
  have sum_pi_single (q : V) : ∑ z, Pi.single q (1 : ℝ) z = 1 := by
    rw [Fintype.sum_eq_single q]
    · simp
    · intro z hz
      exact Pi.single_eq_of_ne hz 1
  simp_rw [triangleCollapseCoordinates, Pi.add_apply, Pi.smul_apply]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.smul_sum, ← Finset.smul_sum, ← Finset.smul_sum,
    sum_pi_single C.a, sum_pi_single C.b, sum_pi_single C.c]
  simp only [smul_eq_mul, mul_one]
  ring

omit [Fintype V] in
theorem triangleCollapseCoordinates_support
    {t e : Finset V} (C : TriangleEdgeCoordinates t e) (s : ℝ) {x : V → ℝ}
    (hxt : ∀ v ∉ t, x v = 0) :
    ∀ v ∉ t, triangleCollapseCoordinates C s x v = 0 := by
  intro v hvt
  have hva : v ≠ C.a := by
    intro h
    exact hvt (h ▸ C.edge_subset_face C.a_mem_edge)
  have hvb : v ≠ C.b := by
    intro h
    exact hvt (h ▸ C.edge_subset_face C.b_mem_edge)
  have hvc : v ≠ C.c := by
    intro h
    exact hvt (h ▸ C.c_mem_face)
  simp [triangleCollapseCoordinates, hva, hvb, hvc, hxt v hvt]

/-- The elementary-collapse formula as a point of the original finite realization. -/
def triangleCollapsePoint {t e : Finset V} (ht : t ∈ F)
    (C : TriangleEdgeCoordinates t e) (s : unitInterval)
    (x : {x : GeometricRealization V F //
      ∀ v ∉ t, x.1 v = 0}) : GeometricRealization V F := by
  let y := triangleCollapseCoordinates C s.1 x.1.1
  refine ⟨y, ?_⟩
  constructor
  · exact ⟨triangleCollapseCoordinates_nonneg C s x.1.2.1,
      triangleCollapseCoordinates_sum C s.1 x.1.1 x.1.2.1.2⟩
  · exact ⟨t, ht, triangleCollapseCoordinates_support C s.1 x.2⟩

/-- The local elementary-collapse homotopy on one closed triangle. -/
def triangleCollapseHomotopy {t e : Finset V} (ht : t ∈ F)
    (C : TriangleEdgeCoordinates t e) :
    unitInterval × {x : GeometricRealization V F // ∀ v ∉ t, x.1 v = 0} →
      GeometricRealization V F :=
  fun z => triangleCollapsePoint ht C z.1 z.2

theorem continuous_triangleCollapseHomotopy {t e : Finset V} (ht : t ∈ F)
    (C : TriangleEdgeCoordinates t e) :
    Continuous (triangleCollapseHomotopy ht C) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro v
  change Continuous fun z : unitInterval × {x : GeometricRealization V F //
      ∀ w ∉ t, x.1 w = 0} =>
    triangleCollapseCoordinates C z.1.1 z.2.1.1 v
  have hs : Continuous fun z : unitInterval × {x : GeometricRealization V F //
      ∀ w ∉ t, x.1 w = 0} => z.1.1 :=
    continuous_subtype_val.comp continuous_fst
  have hx (w : V) : Continuous fun z : unitInterval × {x : GeometricRealization V F //
      ∀ w ∉ t, x.1 w = 0} => z.2.1.1 w :=
    (continuous_apply w).comp
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
  have hm : Continuous fun z : unitInterval × {x : GeometricRealization V F //
      ∀ w ∉ t, x.1 w = 0} => min (z.2.1.1 C.a) (z.2.1.1 C.b) :=
    (hx C.a).min (hx C.b)
  by_cases hva : v = C.a
  · subst v
    convert (hx C.a).sub (hs.mul hm) using 1
    funext z
    simp [triangleCollapseCoordinates, triangleCollapseWeight, C.hab, C.hac]
    ring
  by_cases hvb : v = C.b
  · subst v
    convert (hx C.b).sub (hs.mul hm) using 1
    funext z
    simp [triangleCollapseCoordinates, triangleCollapseWeight, C.hab, C.hbc]
    ring
  by_cases hvc : v = C.c
  · subst v
    have htwo : Continuous fun _ : unitInterval × {x : GeometricRealization V F //
        ∀ w ∉ t, x.1 w = 0} => (2 : ℝ) := continuous_const
    convert (hx C.c).add ((htwo.mul hs).mul hm) using 1
    funext z
    simp [triangleCollapseCoordinates, triangleCollapseWeight, C.hac, C.hbc]
  · simpa [triangleCollapseCoordinates, hva, hvb, hvc] using hx v

theorem triangleCollapsePoint_zero {t e : Finset V} (ht : t ∈ F)
    (C : TriangleEdgeCoordinates t e)
    (x : {x : GeometricRealization V F // ∀ v ∉ t, x.1 v = 0}) :
    triangleCollapsePoint ht C 0 x = x.1 := by
  apply Subtype.ext
  funext v
  simp [triangleCollapsePoint, triangleCollapseCoordinates]

theorem triangleCollapsePoint_fixed {t e : Finset V} (ht : t ∈ F)
    (C : TriangleEdgeCoordinates t e) (s : unitInterval)
    (x : {x : GeometricRealization V F // ∀ v ∉ t, x.1 v = 0})
    (hfixed : x.1.1 C.a = 0 ∨ x.1.1 C.b = 0) :
    triangleCollapsePoint ht C s x = x.1 := by
  have ha0 : 0 ≤ x.1.1 C.a := x.1.2.1.1 C.a
  have hb0 : 0 ≤ x.1.1 C.b := x.1.2.1.1 C.b
  have hm : triangleCollapseWeight C x.1.1 = 0 := by
    rcases hfixed with ha | hb
    · rw [triangleCollapseWeight, ha, min_eq_left hb0]
    · rw [triangleCollapseWeight, hb, min_eq_right ha0]
  apply Subtype.ext
  funext v
  simp [triangleCollapsePoint, triangleCollapseCoordinates, hm]

theorem triangleCollapsePoint_one_zero_endpoint {t e : Finset V} (ht : t ∈ F)
    (C : TriangleEdgeCoordinates t e)
    (x : {x : GeometricRealization V F // ∀ v ∉ t, x.1 v = 0}) :
    (triangleCollapsePoint ht C 1 x).1 C.a = 0 ∨
      (triangleCollapsePoint ht C 1 x).1 C.b = 0 := by
  unfold triangleCollapsePoint
  change triangleCollapseCoordinates C 1 x.1.1 C.a = 0 ∨
    triangleCollapseCoordinates C 1 x.1.1 C.b = 0
  rcases min_choice (x.1.1 C.a) (x.1.1 C.b) with h | h
  · left
    simp [triangleCollapseCoordinates, triangleCollapseWeight, C.hab, C.hac, h]
  · right
    simp [triangleCollapseCoordinates, triangleCollapseWeight, C.hab, C.hbc, h]

end LeanEval.Topology.ClassificationOfSurfaces.Moise

namespace LeanEval.Topology.ClassificationOfSurfaces.TriangleFamily.RootedCollapseData

open Set
open Moise

variable {V : Type} [Fintype V] [DecidableEq V]
  {F : Finset (Finset V)} (D : RootedCollapseData F)

/-- The intrinsic two-complex underlying rooted collapse data. -/
abbrev toIntrinsic (D : RootedCollapseData F) : IntrinsicTwoComplex where
  Vertex := V
  faces := F
  faces_card := D.face_card

/-- Faces already removed after the first `n` entries of the collapse order. -/
noncomputable def removedFaces (n : ℕ) : Finset (Face F) :=
  ((collapseOrder D.root).take n).toFinset

/-- Edges paired with faces already removed. -/
noncomputable def removedEdges (n : ℕ) : Finset (Finset V) :=
  (D.removedFaces n).image D.pairedEdge

/-- A face which remains at the `n`-th collapse stage. -/
abbrev ActiveFace (n : ℕ) := {f : Face F // f ∉ D.removedFaces n}

/-- An original edge which has not yet been removed as a paired free face. -/
abbrev ActiveEdge (n : ℕ) :=
  {e : Finset V // e ∈ TriangleFamily.edges F ∧ e ∉ D.removedEdges n}

/-- A vertex occurring in at least one triangle.  This presentation is definitionally the
`UsedVertex` type of the intrinsic complex, which lets the terminal one-skeleton reuse the
canonical edge endpoint and path API without proof-carrying coercions. -/
abbrev UsedVertex := {v : V // ∃ t ∈ F, v ∈ t}

/-- The finite closed intermediate carrier after `n` elementary collapses. -/
def stage (n : ℕ) : Set D.toIntrinsic.realization :=
  (⋃ f : D.ActiveFace n, D.toIntrinsic.faceCarrier f.1.1) ∪
    (⋃ e : D.ActiveEdge n, D.toIntrinsic.faceCarrier e.1) ∪
      (⋃ v : UsedVertex (F := F), D.toIntrinsic.faceCarrier {v.1})

theorem stage_closed (n : ℕ) : IsClosed (D.stage n) := by
  apply IsClosed.union
  · apply IsClosed.union
    · exact isClosed_iUnion_of_finite fun f =>
        D.toIntrinsic.faceCarrier_closed f.1.1
    · exact isClosed_iUnion_of_finite fun e =>
        D.toIntrinsic.faceCarrier_closed e.1
  · exact isClosed_iUnion_of_finite fun v =>
      D.toIntrinsic.faceCarrier_closed {v.1}

theorem stage_zero : D.stage 0 = Set.univ := by
  apply Set.eq_univ_of_univ_subset
  intro x _
  rcases x.2.2 with ⟨t, ht, hxt⟩
  have htActive : (⟨t, ht⟩ : Face F) ∉ D.removedFaces 0 := by
    simp [removedFaces]
  refine Or.inl (Or.inl ?_)
  exact Set.mem_iUnion.mpr ⟨⟨⟨t, ht⟩, htActive⟩, hxt⟩

omit [Fintype V] in
theorem removedFaces_mono {m n : ℕ} (hmn : m ≤ n) :
    D.removedFaces m ⊆ D.removedFaces n := by
  intro f hf
  simp only [removedFaces, List.mem_toFinset] at hf ⊢
  rw [List.mem_take_iff_getElem] at hf ⊢
  obtain ⟨j, hj, hjf⟩ := hf
  exact ⟨j, by omega, hjf⟩

omit [Fintype V] in
theorem removedEdges_mono {m n : ℕ} (hmn : m ≤ n) :
    D.removedEdges m ⊆ D.removedEdges n := by
  intro e he
  rw [removedEdges, Finset.mem_image] at he ⊢
  obtain ⟨f, hf, rfl⟩ := he
  exact ⟨f, D.removedFaces_mono hmn hf, rfl⟩

theorem stage_anti {m n : ℕ} (hmn : m ≤ n) : D.stage n ⊆ D.stage m := by
  rintro x ((hx | hx) | hx)
  · rcases Set.mem_iUnion.mp hx with ⟨f, hxf⟩
    refine Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨⟨f.1, ?_⟩, hxf⟩))
    exact fun hfm => f.2 (D.removedFaces_mono hmn hfm)
  · rcases Set.mem_iUnion.mp hx with ⟨e, hxe⟩
    refine Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨e.1, e.2.1, ?_⟩, hxe⟩))
    exact fun hem => e.2.2 (D.removedEdges_mono hmn hem)
  · exact Or.inr hx

theorem stage_succ_subset (n : ℕ) : D.stage (n + 1) ⊆ D.stage n :=
  D.stage_anti (Nat.le_succ n)

/-- The triangle removed at a valid index of the collapse order. -/
noncomputable def currentFace (n : ℕ)
    (hn : n < (collapseOrder D.root).length) : Face F :=
  (collapseOrder D.root)[n]

omit [Fintype V] in
theorem currentFace_not_removed (n : ℕ)
    (hn : n < (collapseOrder D.root).length) :
    D.currentFace n hn ∉ D.removedFaces n := by
  intro hmem
  simp only [removedFaces, List.mem_toFinset, List.mem_take_iff_getElem] at hmem
  obtain ⟨j, hj, heq⟩ := hmem
  have hjn : j < n := lt_of_lt_of_le hj (Nat.min_le_left _ _)
  have hidx : j = n := (List.getElem_inj (collapseOrder_nodup D.root)).mp heq
  omega

omit [Fintype V] in
theorem removedFaces_succ (n : ℕ)
    (hn : n < (collapseOrder D.root).length) :
    D.removedFaces (n + 1) =
      insert (D.currentFace n hn) (D.removedFaces n) := by
  rw [removedFaces, removedFaces, List.take_add_one,
    List.getElem?_eq_getElem hn, List.toFinset_append]
  simp [currentFace]

omit [Fintype V] in
theorem removedEdges_succ (n : ℕ)
    (hn : n < (collapseOrder D.root).length) :
    D.removedEdges (n + 1) =
      insert (D.pairedEdge (D.currentFace n hn)) (D.removedEdges n) := by
  rw [removedEdges, D.removedFaces_succ n hn, Finset.image_insert, removedEdges]

omit [Fintype V] in
theorem currentFace_mem_removed_succ (n : ℕ)
    (hn : n < (collapseOrder D.root).length) :
    D.currentFace n hn ∈ D.removedFaces (n + 1) := by
  rw [D.removedFaces_succ n hn]
  exact Finset.mem_insert_self _ _

omit [Fintype V] in
theorem currentPairedEdge_mem_removed_succ (n : ℕ)
    (hn : n < (collapseOrder D.root).length) :
    D.pairedEdge (D.currentFace n hn) ∈ D.removedEdges (n + 1) := by
  rw [D.removedEdges_succ n hn]
  exact Finset.mem_insert_self _ _

omit [Fintype V] in
theorem parent_current_mem_removed (n : ℕ)
    (hn : n < (collapseOrder D.root).length)
    (hf : D.currentFace n hn ≠ D.root) :
    parentFace D.dual_connected D.root (D.currentFace n hn) ∈
      D.removedFaces n := by
  have hidx : (collapseOrder D.root).idxOf (D.currentFace n hn) = n := by
    have hmem : D.currentFace n hn ∈ collapseOrder D.root :=
      List.getElem_mem hn
    have hidxlt := List.idxOf_lt_length_of_mem hmem
    apply (List.getElem_inj (collapseOrder_nodup D.root)).mp
    rw [List.getElem_idxOf hidxlt]
    rfl
  have hp := D.parent_mem_prefix (D.currentFace n hn) hf
  rw [hidx] at hp
  simpa [removedFaces] using hp

theorem faceCarrier_current_subset_stage (n : ℕ)
    (hn : n < (collapseOrder D.root).length) :
    D.toIntrinsic.faceCarrier (D.currentFace n hn).1 ⊆ D.stage n := by
  intro x hx
  let f : D.ActiveFace n :=
    ⟨D.currentFace n hn, D.currentFace_not_removed n hn⟩
  refine Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨f, ?_⟩))
  exact hx

/-- One collapse stage is the union of the triangle removed next and the following stage. -/
theorem stage_eq_faceCarrier_union_succ (n : ℕ)
    (hn : n < (collapseOrder D.root).length) :
    D.stage n = D.toIntrinsic.faceCarrier (D.currentFace n hn).1 ∪
      D.stage (n + 1) := by
  ext x
  constructor
  · rintro ((hx | hx) | hx)
    · rcases Set.mem_iUnion.mp hx with ⟨f, hxf⟩
      by_cases hfc : f.1 = D.currentFace n hn
      · exact Or.inl (hfc ▸ hxf)
      · have hfActive : f.1 ∉ D.removedFaces (n + 1) := by
          rw [D.removedFaces_succ n hn]
          simp only [Finset.mem_insert]
          exact fun h => h.elim hfc f.2
        let f' : D.ActiveFace (n + 1) := ⟨f.1, hfActive⟩
        refine Or.inr (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨f', ?_⟩)))
        exact hxf
    · rcases Set.mem_iUnion.mp hx with ⟨e, hxe⟩
      by_cases hec : e.1 = D.pairedEdge (D.currentFace n hn)
      · refine Or.inl ?_
        intro v hv
        exact hxe v (fun hve => hv (D.pairedEdge_subset _ (hec ▸ hve)))
      · have heActive : e.1 ∉ D.removedEdges (n + 1) := by
          rw [D.removedEdges_succ n hn]
          simp only [Finset.mem_insert]
          exact fun h => h.elim hec e.2.2
        let e' : D.ActiveEdge (n + 1) := ⟨e.1, e.2.1, heActive⟩
        refine Or.inr (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨e', ?_⟩)))
        exact hxe
    · exact Or.inr (Or.inr hx)
  · rintro (hx | hx)
    · exact D.faceCarrier_current_subset_stage n hn hx
    · exact D.stage_succ_subset n hx

omit [Fintype V] in
theorem pairedEdge_not_subset_current_of_removed (n : ℕ)
    (hn : n < (collapseOrder D.root).length) (g : Face F)
    (hg : g ∈ D.removedFaces n) :
    ¬D.pairedEdge g ⊆ (D.currentFace n hn).1 := by
  intro hsubset
  let f := D.currentFace n hn
  have hfFilter : f.1 ∈ F.filter (fun t => D.pairedEdge g ⊆ t) :=
    Finset.mem_filter.mpr ⟨f.2, hsubset⟩
  by_cases hgr : g = D.root
  · rw [D.pairedEdge_incidence_eq g, if_pos hgr] at hfFilter
    have hfg : f = g := Subtype.coe_injective (Finset.mem_singleton.mp hfFilter)
    have hfg' : D.currentFace n hn = g := by simpa [f] using hfg
    apply D.currentFace_not_removed n hn
    rwa [hfg']
  · rw [D.pairedEdge_incidence_eq g, if_neg hgr] at hfFilter
    simp only [Finset.mem_insert, Finset.mem_singleton] at hfFilter
    rcases hfFilter with hfg | hfp
    · have hfg' : f = g := Subtype.coe_injective hfg
      have hfg'' : D.currentFace n hn = g := by simpa [f] using hfg'
      apply D.currentFace_not_removed n hn
      rwa [hfg'']
    · have hfp' : f = parentFace D.dual_connected D.root g :=
        Subtype.coe_injective hfp
      have hgList : g ∈ (collapseOrder D.root).take n := by
        simpa [removedFaces] using hg
      have hgAll : g ∈ collapseOrder D.root := List.mem_of_mem_take hgList
      have hgIdx : (collapseOrder D.root).idxOf g < n := by
        rwa [List.mem_take_iff_idxOf_lt hgAll] at hgList
      have hpSmall : parentFace D.dual_connected D.root g ∈
          D.removedFaces ((collapseOrder D.root).idxOf g) := by
        simpa [removedFaces] using D.parent_mem_prefix g hgr
      have hpRemoved : parentFace D.dual_connected D.root g ∈
          D.removedFaces n :=
        D.removedFaces_mono (Nat.le_of_lt hgIdx) hpSmall
      have hfp'' : D.currentFace n hn =
          parentFace D.dual_connected D.root g := by simpa [f] using hfp'
      apply D.currentFace_not_removed n hn
      rwa [hfp'']

omit [Fintype V] in
/-- Every side edge of the current triangle survives into the following stage. -/
theorem sideEdge_active_succ (n : ℕ)
    (hn : n < (collapseOrder D.root).length) (e : Finset V)
    (hecard : e.card = 2) (hesub : e ⊆ (D.currentFace n hn).1)
    (hne : e ≠ D.pairedEdge (D.currentFace n hn)) :
    e ∈ TriangleFamily.edges F ∧ e ∉ D.removedEdges (n + 1) := by
  constructor
  · rw [TriangleFamily.edges, Finset.mem_biUnion]
    exact ⟨(D.currentFace n hn).1, (D.currentFace n hn).2,
      Finset.mem_powersetCard.mpr ⟨hesub, hecard⟩⟩
  · intro heRemoved
    rw [removedEdges, Finset.mem_image] at heRemoved
    obtain ⟨g, hg, hge⟩ := heRemoved
    rw [D.removedFaces_succ n hn] at hg
    simp only [Finset.mem_insert] at hg
    rcases hg with hgf | hg
    · apply hne
      rw [← hge, hgf]
    · exact D.pairedEdge_not_subset_current_of_removed n hn g hg
        (hge ▸ hesub)

/-- Barycentric coordinates adapted to the face and paired edge at a valid collapse step. -/
noncomputable def currentCoordinates (n : ℕ)
    (hn : n < (collapseOrder D.root).length) :
    TriangleEdgeCoordinates (D.currentFace n hn).1
      (D.pairedEdge (D.currentFace n hn)) :=
  triangleEdgeCoordinates
    (D.face_card _ (D.currentFace n hn).2)
    (D.pairedEdge_card _)
    (D.pairedEdge_subset _)

omit [Fintype V] in
theorem currentSideA_card (n : ℕ)
    (hn : n < (collapseOrder D.root).length) :
    ((D.currentFace n hn).1.erase (D.currentCoordinates n hn).a).card = 2 := by
  rw [Finset.card_erase_of_mem]
  · rw [D.face_card _ (D.currentFace n hn).2]
  · exact (D.currentCoordinates n hn).edge_subset_face
      (D.currentCoordinates n hn).a_mem_edge

omit [Fintype V] in
theorem currentSideB_card (n : ℕ)
    (hn : n < (collapseOrder D.root).length) :
    ((D.currentFace n hn).1.erase (D.currentCoordinates n hn).b).card = 2 := by
  rw [Finset.card_erase_of_mem]
  · rw [D.face_card _ (D.currentFace n hn).2]
  · exact (D.currentCoordinates n hn).edge_subset_face
      (D.currentCoordinates n hn).b_mem_edge

omit [Fintype V] in
theorem currentSideA_ne_pairedEdge (n : ℕ)
    (hn : n < (collapseOrder D.root).length) :
    (D.currentFace n hn).1.erase (D.currentCoordinates n hn).a ≠
      D.pairedEdge (D.currentFace n hn) := by
  let C := D.currentCoordinates n hn
  intro heq
  let a := C.a
  have haEdge : a ∈ D.pairedEdge (D.currentFace n hn) := C.a_mem_edge
  have haErase : a ∈ (D.currentFace n hn).1.erase a := by
    rw [heq]
    exact haEdge
  exact (Finset.mem_erase.mp haErase).1 rfl

omit [Fintype V] in
theorem currentSideB_ne_pairedEdge (n : ℕ)
    (hn : n < (collapseOrder D.root).length) :
    (D.currentFace n hn).1.erase (D.currentCoordinates n hn).b ≠
      D.pairedEdge (D.currentFace n hn) := by
  let C := D.currentCoordinates n hn
  intro heq
  let b := C.b
  have hbEdge : b ∈ D.pairedEdge (D.currentFace n hn) := C.b_mem_edge
  have hbErase : b ∈ (D.currentFace n hn).1.erase b := by
    rw [heq]
    exact hbEdge
  exact (Finset.mem_erase.mp hbErase).1 rfl

theorem collapsePoint_mem_sideA (n : ℕ)
    (hn : n < (collapseOrder D.root).length)
    (x : {x : D.toIntrinsic.realization //
      x ∈ D.toIntrinsic.faceCarrier (D.currentFace n hn).1})
    (ha : (triangleCollapsePoint (D.currentFace n hn).2
      (D.currentCoordinates n hn) 1 x).1 (D.currentCoordinates n hn).a = 0) :
    triangleCollapsePoint (D.currentFace n hn).2
        (D.currentCoordinates n hn) 1 x ∈
      D.toIntrinsic.faceCarrier
        ((D.currentFace n hn).1.erase (D.currentCoordinates n hn).a) := by
  intro v hv
  by_cases hva : v = (D.currentCoordinates n hn).a
  · rwa [hva]
  · apply triangleCollapseCoordinates_support
      (D.currentCoordinates n hn) 1 x.2 v
    intro hvt
    exact hv (Finset.mem_erase.mpr ⟨hva, hvt⟩)

theorem collapsePoint_mem_sideB (n : ℕ)
    (hn : n < (collapseOrder D.root).length)
    (x : {x : D.toIntrinsic.realization //
      x ∈ D.toIntrinsic.faceCarrier (D.currentFace n hn).1})
    (hb : (triangleCollapsePoint (D.currentFace n hn).2
      (D.currentCoordinates n hn) 1 x).1 (D.currentCoordinates n hn).b = 0) :
    triangleCollapsePoint (D.currentFace n hn).2
        (D.currentCoordinates n hn) 1 x ∈
      D.toIntrinsic.faceCarrier
        ((D.currentFace n hn).1.erase (D.currentCoordinates n hn).b) := by
  intro v hv
  by_cases hvb : v = (D.currentCoordinates n hn).b
  · rwa [hvb]
  · apply triangleCollapseCoordinates_support
      (D.currentCoordinates n hn) 1 x.2 v
    intro hvt
    exact hv (Finset.mem_erase.mpr ⟨hvb, hvt⟩)

/-- At time one, the elementary triangle collapse lands in the following closed stage. -/
theorem collapsePoint_one_mem_stage_succ (n : ℕ)
    (hn : n < (collapseOrder D.root).length)
    (x : {x : D.toIntrinsic.realization //
      x ∈ D.toIntrinsic.faceCarrier (D.currentFace n hn).1}) :
    triangleCollapsePoint (D.currentFace n hn).2
        (D.currentCoordinates n hn) 1 x ∈ D.stage (n + 1) := by
  rcases triangleCollapsePoint_one_zero_endpoint
      (D.currentFace n hn).2 (D.currentCoordinates n hn) x with ha | hb
  · have heActive := D.sideEdge_active_succ n hn
        ((D.currentFace n hn).1.erase (D.currentCoordinates n hn).a)
        (D.currentSideA_card n hn) (Finset.erase_subset _ _)
        (D.currentSideA_ne_pairedEdge n hn)
    let e : D.ActiveEdge (n + 1) :=
      ⟨_, heActive.1, heActive.2⟩
    refine Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨e, ?_⟩))
    exact D.collapsePoint_mem_sideA n hn x ha
  · have heActive := D.sideEdge_active_succ n hn
        ((D.currentFace n hn).1.erase (D.currentCoordinates n hn).b)
        (D.currentSideB_card n hn) (Finset.erase_subset _ _)
        (D.currentSideB_ne_pairedEdge n hn)
    let e : D.ActiveEdge (n + 1) :=
      ⟨_, heActive.1, heActive.2⟩
    refine Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨e, ?_⟩))
    exact D.collapsePoint_mem_sideB n hn x hb

/-- On the overlap between the current triangle and the following stage, one endpoint of the
paired edge has zero barycentric coordinate.  Hence every elementary-collapse map fixes the
overlap pointwise. -/
theorem faceCarrier_inter_stage_succ_fixed (n : ℕ)
    (hn : n < (collapseOrder D.root).length)
    (x : D.toIntrinsic.realization)
    (_hxFace : x ∈ D.toIntrinsic.faceCarrier (D.currentFace n hn).1)
    (hxNext : x ∈ D.stage (n + 1)) :
    x.1 (D.currentCoordinates n hn).a = 0 ∨
      x.1 (D.currentCoordinates n hn).b = 0 := by
  let f := D.currentFace n hn
  let C := D.currentCoordinates n hn
  by_cases ha : x.1 C.a = 0
  · exact Or.inl ha
  right
  by_contra hb
  rcases hxNext with (hx | hx) | hx
  · rcases Set.mem_iUnion.mp hx with ⟨g, hxg⟩
    have haMem : C.a ∈ g.1.1 := by
      by_contra hnot
      exact ha (hxg C.a hnot)
    have hbMem : C.b ∈ g.1.1 := by
      by_contra hnot
      exact hb (hxg C.b hnot)
    have hpairSub : D.pairedEdge f ⊆ g.1.1 := by
      intro v hv
      rw [C.edge_eq] at hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      exact hv.elim (fun h => h ▸ haMem) (fun h => h ▸ hbMem)
    have hgFilter : g.1.1 ∈ F.filter (fun t => D.pairedEdge f ⊆ t) :=
      Finset.mem_filter.mpr ⟨g.1.2, hpairSub⟩
    by_cases hfr : f = D.root
    · rw [D.pairedEdge_incidence_eq f, if_pos hfr] at hgFilter
      have hgf : g.1 = f := Subtype.coe_injective
        (Finset.mem_singleton.mp hgFilter)
      apply g.2
      have hfRemoved : f ∈ D.removedFaces (n + 1) := by
        simpa [f] using D.currentFace_mem_removed_succ n hn
      exact hgf.symm ▸ hfRemoved
    · rw [D.pairedEdge_incidence_eq f, if_neg hfr] at hgFilter
      simp only [Finset.mem_insert, Finset.mem_singleton] at hgFilter
      rcases hgFilter with hgf | hgp
      · have hgf' : g.1 = f := Subtype.coe_injective hgf
        apply g.2
        have hfRemoved : f ∈ D.removedFaces (n + 1) := by
          simpa [f] using D.currentFace_mem_removed_succ n hn
        exact hgf'.symm ▸ hfRemoved
      · have hgp' : g.1 = parentFace D.dual_connected D.root f :=
          Subtype.coe_injective hgp
        apply g.2
        have hp : parentFace D.dual_connected D.root f ∈ D.removedFaces n := by
          simpa [f] using D.parent_current_mem_removed n hn (by simpa [f] using hfr)
        have hp' : parentFace D.dual_connected D.root f ∈
            D.removedFaces (n + 1) := D.removedFaces_mono (Nat.le_succ n) hp
        exact hgp'.symm ▸ hp'
  · rcases Set.mem_iUnion.mp hx with ⟨e, hxe⟩
    have haMem : C.a ∈ e.1 := by
      by_contra hnot
      exact ha (hxe C.a hnot)
    have hbMem : C.b ∈ e.1 := by
      by_contra hnot
      exact hb (hxe C.b hnot)
    have hpairSub : D.pairedEdge f ⊆ e.1 := by
      intro v hv
      rw [C.edge_eq] at hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      exact hv.elim (fun h => h ▸ haMem) (fun h => h ▸ hbMem)
    have heCard : e.1.card = 2 := by
      rcases Finset.mem_biUnion.mp e.2.1 with ⟨t, _ht, het⟩
      exact (Finset.mem_powersetCard.mp het).2
    have heq : D.pairedEdge f = e.1 :=
      Finset.eq_of_subset_of_card_le hpairSub (by
        rw [D.pairedEdge_card f, heCard])
    apply e.2.2
    have hpRemoved : D.pairedEdge f ∈ D.removedEdges (n + 1) := by
      simpa [f] using D.currentPairedEdge_mem_removed_succ n hn
    exact heq ▸ hpRemoved
  · rcases Set.mem_iUnion.mp hx with ⟨v, hxv⟩
    have hav : C.a = v.1 := by
      by_contra hne
      exact ha (hxv C.a (fun hmem => hne (Finset.mem_singleton.mp hmem)))
    have hbv : C.b = v.1 := by
      by_contra hne
      exact hb (hxv C.b (fun hmem => hne (Finset.mem_singleton.mp hmem)))
    exact C.hab (hav.trans hbv.symm)

/-- The raw barycentric coordinate function used by one elementary collapse. -/
noncomputable def stepCoordinates (n : ℕ)
    (hn : n < (collapseOrder D.root).length)
    (z : unitInterval × D.stage n) : V → ℝ := by
  classical
  exact if z.2.1 ∈ D.toIntrinsic.faceCarrier (D.currentFace n hn).1 then
      triangleCollapseCoordinates (D.currentCoordinates n hn) z.1.1 z.2.1.1
    else z.2.1.1

theorem stepCoordinates_of_mem (n : ℕ)
    (hn : n < (collapseOrder D.root).length)
    (z : unitInterval × D.stage n)
    (hz : z.2.1 ∈ D.toIntrinsic.faceCarrier (D.currentFace n hn).1) :
    D.stepCoordinates n hn z =
      triangleCollapseCoordinates (D.currentCoordinates n hn) z.1.1 z.2.1.1 := by
  classical
  simp [stepCoordinates, hz]

theorem stepCoordinates_of_not_mem (n : ℕ)
    (hn : n < (collapseOrder D.root).length)
    (z : unitInterval × D.stage n)
    (hz : z.2.1 ∉ D.toIntrinsic.faceCarrier (D.currentFace n hn).1) :
    D.stepCoordinates n hn z = z.2.1.1 := by
  classical
  simp [stepCoordinates, hz]

theorem continuous_collapseCoordinates_current (n : ℕ)
    (hn : n < (collapseOrder D.root).length) :
    Continuous fun z : unitInterval × D.stage n =>
      triangleCollapseCoordinates (D.currentCoordinates n hn) z.1.1 z.2.1.1 := by
  let C := D.currentCoordinates n hn
  change Continuous fun z : unitInterval × D.stage n =>
    triangleCollapseCoordinates C z.1.1 z.2.1.1
  apply continuous_pi
  intro v
  have hs : Continuous fun z : unitInterval × D.stage n => z.1.1 := by
    fun_prop
  have hx (w : V) : Continuous fun z : unitInterval × D.stage n => z.2.1.1 w :=
    (continuous_apply w).comp
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
  have hm : Continuous fun z : unitInterval × D.stage n =>
      min (z.2.1.1 C.a) (z.2.1.1 C.b) :=
    (hx C.a).min (hx C.b)
  by_cases hva : v = C.a
  · subst v
    convert (hx C.a).sub (hs.mul hm) using 1
    funext z
    simp [triangleCollapseCoordinates, triangleCollapseWeight, C.hab, C.hac]
    ring
  by_cases hvb : v = C.b
  · subst v
    convert (hx C.b).sub (hs.mul hm) using 1
    funext z
    simp [triangleCollapseCoordinates, triangleCollapseWeight, C.hab, C.hbc]
    ring
  by_cases hvc : v = C.c
  · subst v
    have htwo : Continuous fun _ : unitInterval × D.stage n => (2 : ℝ) :=
      continuous_const
    convert (hx C.c).add ((htwo.mul hs).mul hm) using 1
    funext z
    simp [triangleCollapseCoordinates, triangleCollapseWeight, C.hac, C.hbc]
  · simpa [triangleCollapseCoordinates, hva, hvb, hvc] using hx v

/-- The piecewise elementary-collapse coordinate formula is continuous across the closed overlap
because the triangle formula is the identity there. -/
theorem continuous_stepCoordinates (n : ℕ)
    (hn : n < (collapseOrder D.root).length) :
    Continuous (D.stepCoordinates n hn) := by
  classical
  let A : Set (unitInterval × D.stage n) :=
    {z | z.2.1 ∈ D.toIntrinsic.faceCarrier (D.currentFace n hn).1}
  let B : Set (unitInterval × D.stage n) :=
    {z | z.2.1 ∈ D.stage (n + 1)}
  have hAclosed : IsClosed A :=
    (D.toIntrinsic.faceCarrier_closed (D.currentFace n hn).1).preimage
      (continuous_subtype_val.comp continuous_snd)
  have hBclosed : IsClosed B :=
    (D.stage_closed (n + 1)).preimage
      (continuous_subtype_val.comp continuous_snd)
  have hcompl : Aᶜ ⊆ B := by
    intro z hz
    change z.2.1 ∉ D.toIntrinsic.faceCarrier (D.currentFace n hn).1 at hz
    change z.2.1 ∈ D.stage (n + 1)
    have hzStage : z.2.1 ∈ D.stage n := z.2.2
    have hzUnion := (Set.ext_iff.mp (D.stage_eq_faceCarrier_union_succ n hn)
      z.2.1).mp hzStage
    exact hzUnion.resolve_left hz
  have hboundary : ∀ z ∈ frontier A,
      triangleCollapseCoordinates (D.currentCoordinates n hn) z.1.1 z.2.1.1 =
        z.2.1.1 := by
    intro z hz
    have hzA : z ∈ A := hAclosed.frontier_subset hz
    have hzClosureCompl : z ∈ closure Aᶜ := by
      apply frontier_subset_closure
      rwa [frontier_compl]
    have hzClosureB : z ∈ closure B := closure_mono hcompl hzClosureCompl
    have hzB : z ∈ B := by simpa [hBclosed.closure_eq] using hzClosureB
    have hfixed := D.faceCarrier_inter_stage_succ_fixed n hn z.2.1 hzA hzB
    let xf : {x : D.toIntrinsic.realization //
        x ∈ D.toIntrinsic.faceCarrier (D.currentFace n hn).1} := ⟨z.2.1, hzA⟩
    have hpoint := triangleCollapsePoint_fixed (D.currentFace n hn).2
      (D.currentCoordinates n hn) z.1 xf hfixed
    have hval := congrArg Subtype.val hpoint
    exact hval
  let step : unitInterval × D.stage n → V → ℝ := fun z =>
      if z ∈ A then
        triangleCollapseCoordinates (D.currentCoordinates n hn) z.1.1 z.2.1.1
      else z.2.1.1
  have hstep : D.stepCoordinates n hn = step := by
    funext z
    by_cases hz : z.2.1 ∈ D.toIntrinsic.faceCarrier (D.currentFace n hn).1
    · rw [D.stepCoordinates_of_mem n hn z hz]
      simp [step, A, hz]
    · rw [D.stepCoordinates_of_not_mem n hn z hz]
      simp [step, A, hz]
  rw [hstep]
  exact continuous_if hboundary
      (D.continuous_collapseCoordinates_current n hn).continuousOn
      (by fun_prop : Continuous fun z : unitInterval × D.stage n => z.2.1.1).continuousOn

/-- One elementary-collapse homotopy, valued in the current closed stage. -/
noncomputable def stepHomotopy (n : ℕ)
    (hn : n < (collapseOrder D.root).length) :
    unitInterval × D.stage n → D.stage n := by
  classical
  intro z
  let y := D.stepCoordinates n hn z
  have hyRealization : y ∈ GeometricRealization V F := by
    by_cases hx : z.2.1 ∈ D.toIntrinsic.faceCarrier (D.currentFace n hn).1
    · rw [show y = triangleCollapseCoordinates (D.currentCoordinates n hn)
          z.1.1 z.2.1.1 by
        exact D.stepCoordinates_of_mem n hn z hx]
      exact (triangleCollapsePoint (D.currentFace n hn).2
        (D.currentCoordinates n hn) z.1 ⟨z.2.1, hx⟩).2
    · rw [show y = z.2.1.1 by exact D.stepCoordinates_of_not_mem n hn z hx]
      exact z.2.1.2
  let yRealization : D.toIntrinsic.realization := ⟨y, hyRealization⟩
  refine ⟨yRealization, ?_⟩
  by_cases hx : z.2.1 ∈ D.toIntrinsic.faceCarrier (D.currentFace n hn).1
  · apply D.faceCarrier_current_subset_stage n hn
    intro v hv
    change y v = 0
    rw [show y = triangleCollapseCoordinates (D.currentCoordinates n hn)
        z.1.1 z.2.1.1 by
      exact D.stepCoordinates_of_mem n hn z hx]
    exact triangleCollapseCoordinates_support
      (D.currentCoordinates n hn) z.1.1 hx v hv
  ·
    have hy : yRealization = z.2.1 := by
      apply Subtype.ext
      exact D.stepCoordinates_of_not_mem n hn z hx
    rw [hy]
    exact z.2.2

theorem stepHomotopy_coe_of_mem (n : ℕ)
    (hn : n < (collapseOrder D.root).length)
    (z : unitInterval × D.stage n)
    (hx : z.2.1 ∈ D.toIntrinsic.faceCarrier (D.currentFace n hn).1) :
    (D.stepHomotopy n hn z).1 =
      triangleCollapsePoint (D.currentFace n hn).2
        (D.currentCoordinates n hn) z.1 ⟨z.2.1, hx⟩ := by
  classical
  apply Subtype.ext
  exact D.stepCoordinates_of_mem n hn z hx

theorem stepHomotopy_coe_of_not_mem (n : ℕ)
    (hn : n < (collapseOrder D.root).length)
    (z : unitInterval × D.stage n)
    (hx : z.2.1 ∉ D.toIntrinsic.faceCarrier (D.currentFace n hn).1) :
    (D.stepHomotopy n hn z).1 = z.2.1 := by
  classical
  apply Subtype.ext
  exact D.stepCoordinates_of_not_mem n hn z hx

@[simp] theorem stepHomotopy_val (n : ℕ)
    (hn : n < (collapseOrder D.root).length)
    (z : unitInterval × D.stage n) :
    (D.stepHomotopy n hn z).1.1 = D.stepCoordinates n hn z := by
  classical
  by_cases hx : z.2.1 ∈ D.toIntrinsic.faceCarrier (D.currentFace n hn).1
  · rw [D.stepHomotopy_coe_of_mem n hn z hx]
    change triangleCollapseCoordinates (D.currentCoordinates n hn) z.1.1 z.2.1.1 = _
    rw [D.stepCoordinates_of_mem n hn z hx]
  · rw [D.stepHomotopy_coe_of_not_mem n hn z hx]
    rw [D.stepCoordinates_of_not_mem n hn z hx]

theorem continuous_stepHomotopy (n : ℕ)
    (hn : n < (collapseOrder D.root).length) :
    Continuous (D.stepHomotopy n hn) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  exact D.continuous_stepCoordinates n hn

theorem stepHomotopy_zero (n : ℕ)
    (hn : n < (collapseOrder D.root).length) (x : D.stage n) :
    D.stepHomotopy n hn (0, x) = x := by
  apply Subtype.ext
  apply Subtype.ext
  classical
  by_cases hx : x.1 ∈ D.toIntrinsic.faceCarrier (D.currentFace n hn).1
  · have hpoint := triangleCollapsePoint_zero (D.currentFace n hn).2
        (D.currentCoordinates n hn)
        (⟨x.1, hx⟩ : {y : D.toIntrinsic.realization //
          y ∈ D.toIntrinsic.faceCarrier (D.currentFace n hn).1})
    rw [D.stepHomotopy_coe_of_mem n hn (0, x) hx]
    exact congrArg Subtype.val hpoint
  · rw [D.stepHomotopy_coe_of_not_mem n hn (0, x) hx]

theorem stepHomotopy_fixed_next (n : ℕ)
    (hn : n < (collapseOrder D.root).length) (s : unitInterval)
    (x : D.stage (n + 1)) :
    D.stepHomotopy n hn (s, ⟨x.1, D.stage_succ_subset n x.2⟩) =
      ⟨x.1, D.stage_succ_subset n x.2⟩ := by
  apply Subtype.ext
  apply Subtype.ext
  classical
  by_cases hx : x.1 ∈ D.toIntrinsic.faceCarrier (D.currentFace n hn).1
  · have hfixed := D.faceCarrier_inter_stage_succ_fixed n hn x.1 hx x.2
    have hpoint := triangleCollapsePoint_fixed (D.currentFace n hn).2
      (D.currentCoordinates n hn) s
      (⟨x.1, hx⟩ : {y : D.toIntrinsic.realization //
        y ∈ D.toIntrinsic.faceCarrier (D.currentFace n hn).1}) hfixed
    rw [D.stepHomotopy_coe_of_mem n hn
      (s, ⟨x.1, D.stage_succ_subset n x.2⟩) hx]
    exact congrArg Subtype.val hpoint
  · rw [D.stepHomotopy_coe_of_not_mem n hn
      (s, ⟨x.1, D.stage_succ_subset n x.2⟩) hx]

theorem stepHomotopy_one_mem_next (n : ℕ)
    (hn : n < (collapseOrder D.root).length) (x : D.stage n) :
    (D.stepHomotopy n hn (1, x)).1 ∈ D.stage (n + 1) := by
  classical
  by_cases hx : x.1 ∈ D.toIntrinsic.faceCarrier (D.currentFace n hn).1
  · let xf : {x : D.toIntrinsic.realization //
        x ∈ D.toIntrinsic.faceCarrier (D.currentFace n hn).1} := ⟨x.1, hx⟩
    rw [D.stepHomotopy_coe_of_mem n hn (1, x) hx]
    convert D.collapsePoint_one_mem_stage_succ n hn xf using 1
    rfl
  · have hxStage : x.1 ∈ D.stage n := x.2
    have hxUnion := (Set.ext_iff.mp (D.stage_eq_faceCarrier_union_succ n hn)
      x.1).mp hxStage
    rw [D.stepHomotopy_coe_of_not_mem n hn (1, x) hx]
    exact hxUnion.resolve_left hx

/-- The endpoint retraction of one elementary-collapse homotopy. -/
noncomputable def stepRetraction (n : ℕ)
    (hn : n < (collapseOrder D.root).length) :
    D.stage n → D.stage (n + 1) := fun x =>
  ⟨(D.stepHomotopy n hn (1, x)).1, D.stepHomotopy_one_mem_next n hn x⟩

theorem continuous_stepRetraction (n : ℕ)
    (hn : n < (collapseOrder D.root).length) :
    Continuous (D.stepRetraction n hn) := by
  apply Continuous.subtype_mk
  exact continuous_subtype_val.comp
    ((D.continuous_stepHomotopy n hn).comp
      (by fun_prop))

/-- The canonical inclusion of the next collapse stage in the current one. -/
def stepInclusion (n : ℕ) : D.stage (n + 1) → D.stage n :=
  fun x => ⟨x.1, D.stage_succ_subset n x.2⟩

theorem continuous_stepInclusion (n : ℕ) : Continuous (D.stepInclusion n) := by
  apply Continuous.subtype_mk
  exact continuous_subtype_val

noncomputable def stepRetractionContinuousMap (n : ℕ)
    (hn : n < (collapseOrder D.root).length) :
    C(D.stage n, D.stage (n + 1)) :=
  ⟨D.stepRetraction n hn, D.continuous_stepRetraction n hn⟩

def stepInclusionContinuousMap (n : ℕ) : C(D.stage (n + 1), D.stage n) :=
  ⟨D.stepInclusion n, D.continuous_stepInclusion n⟩

/-- One elementary collapse as a homotopy from the identity to inclusion after retraction. -/
noncomputable def stepHomotopyData (n : ℕ)
    (hn : n < (collapseOrder D.root).length) :
    ContinuousMap.Homotopy (ContinuousMap.id (D.stage n))
      ((D.stepInclusionContinuousMap n).comp
        (D.stepRetractionContinuousMap n hn)) where
  toFun := D.stepHomotopy n hn
  continuous_toFun := D.continuous_stepHomotopy n hn
  map_zero_left := D.stepHomotopy_zero n hn
  map_one_left := by
    intro x
    rfl

theorem stepRetraction_inclusion (n : ℕ)
    (hn : n < (collapseOrder D.root).length) (x : D.stage (n + 1)) :
    D.stepRetraction n hn (D.stepInclusion n x) = x := by
  have hstage := D.stepHomotopy_fixed_next n hn 1 x
  have hval : (D.stepHomotopy n hn
      (1, ⟨x.1, D.stage_succ_subset n x.2⟩)).1 = x.1 :=
    congrArg (fun y : D.stage n => y.1) hstage
  exact Subtype.ext hval

/-- Every elementary free-face deletion is a homotopy equivalence, with the geometric retraction
and literal stage inclusion as its two maps. -/
noncomputable def stepHomotopyEquiv (n : ℕ)
    (hn : n < (collapseOrder D.root).length) :
    ContinuousMap.HomotopyEquiv (D.stage n) (D.stage (n + 1)) where
  toFun := D.stepRetractionContinuousMap n hn
  invFun := D.stepInclusionContinuousMap n
  left_inv := ⟨(D.stepHomotopyData n hn).symm⟩
  right_inv := by
    have heq : (D.stepRetractionContinuousMap n hn).comp
        (D.stepInclusionContinuousMap n) = ContinuousMap.id (D.stage (n + 1)) := by
      apply ContinuousMap.ext
      intro x
      exact D.stepRetraction_inclusion n hn x
    rw [heq]

/-- The composite of the first `n` elementary homotopy equivalences. -/
noncomputable def stageHomotopyEquiv (D : RootedCollapseData F) :
    ∀ (n : ℕ), n ≤ (collapseOrder D.root).length →
      ContinuousMap.HomotopyEquiv (D.stage 0) (D.stage n)
  | 0, _ => ContinuousMap.HomotopyEquiv.refl (D.stage 0)
  | n + 1, hn =>
      (stageHomotopyEquiv D n (Nat.le_of_succ_le hn)).trans
        (D.stepHomotopyEquiv n (Nat.lt_of_succ_le hn))

/-- The forward map of the finite collapse is onto at every stage.  Unlike a general homotopy
equivalence, this follows from the literal inclusion/right-inverse equation at each elementary
collapse. -/
theorem stageHomotopyEquiv_surjective (D : RootedCollapseData F) :
    ∀ (n : ℕ) (hn : n ≤ (collapseOrder D.root).length),
      Function.Surjective (stageHomotopyEquiv D n hn)
  | 0, _ => fun y => ⟨y, rfl⟩
  | n + 1, hn => by
      have hprev := stageHomotopyEquiv_surjective D n (Nat.le_of_succ_le hn)
      have hstep : Function.Surjective
          (D.stepRetraction n (Nat.lt_of_succ_le hn)) := by
        intro y
        exact ⟨D.stepInclusion n y,
          D.stepRetraction_inclusion n (Nat.lt_of_succ_le hn) y⟩
      change Function.Surjective fun x =>
        D.stepRetraction n (Nat.lt_of_succ_le hn)
          (stageHomotopyEquiv D n (Nat.le_of_succ_le hn) x)
      exact hstep.comp hprev

/-- The full triangulated carrier is homotopy equivalent to the terminal one-dimensional
collapse stage. -/
noncomputable def terminalHomotopyEquiv :
    ContinuousMap.HomotopyEquiv (D.stage 0)
      (D.stage (collapseOrder D.root).length) :=
  stageHomotopyEquiv D _ (le_refl _)

theorem terminalHomotopyEquiv_surjective :
    Function.Surjective D.terminalHomotopyEquiv :=
  D.stageHomotopyEquiv_surjective _ (le_refl _)

omit [Fintype V] in
theorem removedFaces_length :
    D.removedFaces (collapseOrder D.root).length = Finset.univ := by
  ext f
  simp [removedFaces, (collapseOrder_perm D.root).mem_iff]

/-- No two-dimensional face remains at the terminal stage. -/
theorem terminalStage_eq_edges_vertices :
    D.stage (collapseOrder D.root).length =
      (⋃ e : D.ActiveEdge (collapseOrder D.root).length,
        D.toIntrinsic.faceCarrier e.1) ∪
      (⋃ v : UsedVertex (F := F), D.toIntrinsic.faceCarrier {v.1}) := by
  rw [stage]
  have hempty : (⋃ f : D.ActiveFace (collapseOrder D.root).length,
      D.toIntrinsic.faceCarrier f.1.1) = (∅ : Set D.toIntrinsic.realization) := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    rcases Set.mem_iUnion.mp hx with ⟨f, _⟩
    apply f.2
    exact (Finset.ext_iff.mp D.removedFaces_length f.1).mpr (Finset.mem_univ _)
  rw [hempty, Set.empty_union]

end LeanEval.Topology.ClassificationOfSurfaces.TriangleFamily.RootedCollapseData

namespace Submission.AmbientC1CompactSurface

open Set
open LeanEval.Geometry

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold mℂ 1 X]

/-- A circle component of an ambient C¹ frontier contains a point outside any prescribed finite
range.  This is used to choose boundary points away from the vertices of a finite
triangulation. -/
theorem exists_boundaryComponent_point_not_in_finite_range
    (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier))
    {V : Type*} [Finite V] (g : V → X) :
    ∃ z : K.BoundaryComponentType c,
      K.boundaryComponentInclusion c z ∉ Set.range g := by
  let _ : Infinite (K.BoundaryComponentType c) :=
    let _ : Infinite (Set.Ioo (0 : ℝ) Real.pi) :=
      Set.Ioo.infinite Real.pi_pos
    let circleArc : Set.Ioo (0 : ℝ) Real.pi → Circle := fun z => Circle.exp z.1
    have hArc : Function.Injective circleArc := by
      intro z w hzw
      apply Subtype.ext
      exact Circle.exp_injOn_Icc (a := 0) (b := Real.pi)
        (by linarith [Real.pi_pos]) (Set.Ioo_subset_Icc_self z.2)
          (Set.Ioo_subset_Icc_self w.2) hzw
    let _ : Infinite Circle := Infinite.of_injective circleArc hArc
    Infinite.of_injective
      (BoundaryComponentType.boundaryComponentCircleData K c).homeomorph
      (BoundaryComponentType.boundaryComponentCircleData K c).homeomorph.injective
  have hinfinite :
      (Set.range (K.boundaryComponentInclusion c)).Infinite :=
    Set.infinite_range_of_injective
      (K.boundaryComponentInclusion_isEmbedding c).injective
  have hfinite : (Set.range g).Finite := Set.finite_range g
  obtain ⟨x, hxBoundary, hxNot⟩ := hinfinite.exists_notMem_finite hfinite
  obtain ⟨z, rfl⟩ := hxBoundary
  exact ⟨z, hxNot⟩

end Submission.AmbientC1CompactSurface

namespace Submission.AmbientC1SurfaceLayer

open Set
open LeanEval.Geometry
open LeanEval.Topology.ClassificationOfSurfaces
open LeanEval.Topology.ClassificationOfSurfaces.Moise

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold mℂ 1 X]
  (K L : AmbientC1CompactSurface X)

/-- Every connected layer component has a valence-one triangulation edge on its outgoing stage
frontier.  Choosing the point away from the finite vertex set forces the Radó boundary face
through it to be an edge rather than a singleton. -/
theorem exists_outgoing_boundary_root_edge
    (hKL : K.carrier ⊆ interior L.carrier) (hKFull : IsFull K.carrier)
    (q : ambientC1SurfaceLayer K L) :
    let S := componentSurface K L hKL q
    let _ : ChartedSpace (EuclideanHalfSpace 2) S.carrier :=
      S.chartedSpaceCarrierC1
    let D := componentTriangulation K L hKL q
    ∃ t ∈ D.triangulation.faces, ∃ e : Finset D.triangulation.Vertex,
      e ⊆ t ∧ e.card = 2 ∧
        (D.triangulation.faces.filter fun u => e ⊆ u).card = 1 ∧
          ∃ x : D.triangulation.toIntrinsic.realization,
            x ∈ D.triangulation.toIntrinsic.faceCarrier e ∧
              (D.triangulation.embed x).1 ∈ frontier L.carrier := by
  dsimp only
  let S := componentSurface K L hKL q
  let _ : ChartedSpace (EuclideanHalfSpace 2) S.carrier :=
    S.chartedSpaceCarrierC1
  let D := componentTriangulation K L hKL q
  let T := D.triangulation
  obtain ⟨p, hpComponent, hpOuter⟩ :=
    component_inter_outer_frontier_nonempty K L hKL hKFull q
  let pOuter : frontier L.carrier := ⟨p, hpOuter⟩
  let c : ConnectedComponents (frontier L.carrier) := ConnectedComponents.mk pOuter
  have hpBoundaryComponent : p ∈ ambientBoundaryComponent L c := by
    rw [show c = ConnectedComponents.mk pOuter by rfl,
      AmbientBoundaryComponent.apply_mk]
    exact ⟨pOuter, mem_connectedComponent, rfl⟩
  have hboundaryComponentLayer :
      ambientBoundaryComponent L c ⊆ ambientC1SurfaceLayer K L := by
    intro z hz
    have hzOuter : z ∈ frontier L.carrier :=
      AmbientBoundaryComponent.subset_frontier c hz
    have hzLayerFrontier : z ∈ frontier (ambientC1SurfaceLayer K L) :=
      outgoing_frontier_subset_layer_frontier K L hKL hzOuter
    exact (isClosed K L).frontier_subset hzLayerFrontier
  have hboundaryComponentAtP :
      ambientBoundaryComponent L c ⊆
        connectedComponentIn (ambientC1SurfaceLayer K L) p :=
    (AmbientBoundaryComponent.isConnected c).isPreconnected.subset_connectedComponentIn
      hpBoundaryComponent hboundaryComponentLayer
  have hcomponentEq :
      connectedComponentIn (ambientC1SurfaceLayer K L) q =
        connectedComponentIn (ambientC1SurfaceLayer K L) p :=
    connectedComponentIn_eq hpComponent
  have hboundaryComponentComponent :
      ambientBoundaryComponent L c ⊆ componentCarrier K L q := by
    rw [componentCarrier, hcomponentEq]
    exact hboundaryComponentAtP
  let vertexAmbient : T.toIntrinsic.UsedVertex → X := fun v =>
    (T.embed (T.toIntrinsic.vertexPoint v)).1
  obtain ⟨z, hzNotVertex⟩ :=
    AmbientC1CompactSurface.exists_boundaryComponent_point_not_in_finite_range
      L c vertexAmbient
  let yX : X := L.boundaryComponentInclusion c z
  have hyBoundaryComponent : yX ∈ ambientBoundaryComponent L c := by
    rw [← L.range_boundaryComponentInclusion c]
    exact ⟨z, rfl⟩
  have hyComponent : yX ∈ componentCarrier K L q :=
    hboundaryComponentComponent hyBoundaryComponent
  let y : S.carrier := ⟨yX, hyComponent⟩
  have hyNotVertex (v : T.toIntrinsic.UsedVertex) :
      y ≠ T.embed (T.toIntrinsic.vertexPoint v) := by
    intro hy
    apply hzNotVertex
    refine ⟨v, ?_⟩
    change vertexAmbient v = yX
    exact (congrArg Subtype.val hy).symm
  have hyOuter : y.1 ∈ frontier L.carrier :=
    AmbientBoundaryComponent.subset_frontier c hyBoundaryComponent
  have hySupport : y ∈ T.support := by
    rw [D.covers]
    exact mem_univ y
  change y ∈ Set.range T.embed at hySupport
  obtain ⟨x, hxy⟩ := hySupport
  obtain ⟨t, ht, hxt⟩ := x.2.2
  have hxtCarrier : x ∈ T.toIntrinsic.faceCarrier t := hxt
  obtain ⟨b, hbt, hbcard, hbregular⟩ :=
    D.boundary_facewise_regular t ht
  have hyBoundary :
      (modelWithCornersEuclideanHalfSpace 2).IsBoundaryPoint y :=
    (componentSurface_isBoundaryPoint_iff_frontiers K L hKL q y).mpr
      (Or.inr hyOuter)
  have hxBoundary :
      T.embed x ∈ (modelWithCornersEuclideanHalfSpace 2).boundary S.carrier := by
    rw [hxy]
    exact hyBoundary
  have hxb : x ∈ T.toIntrinsic.faceCarrier b :=
    (hbregular x hxtCarrier).mp hxBoundary
  have hbTwo : b.card = 2 := by
    by_contra hne
    have hbleOne : b.card ≤ 1 := by omega
    obtain ⟨v, hxv⟩ :=
      T.toIntrinsic.exists_eq_vertexPoint_of_mem_faceCarrier_of_card_le_one
        ⟨t, ht⟩ hbt hbleOne hxb
    apply hyNotVertex v
    rw [← hxy, hxv]
  have hbIncidence :
      (T.faces.filter fun u => b ⊆ u).card = 1 :=
    incident_faces_card_eq_one_of_boundary_face T D.edge_valence_le_two
      ht hbt hbTwo hbregular
  refine ⟨t, ht, b, hbt, hbTwo, hbIncidence, x, hxb, ?_⟩
  rw [hxy]
  exact hyOuter

end Submission.AmbientC1SurfaceLayer
