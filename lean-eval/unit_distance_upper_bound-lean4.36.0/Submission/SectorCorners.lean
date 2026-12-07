import Submission.SectorRotation

namespace Submission.SectorCorners

open scoped Classical Finset
open Submission.CircleArcs Submission.SectorGeometry

abbrev Plane := EuclideanSpace ℝ (Fin 2)

variable {P : Finset Plane} (S : Finset ↥P)
  (F : Finset (Sym2 ↥P))
  (hsupport : ∀ e ∈ F, e.toFinset ⊆ S)
  (hsimple : F ⊆ simpleArcEdgesInP P)
  (k : SectorIndex) (hsector : F ⊆
    Submission.SectorCombinatorics.sectorEdgesInP P k)
  (T : Submission.SpanningForest.Selection ↥S
    (Submission.PlanarSparsity.restrictedEdges S F hsupport))

include hsimple

/-- The restricted edge represented by a non-tree edge subtype. -/
noncomputable def nonTreeEdge
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset)) :
    ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport) :=
  ⟨e.1, (Finset.mem_sdiff.1 e.2).1⟩

private lemma restricted_not_diag :
    ∀ e ∈ Submission.PlanarSparsity.restrictedEdges S F hsupport,
      ¬e.IsDiag :=
  fun _e he =>
    Submission.PlanarSparsity.restrictedEdges_not_isDiag
      S F hsimple hsupport he

/-- A first-endpoint seed dart using a local classical edge-difference
instance, hidden behind the ambient problem's canonical subtype. -/
noncomputable def firstEndpointDart
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset)) :
    T.graph.Dart := by
  have he :
      e.1 ∈ Submission.PlanarSparsity.restrictedEdges S F hsupport ∧
        e.1 ∉ T.graph.edgeFinset :=
    Finset.mem_sdiff.1 e.2
  letI : DecidableEq ↥S := Classical.decEq _
  let e' :
      ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
        T.graph.edgeFinset) :=
    ⟨e.1, Finset.mem_sdiff.2 he⟩
  exact
    Submission.ForestContour.firstEndpointDart T
      (restricted_not_diag S F hsupport hsimple) e'

@[simp]
lemma firstEndpointDart_fst
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset)) :
    (firstEndpointDart S F hsupport hsimple T e).fst = e.1.out.1 := by
  classical
  simp [firstEndpointDart]

/-- A second-endpoint seed dart with the same instance bridge as
`firstEndpointDart`. -/
noncomputable def secondEndpointDart
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset)) :
    T.graph.Dart := by
  have he :
      e.1 ∈ Submission.PlanarSparsity.restrictedEdges S F hsupport ∧
        e.1 ∉ T.graph.edgeFinset :=
    Finset.mem_sdiff.1 e.2
  letI : DecidableEq ↥S := Classical.decEq _
  let e' :
      ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
        T.graph.edgeFinset) :=
    ⟨e.1, Finset.mem_sdiff.2 he⟩
  exact
    Submission.ForestContour.secondEndpointDart T
      (restricted_not_diag S F hsupport hsimple) e'

@[simp]
lemma secondEndpointDart_fst
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset)) :
    (secondEndpointDart S F hsupport hsimple T e).fst = e.1.out.2 := by
  classical
  simp [secondEndpointDart]

/-- In a nonempty vertex star, take the first forest neighbor whose tangent
key is strictly above `q`; if there is none, wrap around to the first
neighbor. -/
noncomputable def nextNeighbor
    (v : ↥S) (q : ℝ) (w₀ : T.graph.neighborSet v) :
    T.graph.neighborSet v := by
  letI : LinearOrder (T.graph.neighborSet v) :=
    Submission.OrderedRotation.neighborOrder T.graph
      (Submission.SectorRotation.dartGermKey
        S F hsupport hsimple T)
      (Submission.SectorRotation.dartGermKey_injective_on_star
        S F hsupport hsimple k hsector T)
      v
  let above : Finset (T.graph.neighborSet v) :=
    Finset.univ.filter fun w =>
      q < Submission.SectorRotation.dartGermKey
        S F hsupport hsimple T (T.graph.dartOfNeighborSet v w)
  if habove : above.Nonempty then
    exact above.min' habove
  else
    exact (Finset.univ : Finset (T.graph.neighborSet v)).min'
      ⟨w₀, Finset.mem_univ _⟩

/-- `nextNeighbor` is either the least tangent germ strictly above `q`, or,
when no such germ exists, the least germ in the whole star. -/
lemma nextNeighbor_key_spec
    (v : ↥S) (q : ℝ) (w₀ : T.graph.neighborSet v) :
    let key : T.graph.neighborSet v → ℝ :=
      fun w =>
        Submission.SectorRotation.dartGermKey
          S F hsupport hsimple T (T.graph.dartOfNeighborSet v w)
    (q < key
          (nextNeighbor S F hsupport hsimple k hsector T v q w₀) ∧
        ∀ w, q < key w →
          key (nextNeighbor
            S F hsupport hsimple k hsector T v q w₀) ≤ key w) ∨
      ((∀ w, key w ≤ q) ∧
        ∀ w, key (nextNeighbor
          S F hsupport hsimple k hsector T v q w₀) ≤ key w) := by
  dsimp only
  classical
  let key : T.graph.neighborSet v → ℝ :=
    fun w =>
      Submission.SectorRotation.dartGermKey
        S F hsupport hsimple T (T.graph.dartOfNeighborSet v w)
  letI : LinearOrder (T.graph.neighborSet v) :=
    Submission.OrderedRotation.neighborOrder T.graph
      (Submission.SectorRotation.dartGermKey
        S F hsupport hsimple T)
      (Submission.SectorRotation.dartGermKey_injective_on_star
        S F hsupport hsimple k hsector T)
      v
  let above : Finset (T.graph.neighborSet v) :=
    Finset.univ.filter fun w => q < key w
  by_cases habove : above.Nonempty
  · have hnext :
        nextNeighbor S F hsupport hsimple k hsector T v q w₀ =
          above.min' habove := by
      simp [nextNeighbor, above, key, habove]
    rw [hnext]
    left
    constructor
    · exact (Finset.mem_filter.1 (Finset.min'_mem above habove)).2
    · intro w hw
      change @LE.le _ (Submission.OrderedRotation.neighborOrder T.graph
          (Submission.SectorRotation.dartGermKey S F hsupport hsimple T)
          (Submission.SectorRotation.dartGermKey_injective_on_star
            S F hsupport hsimple k hsector T) v).toLE
        (above.min' habove) w
      exact
        Finset.min'_le above w
          (Finset.mem_filter.2 ⟨Finset.mem_univ w, hw⟩)
  · have hnext :
        nextNeighbor S F hsupport hsimple k hsector T v q w₀ =
          (Finset.univ : Finset (T.graph.neighborSet v)).min'
            ⟨w₀, Finset.mem_univ w₀⟩ := by
      simp [nextNeighbor, above, key, habove]
    rw [hnext]
    right
    constructor
    · intro w
      apply le_of_not_gt
      intro hw
      apply habove
      exact
        ⟨w, Finset.mem_filter.2
          ⟨Finset.mem_univ w, hw⟩⟩
    · intro w
      change @LE.le _ (Submission.OrderedRotation.neighborOrder T.graph
          (Submission.SectorRotation.dartGermKey S F hsupport hsimple T)
          (Submission.SectorRotation.dartGermKey_injective_on_star
            S F hsupport hsimple k hsector T) v).toLE
        ((Finset.univ : Finset (T.graph.neighborSet v)).min'
            ⟨w₀, Finset.mem_univ w₀⟩) w
      exact
        Finset.min'_le
          (Finset.univ : Finset (T.graph.neighborSet v))
          w (Finset.mem_univ w)

/-- Every forest tangent germ above `q` lies weakly above the selected
successor germ. -/
lemma nextNeighbor_key_le_of_lt
    (v : ↥S) (q : ℝ) (w₀ w : T.graph.neighborSet v)
    (hw :
      q <
        Submission.SectorRotation.dartGermKey
          S F hsupport hsimple T (T.graph.dartOfNeighborSet v w)) :
    Submission.SectorRotation.dartGermKey
        S F hsupport hsimple T
        (T.graph.dartOfNeighborSet v
          (nextNeighbor S F hsupport hsimple k hsector T v q w₀)) ≤
      Submission.SectorRotation.dartGermKey
        S F hsupport hsimple T (T.graph.dartOfNeighborSet v w) := by
  rcases
      nextNeighbor_key_spec
        S F hsupport hsimple k hsector T v q w₀ with
    h | h
  · exact h.2 w hw
  · exact h.2 w

/-- No forest tangent germ lies strictly between `q` and the selected
successor germ. -/
lemma not_key_mem_Ioo_nextNeighbor
    (v : ↥S) (q : ℝ) (w₀ w : T.graph.neighborSet v) :
    ¬(Submission.SectorRotation.dartGermKey
          S F hsupport hsimple T (T.graph.dartOfNeighborSet v w) ∈
        Set.Ioo q
          (Submission.SectorRotation.dartGermKey
            S F hsupport hsimple T
            (T.graph.dartOfNeighborSet v
              (nextNeighbor
                S F hsupport hsimple k hsector T v q w₀)))) := by
  intro hw
  have hle :=
    nextNeighbor_key_le_of_lt
      S F hsupport hsimple k hsector T v q w₀ w hw.1
  exact (not_lt_of_ge hle) hw.2

/-- The corresponding outgoing forest dart. -/
noncomputable def nextDart
    (v : ↥S) (q : ℝ) (d₀ : T.graph.Dart)
    (hd₀ : d₀.fst = v) :
    T.graph.Dart :=
  T.graph.dartOfNeighborSet v
    (nextNeighbor S F hsupport hsimple k hsector T v q
      ⟨d₀.snd, by simpa [hd₀] using d₀.adj⟩)

@[simp]
lemma nextDart_fst
    (v : ↥S) (q : ℝ) (d₀ : T.graph.Dart)
    (hd₀ : d₀.fst = v) :
    (nextDart S F hsupport hsimple k hsector T v q d₀ hd₀).fst = v :=
  rfl

/-- No outgoing forest dart at `v` has tangent key strictly between `q`
and the successor dart selected after `q`. -/
lemma not_dartGermKey_mem_Ioo_nextDart
    (v : ↥S) (q : ℝ) (d₀ d : T.graph.Dart)
    (hd₀ : d₀.fst = v) (hd : d.fst = v) :
    ¬(Submission.SectorRotation.dartGermKey
          S F hsupport hsimple T d ∈
        Set.Ioo q
          (Submission.SectorRotation.dartGermKey
            S F hsupport hsimple T
            (nextDart
              S F hsupport hsimple k hsector T v q d₀ hd₀))) := by
  let w₀ : T.graph.neighborSet v :=
    ⟨d₀.snd, by simpa [hd₀] using d₀.adj⟩
  let w : T.graph.neighborSet v :=
    ⟨d.snd, by simpa [hd] using d.adj⟩
  have hw₀ :
      T.graph.dartOfNeighborSet v w₀ = d₀ := by
    apply SimpleGraph.Dart.ext
    exact Prod.ext hd₀.symm rfl
  have hw :
      T.graph.dartOfNeighborSet v w = d := by
    apply SimpleGraph.Dart.ext
    exact Prod.ext hd.symm rfl
  simpa [nextDart, w₀, w, hw₀, hw] using
    not_key_mem_Ioo_nextNeighbor
      S F hsupport hsimple k hsector T v q w₀ w

/-- The tangent key of the first endpoint germ of a non-tree edge. -/
noncomputable def firstGermKey
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset)) : ℝ :=
  Submission.SectorRotation.edgeGermKey
    S F hsupport hsimple (nonTreeEdge S F hsupport T e) e.1.out.1

/-- The tangent key of the second endpoint germ of a non-tree edge. -/
noncomputable def secondGermKey
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset)) : ℝ :=
  Submission.SectorRotation.edgeGermKey
    S F hsupport hsimple (nonTreeEdge S F hsupport T e) e.1.out.2

include hsector

/-- The two lifted endpoint germs of a non-tree edge occupy opposite
incoming/outgoing sector blocks. -/
lemma first_second_germ_blocks
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset)) :
    (k.upper ≤ firstGermKey S F hsupport hsimple T e ∧
        secondGermKey S F hsupport hsimple T e ≤ k.lower) ∨
      (firstGermKey S F hsupport hsimple T e ≤ k.lower ∧
        k.upper ≤ secondGermKey S F hsupport hsimple T e) := by
  rcases
      Submission.SectorRotation.isLeft_xor_out
        S F hsupport hsimple
        (nonTreeEdge S F hsupport T e) with
    h | h
  · exact Or.inl
      ⟨Submission.SectorRotation.upper_le_edgeGermKey_of_left
          S F hsupport hsimple k hsector
          (nonTreeEdge S F hsupport T e) e.1.out.1 h.1,
        Submission.SectorRotation.edgeGermKey_le_lower_of_not_left
          S F hsupport hsimple k hsector
          (nonTreeEdge S F hsupport T e) e.1.out.2 h.2⟩
  · exact Or.inr
      ⟨Submission.SectorRotation.edgeGermKey_le_lower_of_not_left
          S F hsupport hsimple k hsector
          (nonTreeEdge S F hsupport T e) e.1.out.1 h.1,
        Submission.SectorRotation.upper_le_edgeGermKey_of_left
          S F hsupport hsimple k hsector
          (nonTreeEdge S F hsupport T e) e.1.out.2 h.2⟩

/-- The forest contour corner immediately following the first endpoint germ
in its local tangent order. -/
noncomputable def firstCorner
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset)) :
    T.graph.Dart :=
  nextDart S F hsupport hsimple k hsector T e.1.out.1
    (firstGermKey S F hsupport hsimple T e)
    (firstEndpointDart S F hsupport hsimple T e)
    (firstEndpointDart_fst S F hsupport hsimple T e)

/-- The forest contour corner immediately following the second endpoint germ
in its local tangent order. -/
noncomputable def secondCorner
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset)) :
    T.graph.Dart :=
  nextDart S F hsupport hsimple k hsector T e.1.out.2
    (secondGermKey S F hsupport hsimple T e)
    (secondEndpointDart S F hsupport hsimple T e)
    (secondEndpointDart_fst S F hsupport hsimple T e)

@[simp]
lemma firstCorner_fst
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset)) :
    (firstCorner S F hsupport hsimple k hsector T e).fst =
      e.1.out.1 :=
  rfl

@[simp]
lemma secondCorner_fst
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset)) :
    (secondCorner S F hsupport hsimple k hsector T e).fst =
      e.1.out.2 :=
  rfl

/-- At the first endpoint, the chosen contour corner is the immediate
forest successor of the represented non-tree germ. -/
lemma not_dartGermKey_mem_Ioo_firstCorner
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (d : T.graph.Dart) (hd : d.fst = e.1.out.1) :
    ¬(Submission.SectorRotation.dartGermKey
          S F hsupport hsimple T d ∈
        Set.Ioo
          (firstGermKey S F hsupport hsimple T e)
          (Submission.SectorRotation.dartGermKey
            S F hsupport hsimple T
            (firstCorner S F hsupport hsimple k hsector T e))) := by
  exact
    not_dartGermKey_mem_Ioo_nextDart
      S F hsupport hsimple k hsector T e.1.out.1
      (firstGermKey S F hsupport hsimple T e)
      (firstEndpointDart S F hsupport hsimple T e)
      d
      (firstEndpointDart_fst S F hsupport hsimple T e)
      hd

/-- At the second endpoint, the chosen contour corner is the immediate
forest successor of the represented non-tree germ. -/
lemma not_dartGermKey_mem_Ioo_secondCorner
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (d : T.graph.Dart) (hd : d.fst = e.1.out.2) :
    ¬(Submission.SectorRotation.dartGermKey
          S F hsupport hsimple T d ∈
        Set.Ioo
          (secondGermKey S F hsupport hsimple T e)
          (Submission.SectorRotation.dartGermKey
            S F hsupport hsimple T
            (secondCorner S F hsupport hsimple k hsector T e))) := by
  exact
    not_dartGermKey_mem_Ioo_nextDart
      S F hsupport hsimple k hsector T e.1.out.2
      (secondGermKey S F hsupport hsimple T e)
      (secondEndpointDart S F hsupport hsimple T e)
      d
      (secondEndpointDart_fst S F hsupport hsimple T e)
      hd

end Submission.SectorCorners
