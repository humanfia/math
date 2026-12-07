import Submission.ProductionMorseSaddleRebasedMarking

/-!
# The rebased after parametrization on the split side

On the merge side the upper (after) level carries both local branch segments on
one orbit component.  `saddleNegativeCommonOrbitCyclicMarking` marks the four
chart-boundary ends on the *intrinsic* once-around parametrization of that
component; but the intrinsic basepoint is a `Classical.choose` representative
and may sit anywhere on the circle, in particular on a chart-exterior arc.  In
that case the wrap cut is exterior and cannot be marked by an affine subarc of
the parametrization, which is what a saddle band asks for.

Here the same orbit is reparametrized by `TamedField.arcClosedOrbitParam`
starting at the *first local branch segment*.  The resulting parametrization

* traverses the local segment `saddleNegativeSpatialSegment .negative` on
  `[0, 1/2]`, so its basepoint is the mark
  `saddleNegativeBoundaryEnd .negative .negative`;
* has sorted marks `0 = m₀ < m₁ = 1/2 < m₂ < m₃ < 1`;
* has cyclic cut `0` equal to the first local segment and cyclic cut `2` equal
  to the second, so the two chart-*exterior* cuts are `1 = [m₁, m₂]` and
  `3 = [m₃, 1]` — both affine subarcs.

`saddleNegativeRebased_exteriorCuts` is the corresponding uniform exterior
cut theorem: no open chart point of the after level lies on cut `1` or cut `3`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

open Set Function
open scoped unitInterval

namespace Submission

namespace StandardMorseEventAt.EmbeddedShrink

variable {n : ℕ} {C : FramedLevelCobordism n}
variable {center : EuclideanSpace ℝ (Fin (n + 2))}
variable {M : StandardMorseEventAt (n := n) C center}

/-! ## The rebased parametrization -/

/-- Every point of a local branch segment lies on the orbit of its own initial
point. -/
theorem saddleNegativeSpatialSegment_mem_own_orbit (T : M.EmbeddedShrink)
    (hindex : M.index = .saddle) {ρ s : ℝ} (hρ : 0 < ρ) (hs : s ^ 2 < ρ ^ 2)
    (hρrad : ρ < T.radius)
    (hregneg : sliceRegular C.G (tcoord center - s ^ 2))
    (Vneg : TamedField (T.saddleNegativeSlice s hregneg))
    (heq : T.saddleNegativeBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
        hregneg Vneg =
      T.saddleNegativeBranchOrbitIndex hindex .positive ρ s hρ hs hρrad
        hregneg Vneg)
    (b b' : SaddleBranch) (u : I) :
    T.saddleNegativeSpatialSegment b' ρ s hρ hs hρrad u ∈
      Vneg.orbit (T.saddleNegativeSpatialSegment b ρ s hρ hs hρrad 0) := by
  have h := fun (c : SaddleBranch) (v : I) =>
    T.saddleNegativeSpatialSegment_mem_commonParamOrbit hindex ρ s hρ hs hρrad
      hregneg Vneg heq c v
  rw [Vneg.orbit_eq_of_mem (h b 0)]
  exact h b' u

theorem saddleNegativeSpatialSegment_zero_mem_fiber (T : M.EmbeddedShrink)
    (hindex : M.index = .saddle) {ρ s : ℝ} (hρ : 0 < ρ) (hs : s ^ 2 < ρ ^ 2)
    (hρrad : ρ < T.radius)
    (hregneg : sliceRegular C.G (tcoord center - s ^ 2))
    (Vneg : TamedField (T.saddleNegativeSlice s hregneg))
    (heq : T.saddleNegativeBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
        hregneg Vneg =
      T.saddleNegativeBranchOrbitIndex hindex .positive ρ s hρ hs hρrad
        hregneg Vneg)
    (b : SaddleBranch) :
    T.saddleNegativeSpatialSegment b ρ s hρ hs hρrad 0 ∈
      (T.saddleNegativeSlice s hregneg).fiber :=
  Vneg.orbit_subset_fiber
    (T.saddleNegativeBranchOrbitParam hindex .negative ρ s hρ hs hρrad
      hregneg Vneg).hp
    (T.saddleNegativeSpatialSegment_mem_commonParamOrbit hindex ρ s hρ hs
      hρrad hregneg Vneg heq b 0)

/-- **The rebased once-around parametrization of the common after orbit**,
traversing the first local branch segment on `[0, 1/2]`. -/
def saddleNegativeRebasedParam (T : M.EmbeddedShrink)
    (hindex : M.index = .saddle) {ρ s : ℝ} (hρ : 0 < ρ) (hs : s ^ 2 < ρ ^ 2)
    (hρrad : ρ < T.radius)
    (hregneg : sliceRegular C.G (tcoord center - s ^ 2))
    (Vneg : TamedField (T.saddleNegativeSlice s hregneg))
    (heq : T.saddleNegativeBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
        hregneg Vneg =
      T.saddleNegativeBranchOrbitIndex hindex .positive ρ s hρ hs hρrad
        hregneg Vneg) :
    SimpleClosedOrbitParam (T.saddleNegativeSlice s hregneg) Vneg :=
  Vneg.arcClosedOrbitParam
    (T.saddleNegativeSpatialSegment .negative ρ s hρ hs hρrad)
    (T.saddleNegativeSpatialSegment_zero_mem_fiber hindex hρ hs hρrad hregneg
      Vneg heq .negative)
    (T.saddleNegativeSpatialSegment_mem_own_orbit hindex hρ hs hρrad hregneg
      Vneg heq .negative .negative)
    (T.saddleNegativeSpatialSegment_injective hindex .negative ρ s hρ hs hρrad)

theorem saddleNegativeRebasedParam_p (T : M.EmbeddedShrink)
    (hindex : M.index = .saddle) {ρ s : ℝ} (hρ : 0 < ρ) (hs : s ^ 2 < ρ ^ 2)
    (hρrad : ρ < T.radius)
    (hregneg : sliceRegular C.G (tcoord center - s ^ 2))
    (Vneg : TamedField (T.saddleNegativeSlice s hregneg))
    (heq : T.saddleNegativeBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
        hregneg Vneg =
      T.saddleNegativeBranchOrbitIndex hindex .positive ρ s hρ hs hρrad
        hregneg Vneg) :
    (T.saddleNegativeRebasedParam hindex hρ hs hρrad hregneg Vneg heq).p =
      T.saddleNegativeSpatialSegment .negative ρ s hρ hs hρrad 0 := rfl

theorem saddleNegativeRebasedParam_curve_convexComb (T : M.EmbeddedShrink)
    (hindex : M.index = .saddle) {ρ s : ℝ} (hρ : 0 < ρ) (hs : s ^ 2 < ρ ^ 2)
    (hρrad : ρ < T.radius)
    (hregneg : sliceRegular C.G (tcoord center - s ^ 2))
    (Vneg : TamedField (T.saddleNegativeSlice s hregneg))
    (heq : T.saddleNegativeBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
        hregneg Vneg =
      T.saddleNegativeBranchOrbitIndex hindex .positive ρ s hρ hs hρrad
        hregneg Vneg) (q : I) :
    (T.saddleNegativeRebasedParam hindex hρ hs hρrad hregneg Vneg
        heq).curve (Set.Icc.convexComb (0 : I) halfI q) =
      T.saddleNegativeSpatialSegment .negative ρ s hρ hs hρrad q :=
  Vneg.arcClosedOrbitParam_curve_convexComb _ _ _ _ q

/-- The four chart-boundary ends, marked on the rebased parametrization. -/
def saddleNegativeRebasedMarking (T : M.EmbeddedShrink)
    (hindex : M.index = .saddle) {ρ s : ℝ} (hρ : 0 < ρ) (hs : s ^ 2 < ρ ^ 2)
    (hρrad : ρ < T.radius)
    (hregneg : sliceRegular C.G (tcoord center - s ^ 2))
    (Vneg : TamedField (T.saddleNegativeSlice s hregneg))
    (heq : T.saddleNegativeBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
        hregneg Vneg =
      T.saddleNegativeBranchOrbitIndex hindex .positive ρ s hρ hs hρrad
        hregneg Vneg) :
    (T.saddleNegativeRebasedParam hindex hρ hs hρrad hregneg Vneg
      heq).CyclicMarking 3 where
  point := (T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
    hregneg Vneg heq).point
  point_injective := (T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs
    hρrad hregneg Vneg heq).point_injective
  point_mem_orbit := by
    intro i
    show _ ∈ Vneg.orbit
      (T.saddleNegativeSpatialSegment .negative ρ s hρ hs hρrad 0)
    rw [Vneg.orbit_eq_of_mem
      (T.saddleNegativeSpatialSegment_mem_commonParamOrbit hindex ρ s hρ hs
        hρrad hregneg Vneg heq .negative 0)]
    exact (T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
      hregneg Vneg heq).point_mem_orbit i

@[simp] theorem saddleNegativeRebasedMarking_point (T : M.EmbeddedShrink)
    (hindex : M.index = .saddle) {ρ s : ℝ} (hρ : 0 < ρ) (hs : s ^ 2 < ρ ^ 2)
    (hρrad : ρ < T.radius)
    (hregneg : sliceRegular C.G (tcoord center - s ^ 2))
    (Vneg : TamedField (T.saddleNegativeSlice s hregneg))
    (heq : T.saddleNegativeBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
        hregneg Vneg =
      T.saddleNegativeBranchOrbitIndex hindex .positive ρ s hρ hs hρrad
        hregneg Vneg) (i : Fin 4) :
    (T.saddleNegativeRebasedMarking hindex hρ hs hρrad hregneg Vneg
        heq).point i =
      (T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
        hregneg Vneg heq).point i := rfl

/-! ## The cut structure of the rebased marking -/

section Structure

variable (T : M.EmbeddedShrink) (hindex : M.index = .saddle) {ρ s : ℝ}
variable (hρ : 0 < ρ) (hb : 0 < s) (hs : s ^ 2 < ρ ^ 2) (hρrad : ρ < T.radius)
variable (hregneg : sliceRegular C.G (tcoord center - s ^ 2))
variable (Vneg : TamedField (T.saddleNegativeSlice s hregneg))
variable (heq : T.saddleNegativeBranchOrbitIndex hindex .negative ρ s hρ hs
      hρrad hregneg Vneg =
    T.saddleNegativeBranchOrbitIndex hindex .positive ρ s hρ hs hρrad
      hregneg Vneg)

/-- The two smallest sorted marks of the rebased marking, and the first cyclic
cut. -/
theorem saddleNegativeRebased_structure :
    (T.saddleNegativeRebasedMarking hindex hρ hs hρrad hregneg Vneg
        heq).sortedMark 0 = 0 ∧
      (T.saddleNegativeRebasedMarking hindex hρ hs hρrad hregneg Vneg
        heq).sortedMark 1 = halfI ∧
      (T.saddleNegativeRebasedMarking hindex hρ hs hρrad hregneg Vneg
          heq).cyclicCutRange 0 =
        Set.range (T.saddleNegativeSpatialSegment .negative ρ s hρ hs hρrad) :=
  SimpleClosedOrbitParam.CyclicMarking.rebased_structure
    (T.saddleNegativeRebasedParam_curve_convexComb hindex hρ hs hρrad hregneg
      Vneg heq)
    (T.saddleNegativeSpatialSegment_injective hindex .negative ρ s hρ hs hρrad)
    (l₀ := finFourOfSaddleBranchPair (SaddleBranch.negative, .negative))
    (l₁ := finFourOfSaddleBranchPair (SaddleBranch.positive, .negative))
    (by
      show T.saddleNegativeSpatialSegment .negative ρ s hρ hs hρrad 0 = _
      simp [saddleNegativeRebasedMarking, saddleNegativeSpatialSegment,
        saddleNegativeCommonOrbitCyclicMarking])
    (by
      show T.saddleNegativeSpatialSegment .negative ρ s hρ hs hρrad 1 = _
      simp [saddleNegativeRebasedMarking, saddleNegativeSpatialSegment,
        saddleNegativeCommonOrbitCyclicMarking])
    (fun hu i => T.saddleNegativeSpatialSegment_ne_commonMark_of_mem_Ioo hindex
      ρ s hρ hs hρrad hregneg Vneg heq .negative hu i)

/-- The second local branch segment occupies a cyclic cut of the rebased
marking. -/
theorem saddleNegativeRebased_exists_cutRange_positive :
    ∃ j : Fin 4,
      Set.range (T.saddleNegativeSpatialSegment .positive ρ s hρ hs hρrad) =
        (T.saddleNegativeRebasedMarking hindex hρ hs hρrad hregneg Vneg
          heq).cyclicCutRange j := by
  refine (T.saddleNegativeRebasedMarking hindex hρ hs hρrad hregneg Vneg
    heq).exists_cyclicCutRange_eq_of_adjacent_or_wrap _ ?_
  refine (T.saddleNegativeRebasedMarking hindex hρ hs hρrad hregneg Vneg
      heq).range_eq_adjacentSubpath_or_wrap_of_embedded_arc_four _
    (T.saddleNegativeSpatialSegment_mem_own_orbit hindex hρ hs hρrad hregneg
      Vneg heq .negative .positive)
    (T.saddleNegativeSpatialSegment_injective hindex .positive ρ s hρ hs hρrad)
    (finFourOfSaddleBranchPair (SaddleBranch.negative, .positive))
    (finFourOfSaddleBranchPair (SaddleBranch.positive, .positive)) ?_ ?_ ?_
  · show T.saddleNegativeSpatialSegment .positive ρ s hρ hs hρrad 0 = _
    simp [saddleNegativeRebasedMarking, saddleNegativeSpatialSegment,
      saddleNegativeCommonOrbitCyclicMarking]
  · show T.saddleNegativeSpatialSegment .positive ρ s hρ hs hρrad 1 = _
    simp [saddleNegativeRebasedMarking, saddleNegativeSpatialSegment,
      saddleNegativeCommonOrbitCyclicMarking]
  · intro u hu l
    exact T.saddleNegativeSpatialSegment_ne_commonMark_of_mem_Ioo hindex ρ s hρ
      hs hρrad hregneg Vneg heq .positive hu l

include hb in
/-- **The rebased exterior cut classification.**  Cut `0` is the first local
branch segment, cut `2` is the second, and no open chart point of the after
level lies on cut `1` or cut `3`. -/
theorem saddleNegativeRebased_exteriorCuts :
    (T.saddleNegativeRebasedMarking hindex hρ hs hρrad hregneg Vneg
          heq).cyclicCutRange 0 =
        Set.range (T.saddleNegativeSpatialSegment .negative ρ s hρ hs hρrad) ∧
      (T.saddleNegativeRebasedMarking hindex hρ hs hρrad hregneg Vneg
          heq).cyclicCutRange 2 =
        Set.range (T.saddleNegativeSpatialSegment .positive ρ s hρ hs hρrad) ∧
      ∀ r : Fin 4, r ≠ 0 → r ≠ 2 → ∀ u : EuclideanSpace ℝ (Fin 2),
        morseQuadratic .saddle (u 0, u 1) = -(s ^ 2) → ‖u‖ < ρ →
        spacePart (M.param u) ∉
          (T.saddleNegativeRebasedMarking hindex hρ hs hρrad hregneg Vneg
            heq).cyclicCutRange r := by
  classical
  set A := T.saddleNegativeRebasedMarking hindex hρ hs hρrad hregneg Vneg heq
    with hA
  obtain ⟨-, -, hcut0⟩ :=
    T.saddleNegativeRebased_structure hindex hρ hs hρrad hregneg Vneg heq
  have hdisj : Disjoint
      (Set.range (T.saddleNegativeSpatialSegment .negative ρ s hρ hs hρrad))
      (Set.range (T.saddleNegativeSpatialSegment .positive ρ s hρ hs hρrad)) :=
    T.saddleNegativeSpatialSegments_disjoint hindex ρ s hρ hb hs hρrad
  obtain ⟨i', j', hij', hi', hj', hav⟩ :=
    A.exists_distinct_localCutRanges_and_otherCuts_avoid_unmarkedLocal
      (T.saddleNegativeSpatialSegment .negative ρ s hρ hs hρrad)
      (T.saddleNegativeSpatialSegment .positive ρ s hρ hs hρrad) hdisj
      ⟨0, hcut0.symm⟩
      (T.saddleNegativeRebased_exists_cutRange_positive hindex hρ hs hρrad
        hregneg Vneg heq)
  -- the first local segment occupies cut `0`
  have hhalfIoo : (halfI : I) ∈ Set.Ioo (0 : I) 1 := by
    constructor
    · show ((0 : I) : ℝ) < ((halfI : I) : ℝ)
      rw [halfI_coe]; norm_num
    · show ((halfI : I) : ℝ) < ((1 : I) : ℝ)
      rw [halfI_coe]; norm_num
  have hi'0 : i' = 0 := by
    by_contra hne
    have hmem0 :
        T.saddleNegativeSpatialSegment .negative ρ s hρ hs hρrad halfI ∈
          A.cyclicCutRange 0 := by
      rw [hcut0]; exact ⟨halfI, rfl⟩
    have hmemi :
        T.saddleNegativeSpatialSegment .negative ρ s hρ hs hρrad halfI ∈
          A.cyclicCutRange i' := by
      rw [← hi']; exact ⟨halfI, rfl⟩
    obtain ⟨l, hl⟩ := A.mem_inter_cyclicCutRange_is_mark (Ne.symm hne) hmem0
      hmemi
    exact T.saddleNegativeSpatialSegment_ne_commonMark_of_mem_Ioo hindex ρ s hρ
      hs hρrad hregneg Vneg heq .negative hhalfIoo l hl
  subst hi'0
  have hdisj' : Disjoint (A.cyclicCutRange 0) (A.cyclicCutRange j') := by
    rw [← hi', ← hj']; exact hdisj
  have hj'2 : j' = 2 := by
    rcases A.exterior_pair_of_disjoint_cyclicCutRange hdisj' with
      ⟨h0i, -, -, -⟩ | ⟨-, h1j, -, h3j⟩
    · exact absurd rfl h0i
    · have hj0 : j' ≠ 0 := Ne.symm hij'
      have e0 : ((0 : Fin 4) : ℕ) = 0 := rfl
      have e1 : ((1 : Fin 4) : ℕ) = 1 := rfl
      have e2 : ((2 : Fin 4) : ℕ) = 2 := rfl
      have e3 : ((3 : Fin 4) : ℕ) = 3 := rfl
      have n0 : (j' : ℕ) ≠ 0 := fun h => hj0 (Fin.ext (h.trans e0.symm))
      have n1 : (j' : ℕ) ≠ 1 := fun h => h1j (Fin.ext (e1.trans h.symm))
      have n3 : (j' : ℕ) ≠ 3 := fun h => h3j (Fin.ext (e3.trans h.symm))
      have hlt : (j' : ℕ) < 4 := j'.isLt
      refine Fin.ext ?_
      rw [e2]
      omega
  subst hj'2
  refine ⟨hcut0, hj'.symm, ?_⟩
  intro r hr0 hr2 u hquad hnorm
  refine hav ?_ ?_ r hr0 hr2
  · exact T.spacePart_param_mem_union_saddleNegativeSpatialSegments_of_norm_le
      ρ s hρ hb hs hρrad u hquad hnorm.le
  · intro l
    exact T.spacePart_param_ne_saddleNegativeBoundaryEnd_of_norm_lt hindex
      ((saddleBranchPairOfFinFour l).2, (saddleBranchPairOfFinFour l).1) ρ s hρ
      hs hρrad u hquad hnorm

end Structure

end StandardMorseEventAt.EmbeddedShrink

end Submission
