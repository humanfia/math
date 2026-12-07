import Submission.ProductionMorseSaddleRebasedMarking

/-!
# The rebased after parametrization of a common-orbit saddle level

On the merge side the upper (after) level carries both local branch segments on
one orbit component.  `saddlePositiveCommonOrbitCyclicMarking` marks the four
chart-boundary ends on the *intrinsic* once-around parametrization of that
component; but the intrinsic basepoint is a `Classical.choose` representative
and may sit anywhere on the circle, in particular on a chart-exterior arc.  In
that case the wrap cut is exterior and cannot be marked by an affine subarc of
the parametrization, which is what a saddle band asks for.

Here the same orbit is reparametrized by `TamedField.arcClosedOrbitParam`
starting at the *first local branch segment*.  The resulting parametrization

* traverses the local segment `saddlePositiveSpatialSegment .negative` on
  `[0, 1/2]`, so its basepoint is the mark
  `saddlePositiveBoundaryEnd .negative .negative`;
* has sorted marks `0 = m₀ < m₁ = 1/2 < m₂ < m₃ < 1`;
* has cyclic cut `0` equal to the first local segment and cyclic cut `2` equal
  to the second, so the two chart-*exterior* cuts are `1 = [m₁, m₂]` and
  `3 = [m₃, 1]` — both affine subarcs.

`saddlePositiveRebased_exterior_avoid` is the corresponding uniform exterior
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
theorem saddlePositiveSpatialSegment_mem_own_orbit (T : M.EmbeddedShrink)
    (hindex : M.index = .saddle) {ρ s : ℝ} (hρ : 0 < ρ) (hs : s ^ 2 < ρ ^ 2)
    (hρrad : ρ < T.radius)
    (hregpos : sliceRegular C.G (tcoord center + s ^ 2))
    (Vpos : TamedField (T.saddlePositiveSlice s hregpos))
    (heq : T.saddlePositiveBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
        hregpos Vpos =
      T.saddlePositiveBranchOrbitIndex hindex .positive ρ s hρ hs hρrad
        hregpos Vpos)
    (b b' : SaddleBranch) (u : I) :
    T.saddlePositiveSpatialSegment b' ρ s hρ hs hρrad u ∈
      Vpos.orbit (T.saddlePositiveSpatialSegment b ρ s hρ hs hρrad 0) := by
  have h := fun (c : SaddleBranch) (v : I) =>
    T.saddlePositiveSpatialSegment_mem_commonParamOrbit hindex ρ s hρ hs hρrad
      hregpos Vpos heq c v
  rw [Vpos.orbit_eq_of_mem (h b 0)]
  exact h b' u

theorem saddlePositiveSpatialSegment_zero_mem_fiber (T : M.EmbeddedShrink)
    (hindex : M.index = .saddle) {ρ s : ℝ} (hρ : 0 < ρ) (hs : s ^ 2 < ρ ^ 2)
    (hρrad : ρ < T.radius)
    (hregpos : sliceRegular C.G (tcoord center + s ^ 2))
    (Vpos : TamedField (T.saddlePositiveSlice s hregpos))
    (heq : T.saddlePositiveBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
        hregpos Vpos =
      T.saddlePositiveBranchOrbitIndex hindex .positive ρ s hρ hs hρrad
        hregpos Vpos)
    (b : SaddleBranch) :
    T.saddlePositiveSpatialSegment b ρ s hρ hs hρrad 0 ∈
      (T.saddlePositiveSlice s hregpos).fiber :=
  Vpos.orbit_subset_fiber
    (T.saddlePositiveBranchOrbitParam hindex .negative ρ s hρ hs hρrad
      hregpos Vpos).hp
    (T.saddlePositiveSpatialSegment_mem_commonParamOrbit hindex ρ s hρ hs
      hρrad hregpos Vpos heq b 0)

/-- **The rebased once-around parametrization of the common after orbit**,
traversing the first local branch segment on `[0, 1/2]`. -/
def saddlePositiveRebasedParam (T : M.EmbeddedShrink)
    (hindex : M.index = .saddle) {ρ s : ℝ} (hρ : 0 < ρ) (hs : s ^ 2 < ρ ^ 2)
    (hρrad : ρ < T.radius)
    (hregpos : sliceRegular C.G (tcoord center + s ^ 2))
    (Vpos : TamedField (T.saddlePositiveSlice s hregpos))
    (heq : T.saddlePositiveBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
        hregpos Vpos =
      T.saddlePositiveBranchOrbitIndex hindex .positive ρ s hρ hs hρrad
        hregpos Vpos) :
    SimpleClosedOrbitParam (T.saddlePositiveSlice s hregpos) Vpos :=
  Vpos.arcClosedOrbitParam
    (T.saddlePositiveSpatialSegment .negative ρ s hρ hs hρrad)
    (T.saddlePositiveSpatialSegment_zero_mem_fiber hindex hρ hs hρrad hregpos
      Vpos heq .negative)
    (T.saddlePositiveSpatialSegment_mem_own_orbit hindex hρ hs hρrad hregpos
      Vpos heq .negative .negative)
    (T.saddlePositiveSpatialSegment_injective hindex .negative ρ s hρ hs hρrad)

theorem saddlePositiveRebasedParam_p (T : M.EmbeddedShrink)
    (hindex : M.index = .saddle) {ρ s : ℝ} (hρ : 0 < ρ) (hs : s ^ 2 < ρ ^ 2)
    (hρrad : ρ < T.radius)
    (hregpos : sliceRegular C.G (tcoord center + s ^ 2))
    (Vpos : TamedField (T.saddlePositiveSlice s hregpos))
    (heq : T.saddlePositiveBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
        hregpos Vpos =
      T.saddlePositiveBranchOrbitIndex hindex .positive ρ s hρ hs hρrad
        hregpos Vpos) :
    (T.saddlePositiveRebasedParam hindex hρ hs hρrad hregpos Vpos heq).p =
      T.saddlePositiveSpatialSegment .negative ρ s hρ hs hρrad 0 := rfl

theorem saddlePositiveRebasedParam_curve_convexComb (T : M.EmbeddedShrink)
    (hindex : M.index = .saddle) {ρ s : ℝ} (hρ : 0 < ρ) (hs : s ^ 2 < ρ ^ 2)
    (hρrad : ρ < T.radius)
    (hregpos : sliceRegular C.G (tcoord center + s ^ 2))
    (Vpos : TamedField (T.saddlePositiveSlice s hregpos))
    (heq : T.saddlePositiveBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
        hregpos Vpos =
      T.saddlePositiveBranchOrbitIndex hindex .positive ρ s hρ hs hρrad
        hregpos Vpos) (q : I) :
    (T.saddlePositiveRebasedParam hindex hρ hs hρrad hregpos Vpos
        heq).curve (Set.Icc.convexComb (0 : I) halfI q) =
      T.saddlePositiveSpatialSegment .negative ρ s hρ hs hρrad q :=
  Vpos.arcClosedOrbitParam_curve_convexComb _ _ _ _ q

/-- The four chart-boundary ends, marked on the rebased parametrization. -/
def saddlePositiveRebasedMarking (T : M.EmbeddedShrink)
    (hindex : M.index = .saddle) {ρ s : ℝ} (hρ : 0 < ρ) (hs : s ^ 2 < ρ ^ 2)
    (hρrad : ρ < T.radius)
    (hregpos : sliceRegular C.G (tcoord center + s ^ 2))
    (Vpos : TamedField (T.saddlePositiveSlice s hregpos))
    (heq : T.saddlePositiveBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
        hregpos Vpos =
      T.saddlePositiveBranchOrbitIndex hindex .positive ρ s hρ hs hρrad
        hregpos Vpos) :
    (T.saddlePositiveRebasedParam hindex hρ hs hρrad hregpos Vpos
      heq).CyclicMarking 3 where
  point := (T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
    hregpos Vpos heq).point
  point_injective := (T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs
    hρrad hregpos Vpos heq).point_injective
  point_mem_orbit := by
    intro i
    show _ ∈ Vpos.orbit
      (T.saddlePositiveSpatialSegment .negative ρ s hρ hs hρrad 0)
    rw [Vpos.orbit_eq_of_mem
      (T.saddlePositiveSpatialSegment_mem_commonParamOrbit hindex ρ s hρ hs
        hρrad hregpos Vpos heq .negative 0)]
    exact (T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
      hregpos Vpos heq).point_mem_orbit i

@[simp] theorem saddlePositiveRebasedMarking_point (T : M.EmbeddedShrink)
    (hindex : M.index = .saddle) {ρ s : ℝ} (hρ : 0 < ρ) (hs : s ^ 2 < ρ ^ 2)
    (hρrad : ρ < T.radius)
    (hregpos : sliceRegular C.G (tcoord center + s ^ 2))
    (Vpos : TamedField (T.saddlePositiveSlice s hregpos))
    (heq : T.saddlePositiveBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
        hregpos Vpos =
      T.saddlePositiveBranchOrbitIndex hindex .positive ρ s hρ hs hρrad
        hregpos Vpos) (i : Fin 4) :
    (T.saddlePositiveRebasedMarking hindex hρ hs hρrad hregpos Vpos
        heq).point i =
      (T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
        hregpos Vpos heq).point i := rfl

/-! ## The cut structure of the rebased marking -/

section Structure

variable (T : M.EmbeddedShrink) (hindex : M.index = .saddle) {ρ s : ℝ}
variable (hρ : 0 < ρ) (hb : 0 < s) (hs : s ^ 2 < ρ ^ 2) (hρrad : ρ < T.radius)
variable (hregpos : sliceRegular C.G (tcoord center + s ^ 2))
variable (Vpos : TamedField (T.saddlePositiveSlice s hregpos))
variable (heq : T.saddlePositiveBranchOrbitIndex hindex .negative ρ s hρ hs
      hρrad hregpos Vpos =
    T.saddlePositiveBranchOrbitIndex hindex .positive ρ s hρ hs hρrad
      hregpos Vpos)

/-- The two smallest sorted marks of the rebased marking, and the first cyclic
cut. -/
theorem saddlePositiveRebased_structure :
    (T.saddlePositiveRebasedMarking hindex hρ hs hρrad hregpos Vpos
        heq).sortedMark 0 = 0 ∧
      (T.saddlePositiveRebasedMarking hindex hρ hs hρrad hregpos Vpos
        heq).sortedMark 1 = halfI ∧
      (T.saddlePositiveRebasedMarking hindex hρ hs hρrad hregpos Vpos
          heq).cyclicCutRange 0 =
        Set.range (T.saddlePositiveSpatialSegment .negative ρ s hρ hs hρrad) :=
  SimpleClosedOrbitParam.CyclicMarking.rebased_structure
    (T.saddlePositiveRebasedParam_curve_convexComb hindex hρ hs hρrad hregpos
      Vpos heq)
    (T.saddlePositiveSpatialSegment_injective hindex .negative ρ s hρ hs hρrad)
    (l₀ := finFourOfSaddleBranchPair (SaddleBranch.negative, .negative))
    (l₁ := finFourOfSaddleBranchPair (SaddleBranch.negative, .positive))
    (by
      show T.saddlePositiveSpatialSegment .negative ρ s hρ hs hρrad 0 = _
      simp [saddlePositiveRebasedMarking, saddlePositiveSpatialSegment,
        saddlePositiveCommonOrbitCyclicMarking])
    (by
      show T.saddlePositiveSpatialSegment .negative ρ s hρ hs hρrad 1 = _
      simp [saddlePositiveRebasedMarking, saddlePositiveSpatialSegment,
        saddlePositiveCommonOrbitCyclicMarking])
    (fun hu i => T.saddlePositiveSpatialSegment_ne_commonMark_of_mem_Ioo hindex
      ρ s hρ hs hρrad hregpos Vpos heq .negative hu i)

/-- The second local branch segment occupies a cyclic cut of the rebased
marking. -/
theorem saddlePositiveRebased_exists_cutRange_positive :
    ∃ j : Fin 4,
      Set.range (T.saddlePositiveSpatialSegment .positive ρ s hρ hs hρrad) =
        (T.saddlePositiveRebasedMarking hindex hρ hs hρrad hregpos Vpos
          heq).cyclicCutRange j := by
  refine (T.saddlePositiveRebasedMarking hindex hρ hs hρrad hregpos Vpos
    heq).exists_cyclicCutRange_eq_of_adjacent_or_wrap _ ?_
  refine (T.saddlePositiveRebasedMarking hindex hρ hs hρrad hregpos Vpos
      heq).range_eq_adjacentSubpath_or_wrap_of_embedded_arc_four _
    (T.saddlePositiveSpatialSegment_mem_own_orbit hindex hρ hs hρrad hregpos
      Vpos heq .negative .positive)
    (T.saddlePositiveSpatialSegment_injective hindex .positive ρ s hρ hs hρrad)
    (finFourOfSaddleBranchPair (SaddleBranch.positive, .negative))
    (finFourOfSaddleBranchPair (SaddleBranch.positive, .positive)) ?_ ?_ ?_
  · show T.saddlePositiveSpatialSegment .positive ρ s hρ hs hρrad 0 = _
    simp [saddlePositiveRebasedMarking, saddlePositiveSpatialSegment,
      saddlePositiveCommonOrbitCyclicMarking]
  · show T.saddlePositiveSpatialSegment .positive ρ s hρ hs hρrad 1 = _
    simp [saddlePositiveRebasedMarking, saddlePositiveSpatialSegment,
      saddlePositiveCommonOrbitCyclicMarking]
  · intro u hu l
    exact T.saddlePositiveSpatialSegment_ne_commonMark_of_mem_Ioo hindex ρ s hρ
      hs hρrad hregpos Vpos heq .positive hu l

include hb in
/-- **The rebased exterior cut classification.**  Cut `0` is the first local
branch segment, cut `2` is the second, and no open chart point of the after
level lies on cut `1` or cut `3`. -/
theorem saddlePositiveRebased_exteriorCuts :
    (T.saddlePositiveRebasedMarking hindex hρ hs hρrad hregpos Vpos
          heq).cyclicCutRange 0 =
        Set.range (T.saddlePositiveSpatialSegment .negative ρ s hρ hs hρrad) ∧
      (T.saddlePositiveRebasedMarking hindex hρ hs hρrad hregpos Vpos
          heq).cyclicCutRange 2 =
        Set.range (T.saddlePositiveSpatialSegment .positive ρ s hρ hs hρrad) ∧
      ∀ r : Fin 4, r ≠ 0 → r ≠ 2 → ∀ u : EuclideanSpace ℝ (Fin 2),
        morseQuadratic .saddle (u 0, u 1) = s ^ 2 → ‖u‖ < ρ →
        spacePart (M.param u) ∉
          (T.saddlePositiveRebasedMarking hindex hρ hs hρrad hregpos Vpos
            heq).cyclicCutRange r := by
  classical
  set A := T.saddlePositiveRebasedMarking hindex hρ hs hρrad hregpos Vpos heq
    with hA
  obtain ⟨-, -, hcut0⟩ :=
    T.saddlePositiveRebased_structure hindex hρ hs hρrad hregpos Vpos heq
  have hdisj : Disjoint
      (Set.range (T.saddlePositiveSpatialSegment .negative ρ s hρ hs hρrad))
      (Set.range (T.saddlePositiveSpatialSegment .positive ρ s hρ hs hρrad)) :=
    T.saddlePositiveSpatialSegments_disjoint hindex ρ s hρ hb hs hρrad
  obtain ⟨i', j', hij', hi', hj', hav⟩ :=
    A.exists_distinct_localCutRanges_and_otherCuts_avoid_unmarkedLocal
      (T.saddlePositiveSpatialSegment .negative ρ s hρ hs hρrad)
      (T.saddlePositiveSpatialSegment .positive ρ s hρ hs hρrad) hdisj
      ⟨0, hcut0.symm⟩
      (T.saddlePositiveRebased_exists_cutRange_positive hindex hρ hs hρrad
        hregpos Vpos heq)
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
        T.saddlePositiveSpatialSegment .negative ρ s hρ hs hρrad halfI ∈
          A.cyclicCutRange 0 := by
      rw [hcut0]; exact ⟨halfI, rfl⟩
    have hmemi :
        T.saddlePositiveSpatialSegment .negative ρ s hρ hs hρrad halfI ∈
          A.cyclicCutRange i' := by
      rw [← hi']; exact ⟨halfI, rfl⟩
    obtain ⟨l, hl⟩ := A.mem_inter_cyclicCutRange_is_mark (Ne.symm hne) hmem0
      hmemi
    exact T.saddlePositiveSpatialSegment_ne_commonMark_of_mem_Ioo hindex ρ s hρ
      hs hρrad hregpos Vpos heq .negative hhalfIoo l hl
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
  · exact T.spacePart_param_mem_union_saddlePositiveSpatialSegments_of_norm_le
      ρ s hρ hb hs hρrad u hquad hnorm.le
  · intro l
    exact T.spacePart_param_ne_saddlePositiveBoundaryEnd_of_norm_lt hindex
      (saddleBranchPairOfFinFour l) ρ s hρ hs hρrad u hquad hnorm

end Structure

end StandardMorseEventAt.EmbeddedShrink

end Submission
