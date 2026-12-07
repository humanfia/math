import Submission.SurfaceLocalModel
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

noncomputable section


open scoped Topology ContDiff

namespace Submission

open Set Polynomial
open ComplexCoordinateDisk

/-- A smooth signed defining function for a rounded version of `coordinateWedge`.

The function `expNegInvGlue` is zero on the nonpositive half-line and strictly positive on the
positive half-line. Consequently the zero level below joins the two positive coordinate rays
smoothly, while the nonnegative side still contains both nonpositive coordinate half-planes. -/
noncomputable def roundedWedgeDefining (δ : ℝ) (q : ℝ × ℝ) : ℝ :=
  expNegInvGlue (δ - q.1) + expNegInvGlue (δ - q.2) - expNegInvGlue δ

/-- The closed rounded wedge. For positive `δ`, this is obtained from `coordinateWedge` by adding
one compact bulge in the positive coordinate square. -/
def coordinateRoundedWedge (δ : ℝ) : Set (ℝ × ℝ) :=
  {q | 0 ≤ roundedWedgeDefining δ q}

/-- The compact positive-square bulge used to pass from the sharp wedge to the rounded wedge. -/
def coordinateRoundingBulge (δ : ℝ) : Set (ℝ × ℝ) :=
  (Icc (0 : ℝ) δ ×ˢ Icc (0 : ℝ) δ) ∩ coordinateRoundedWedge δ

theorem contDiff_roundedWedgeDefining (δ : ℝ) :
    ContDiff ℝ ∞ (roundedWedgeDefining δ) := by
  unfold roundedWedgeDefining
  exact
    ((expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_fst)).add
      (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_snd))).sub contDiff_const

theorem continuous_roundedWedgeDefining (δ : ℝ) :
    Continuous (roundedWedgeDefining δ) :=
  (contDiff_roundedWedgeDefining δ).continuous

theorem isClosed_coordinateRoundedWedge (δ : ℝ) :
    IsClosed (coordinateRoundedWedge δ) := by
  exact isClosed_le continuous_const (continuous_roundedWedgeDefining δ)

theorem roundedWedgeDefining_eq_zero_of_mem_frontier
    {δ : ℝ} {q : ℝ × ℝ} (hq : q ∈ frontier (coordinateRoundedWedge δ)) :
    roundedWedgeDefining δ q = 0 := by
  have hqmem : q ∈ coordinateRoundedWedge δ :=
    (isClosed_coordinateRoundedWedge δ).frontier_subset hq
  have hnonneg : 0 ≤ roundedWedgeDefining δ q := hqmem
  apply le_antisymm
  · apply le_of_not_gt
    intro hpos
    have hopen : IsOpen {z : ℝ × ℝ | 0 < roundedWedgeDefining δ z} :=
      isOpen_lt continuous_const (continuous_roundedWedgeDefining δ)
    have hsubset : {z : ℝ × ℝ | 0 < roundedWedgeDefining δ z} ⊆
        coordinateRoundedWedge δ := by
      intro z hz
      change 0 ≤ roundedWedgeDefining δ z
      exact hz.le
    have hqInterior : q ∈ interior (coordinateRoundedWedge δ) :=
      interior_maximal hsubset hopen hpos
    exact ((mem_frontier_iff_notMem_interior hqmem).mp hq) hqInterior
  · exact hnonneg

theorem isCompact_coordinateRoundingBulge (δ : ℝ) :
    IsCompact (coordinateRoundingBulge δ) := by
  exact (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_coordinateRoundedWedge δ)

/-- `expNegInvGlue` is strictly increasing on the positive half-line. -/
theorem strictMonoOn_expNegInvGlue :
    StrictMonoOn expNegInvGlue (Ioi (0 : ℝ)) := by
  intro x hx y hy hxy
  have hx' : 0 < x := hx
  have hy' : 0 < y := hy
  change (if x ≤ 0 then 0 else Real.exp (-x⁻¹)) <
    (if y ≤ 0 then 0 else Real.exp (-y⁻¹))
  simp only [if_neg (not_le.mpr hx'), if_neg (not_le.mpr hy')]
  rw [Real.exp_lt_exp]
  exact neg_lt_neg ((inv_lt_inv₀ hy' hx').2 hxy)

theorem expNegInvGlue_sub_lt_self {δ t : ℝ} (hδ : 0 < δ) (ht : 0 < t) :
    expNegInvGlue (δ - t) < expNegInvGlue δ := by
  by_cases hsub : δ - t ≤ 0
  · rw [expNegInvGlue.zero_of_nonpos hsub]
    exact expNegInvGlue.pos_of_pos hδ
  · exact strictMonoOn_expNegInvGlue (not_le.mp hsub) hδ (sub_lt_self δ ht)

theorem coordinateWedge_subset_coordinateRoundedWedge (δ : ℝ) :
    coordinateWedge ⊆ coordinateRoundedWedge δ := by
  intro q hq
  change 0 ≤ roundedWedgeDefining δ q
  change q.1 ≤ 0 ∨ q.2 ≤ 0 at hq
  rcases hq with hq | hq
  · have hmono : expNegInvGlue δ ≤ expNegInvGlue (δ - q.1) :=
      expNegInvGlue.monotone (by linarith)
    exact sub_nonneg.mpr (hmono.trans (le_add_of_nonneg_right (expNegInvGlue.nonneg _)))
  · have hmono : expNegInvGlue δ ≤ expNegInvGlue (δ - q.2) :=
      expNegInvGlue.monotone (by linarith)
    exact sub_nonneg.mpr (hmono.trans (le_add_of_nonneg_left (expNegInvGlue.nonneg _)))

theorem fst_le_of_mem_coordinateRoundedWedge_of_not_mem_coordinateWedge
    {δ : ℝ} (hδ : 0 < δ) {q : ℝ × ℝ}
    (hq : q ∈ coordinateRoundedWedge δ) (hqw : q ∉ coordinateWedge) :
    q.1 ≤ δ := by
  simp only [coordinateWedge, Set.mem_ofPred_eq, not_or, not_le] at hqw
  apply le_of_not_gt
  intro hδq
  have hz : expNegInvGlue (δ - q.1) = 0 :=
    expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hδq.le)
  have hlt := expNegInvGlue_sub_lt_self hδ hqw.2
  change 0 ≤ roundedWedgeDefining δ q at hq
  unfold roundedWedgeDefining at hq
  rw [hz, zero_add] at hq
  linarith

theorem snd_le_of_mem_coordinateRoundedWedge_of_not_mem_coordinateWedge
    {δ : ℝ} (hδ : 0 < δ) {q : ℝ × ℝ}
    (hq : q ∈ coordinateRoundedWedge δ) (hqw : q ∉ coordinateWedge) :
    q.2 ≤ δ := by
  simp only [coordinateWedge, Set.mem_ofPred_eq, not_or, not_le] at hqw
  apply le_of_not_gt
  intro hδq
  have hz : expNegInvGlue (δ - q.2) = 0 :=
    expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hδq.le)
  have hlt := expNegInvGlue_sub_lt_self hδ hqw.1
  change 0 ≤ roundedWedgeDefining δ q at hq
  unfold roundedWedgeDefining at hq
  rw [hz, add_zero] at hq
  linarith

/-- The rounded set is exactly the old wedge together with one compact positive-square bulge. -/
theorem coordinateWedge_union_coordinateRoundingBulge {δ : ℝ} (hδ : 0 < δ) :
    coordinateWedge ∪ coordinateRoundingBulge δ = coordinateRoundedWedge δ := by
  apply Subset.antisymm
  · intro q hq
    rcases hq with hq | hq
    · exact coordinateWedge_subset_coordinateRoundedWedge δ hq
    · exact hq.2
  · intro q hq
    by_cases hqw : q ∈ coordinateWedge
    · exact Or.inl hqw
    · right
      refine ⟨?_, hq⟩
      have hxle := fst_le_of_mem_coordinateRoundedWedge_of_not_mem_coordinateWedge
        hδ hq hqw
      have hyle := snd_le_of_mem_coordinateRoundedWedge_of_not_mem_coordinateWedge
        hδ hq hqw
      simp only [Set.mem_prod, Set.mem_Icc]
      simp only [coordinateWedge, Set.mem_ofPred_eq, not_or, not_le] at hqw
      exact ⟨⟨hqw.1.le, hxle⟩, ⟨hqw.2.le, hyle⟩⟩

theorem starConvex_coordinateRoundingBulge (δ : ℝ) :
    StarConvex ℝ (0, 0) (coordinateRoundingBulge δ) := by
  intro y hy a b ha hb hab
  have hbOne : b ≤ 1 := by linarith
  have hyx0 : 0 ≤ y.1 := hy.1.1.1
  have hyxδ : y.1 ≤ δ := hy.1.1.2
  have hyy0 : 0 ≤ y.2 := hy.1.2.1
  have hyyδ : y.2 ≤ δ := hy.1.2.2
  have hbx : 0 ≤ b * y.1 := mul_nonneg hb hyx0
  have hbxδ : b * y.1 ≤ δ := by
    calc
      b * y.1 ≤ 1 * y.1 := mul_le_mul_of_nonneg_right hbOne hyx0
      _ ≤ δ := by simpa using hyxδ
  have hby : 0 ≤ b * y.2 := mul_nonneg hb hyy0
  have hbyδ : b * y.2 ≤ δ := by
    calc
      b * y.2 ≤ 1 * y.2 := mul_le_mul_of_nonneg_right hbOne hyy0
      _ ≤ δ := by simpa using hyyδ
  have hxmono : expNegInvGlue (δ - y.1) ≤
      expNegInvGlue (δ - b * y.1) :=
    expNegInvGlue.monotone (by nlinarith)
  have hymono : expNegInvGlue (δ - y.2) ≤
      expNegInvGlue (δ - b * y.2) :=
    expNegInvGlue.monotone (by nlinarith)
  have hrounded : (b • y) ∈ coordinateRoundedWedge δ := by
    change 0 ≤ roundedWedgeDefining δ (b • y)
    change 0 ≤ expNegInvGlue (δ - b * y.1) +
      expNegInvGlue (δ - b * y.2) - expNegInvGlue δ
    have hyrounded := hy.2
    change 0 ≤ roundedWedgeDefining δ y at hyrounded
    unfold roundedWedgeDefining at hyrounded
    linarith
  have hmem : (b • y) ∈ coordinateRoundingBulge δ := by
    refine ⟨?_, hrounded⟩
    simp only [Set.mem_prod, Set.mem_Icc]
    exact ⟨⟨hbx, hbxδ⟩, ⟨hby, hbyδ⟩⟩
  have hsmul : b • y = (b * y.1, b * y.2) := by
    apply Prod.ext <;> simp [smul_eq_mul]
  rw [hsmul] at hmem
  change (a * 0 + b * y.1, a * 0 + b * y.2) ∈
    coordinateRoundingBulge δ
  simpa using hmem

theorem isConnected_coordinateRoundingBulge {δ : ℝ} (hδ : 0 < δ) :
    IsConnected (coordinateRoundingBulge δ) := by
  exact ((starConvex_coordinateRoundingBulge δ).isPathConnected (by
    refine ⟨?_, coordinateWedge_subset_coordinateRoundedWedge δ ?_⟩
    · simp only [Set.mem_prod, Set.mem_Icc]
      exact ⟨⟨le_rfl, hδ.le⟩, ⟨le_rfl, hδ.le⟩⟩
    · exact Or.inl le_rfl)).isConnected

/-- The derivative of `expNegInvGlue`, written in a form that is valid also at the flat
junction. -/
noncomputable def expNegInvGlueSlope (t : ℝ) : ℝ :=
  t⁻¹ ^ 2 * expNegInvGlue t

theorem hasDerivAt_expNegInvGlue (t : ℝ) :
    HasDerivAt expNegInvGlue (expNegInvGlueSlope t) t := by
  simpa [expNegInvGlueSlope] using
    expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (1 : ℝ[X]) t

theorem expNegInvGlueSlope_nonneg (t : ℝ) : 0 ≤ expNegInvGlueSlope t := by
  exact mul_nonneg (sq_nonneg _) (expNegInvGlue.nonneg t)

theorem expNegInvGlueSlope_pos_of_pos {t : ℝ} (ht : 0 < t) :
    0 < expNegInvGlueSlope t := by
  exact mul_pos (sq_pos_of_ne_zero (inv_ne_zero ht.ne'))
    (expNegInvGlue.pos_of_pos ht)

/-- The normal defining function together with the tangential difference coordinate. -/
noncomputable def roundedWedgeChartMap (δ : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (roundedWedgeDefining δ q, q.1 - q.2)

/-- The differential of `roundedWedgeChartMap`. -/
noncomputable def roundedWedgeDifferential (δ : ℝ) (q : ℝ × ℝ) :
    (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  ((-(expNegInvGlueSlope (δ - q.1) • ContinuousLinearMap.fst ℝ ℝ ℝ)) +
      (-(expNegInvGlueSlope (δ - q.2) • ContinuousLinearMap.snd ℝ ℝ ℝ))).prod
    (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem hasFDerivAt_roundedWedgeChartMap (δ : ℝ) (q : ℝ × ℝ) :
    HasFDerivAt (roundedWedgeChartMap δ) (roundedWedgeDifferential δ q) q := by
  have hx : HasFDerivAt (fun z : ℝ × ℝ => expNegInvGlue (δ - z.1))
      (-(expNegInvGlueSlope (δ - q.1) • ContinuousLinearMap.fst ℝ ℝ ℝ)) q := by
    simpa [Function.comp_def] using
      (hasDerivAt_expNegInvGlue (δ - q.1)).comp_hasFDerivAt q
      ((hasFDerivAt_const δ q).sub
        (hasFDerivAt_fst (𝕜 := ℝ) (p := q)))
  have hy : HasFDerivAt (fun z : ℝ × ℝ => expNegInvGlue (δ - z.2))
      (-(expNegInvGlueSlope (δ - q.2) • ContinuousLinearMap.snd ℝ ℝ ℝ)) q := by
    simpa [Function.comp_def] using
      (hasDerivAt_expNegInvGlue (δ - q.2)).comp_hasFDerivAt q
      ((hasFDerivAt_const δ q).sub
        (hasFDerivAt_snd (𝕜 := ℝ) (p := q)))
  exact ((hx.add hy).sub_const (expNegInvGlue δ)).prodMk
    (hasFDerivAt_fst.sub hasFDerivAt_snd)

theorem contDiff_roundedWedgeChartMap (δ : ℝ) :
    ContDiff ℝ ∞ (roundedWedgeChartMap δ) := by
  unfold roundedWedgeChartMap
  exact (contDiff_roundedWedgeDefining δ).prodMk (contDiff_fst.sub contDiff_snd)

theorem positive_coordinate_gap_of_roundedWedgeDefining_eq_zero
    {δ : ℝ} (hδ : 0 < δ) {q : ℝ × ℝ}
    (hq : roundedWedgeDefining δ q = 0) :
    0 < δ - q.1 ∨ 0 < δ - q.2 := by
  by_contra h
  push Not at h
  have hx : expNegInvGlue (δ - q.1) = 0 :=
    expNegInvGlue.zero_of_nonpos h.1
  have hy : expNegInvGlue (δ - q.2) = 0 :=
    expNegInvGlue.zero_of_nonpos h.2
  unfold roundedWedgeDefining at hq
  rw [hx, hy, zero_add, zero_sub] at hq
  have hpos := expNegInvGlue.pos_of_pos hδ
  linarith

theorem roundedWedgeDifferential_injective_of_zero
    {δ : ℝ} (hδ : 0 < δ) {q : ℝ × ℝ}
    (hq : roundedWedgeDefining δ q = 0) :
    Function.Injective (roundedWedgeDifferential δ q) := by
  let a := expNegInvGlueSlope (δ - q.1)
  let b := expNegInvGlueSlope (δ - q.2)
  have ha : 0 ≤ a := expNegInvGlueSlope_nonneg _
  have hb : 0 ≤ b := expNegInvGlueSlope_nonneg _
  have hab : 0 < a + b := by
    rcases positive_coordinate_gap_of_roundedWedgeDefining_eq_zero hδ hq with hx | hy
    · exact add_pos_of_pos_of_nonneg (expNegInvGlueSlope_pos_of_pos hx) hb
    · exact add_pos_of_nonneg_of_pos ha (expNegInvGlueSlope_pos_of_pos hy)
  intro u v huv
  have hz : roundedWedgeDifferential δ q (u - v) = 0 := by
    rw [map_sub, huv, sub_self]
  have hnormal : -a * (u - v).1 + -b * (u - v).2 = 0 := by
    simpa [roundedWedgeDifferential, a, b] using congrArg Prod.fst hz
  have htangent : (u - v).1 - (u - v).2 = 0 := by
    simpa [roundedWedgeDifferential] using congrArg Prod.snd hz
  have heq : (u - v).1 = (u - v).2 := sub_eq_zero.mp htangent
  have hsecond : (u - v).2 = 0 := by
    rw [heq] at hnormal
    have : -(a + b) * (u - v).2 = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left (neg_ne_zero.mpr hab.ne')
  have hfirst : (u - v).1 = 0 := heq.trans hsecond
  exact sub_eq_zero.mp (Prod.ext hfirst hsecond)

/-- The finite-dimensional differential, packaged as a continuous linear equivalence. -/
noncomputable def roundedWedgeDifferentialEquiv
    {δ : ℝ} (hδ : 0 < δ) {q : ℝ × ℝ}
    (hq : roundedWedgeDefining δ q = 0) :
    (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  ((roundedWedgeDifferential δ q).toLinearMap.linearEquivOfInjective
      (roundedWedgeDifferential_injective_of_zero hδ hq) (by simp)).toContinuousLinearEquiv

@[simp]
theorem roundedWedgeDifferentialEquiv_apply
    {δ : ℝ} (hδ : 0 < δ) {q : ℝ × ℝ}
    (hq : roundedWedgeDefining δ q = 0) (v : ℝ × ℝ) :
    roundedWedgeDifferentialEquiv hδ hq v = roundedWedgeDifferential δ q v :=
  rfl

/-- An inverse-function chart at every point of the rounded zero level. Its first coordinate is
the smooth defining function itself, hence it identifies the rounded carrier locally with the
standard closed half-plane. -/
noncomputable def localRoundedWedgeChart
    {δ : ℝ} (hδ : 0 < δ) {q : ℝ × ℝ}
    (hq : roundedWedgeDefining δ q = 0) :
    OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ) := by
  have hcont : ContDiffAt ℝ 1 (roundedWedgeChartMap δ) q :=
    (contDiff_roundedWedgeChartMap δ).of_le (by norm_num) |>.contDiffAt
  have hderiv : HasFDerivAt (roundedWedgeChartMap δ)
      (roundedWedgeDifferentialEquiv hδ hq :
        (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) q := by
    change HasFDerivAt (roundedWedgeChartMap δ) (roundedWedgeDifferential δ q) q
    exact hasFDerivAt_roundedWedgeChartMap δ q
  exact hcont.toOpenPartialHomeomorph (roundedWedgeChartMap δ) hderiv one_ne_zero

theorem mem_localRoundedWedgeChart_source
    {δ : ℝ} (hδ : 0 < δ) {q : ℝ × ℝ}
    (hq : roundedWedgeDefining δ q = 0) :
    q ∈ (localRoundedWedgeChart hδ hq).source := by
  unfold localRoundedWedgeChart
  exact ContDiffAt.mem_toOpenPartialHomeomorph_source _ _ _

@[simp]
theorem localRoundedWedgeChart_apply
    {δ : ℝ} (hδ : 0 < δ) {q z : ℝ × ℝ}
    (hq : roundedWedgeDefining δ q = 0) :
    localRoundedWedgeChart hδ hq z = roundedWedgeChartMap δ z :=
  rfl

theorem localRoundedWedgeChart_isImage
    {δ : ℝ} (hδ : 0 < δ) {q : ℝ × ℝ}
    (hq : roundedWedgeDefining δ q = 0) :
    (localRoundedWedgeChart hδ hq).IsImage
      (coordinateRoundedWedge δ) coordinateHalfPlane := by
  intro z hz
  simp only [localRoundedWedgeChart_apply, roundedWedgeChartMap,
    coordinateRoundedWedge, coordinateHalfPlane, Set.mem_ofPred_eq]

end Submission
