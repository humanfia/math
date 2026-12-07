module

public import Submission.Obl.E197__full_extension_of_dyadic_samples.Limit.ProgressionSpectra
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Submission.Obl.E197__full_extension_of_dyadic_samples.Limit.DensityUniqueness
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Data.Int.Interval
import Mathlib.Topology.UrysohnsLemma

/-! Adapted from the supplied file `Submission/Erdos197/Analysis/Fourier/ProgressionWeakTests.lean`. -/

public section

namespace Submission.Obl.E197__full_extension_of_dyadic_samples.Limit

open _root_.Filter _root_.MeasureTheory
open Filter MeasureTheory Set
open scoped Topology

namespace Erdos197

private theorem finite_support_of_div_mem_Icc {scale lower upper : ℝ} (hscale : 0 < scale)
    {weight : ℤ → ℝ}
    (hband : ∀ entry, weight entry ≠ 0 → (entry : ℝ) / scale ∈ Icc lower upper) :
    (Function.support weight).Finite := by
  refine (Finset.Icc ⌈lower * scale⌉ ⌊upper * scale⌋ : Finset ℤ).finite_toSet.subset ?_
  intro entry hentry
  have hb := hband entry hentry
  exact Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr ((le_div_iff₀ hscale).mp hb.1),
    Int.le_floor.mpr ((div_le_iff₀ hscale).mp hb.2)⟩

theorem tendsto_phaseSample_sum_complex {base : Measure (ℝ × PhaseProduct)}
    [IsLocallyFiniteMeasure base] {scale : ℕ → ℝ} (frequency : ℕ → PhaseProduct)
    (weight : ℕ → ℤ → ℝ) (hfinite : ∀ index, (Function.support (weight index)).Finite)
    (density : ℝ × PhaseProduct → ℝ) (hdensity : Measurable density)
    (hbound : ∀ point, ‖density point‖ ≤ 1)
    (hweak : ∀ (test : ℝ × PhaseProduct → ℝ), Continuous test → HasCompactSupport test →
      Tendsto (fun index ↦ (∑' entry : ℤ, weight index entry *
        test (phaseSample (scale index) (frequency index) entry)) / scale index) atTop
        (𝓝 (∫ point, density point * test point ∂base)))
    (test : ℝ × PhaseProduct → ℂ) (hcontinuous : Continuous test)
    (hcompact : HasCompactSupport test) :
    Tendsto (fun index ↦ (∑' entry : ℤ, (weight index entry : ℂ) *
      test (phaseSample (scale index) (frequency index) entry)) / (scale index : ℂ)) atTop
      (𝓝 (∫ point, (density point : ℂ) * test point ∂base)) := by
  have hint : Integrable (fun point ↦ (density point : ℂ) * test point) base := by
    exact (hcontinuous.integrable_of_hasCompactSupport hcompact).bdd_mul
      (Complex.continuous_ofReal.measurable.comp hdensity).aestronglyMeasurable
      (ae_of_all _ fun point ↦ by simpa only [Complex.norm_real] using hbound point)
  have hsum (index : ℕ) : Summable (fun entry : ℤ ↦ (weight index entry : ℂ) *
      test (phaseSample (scale index) (frequency index) entry)) := by
    apply summable_of_hasFiniteSupport
    refine (hfinite index).subset fun entry hentry ↦ ?_
    contrapose! hentry
    simp only [Function.notMem_support] at hentry ⊢
    simp [hentry]
  have hre := hweak (Complex.re ∘ test) (Complex.continuous_re.comp hcontinuous)
    (hcompact.comp_left Complex.zero_re)
  have him := hweak (Complex.im ∘ test) (Complex.continuous_im.comp hcontinuous)
    (hcompact.comp_left Complex.zero_im)
  apply Complex.equivRealProdCLM.toHomeomorph.isInducing.tendsto_nhds_iff.mpr
  change Tendsto (fun index ↦ (_, _)) atTop (𝓝 (_, _))
  convert hre.prodMk_nhds him using 1
  · funext index
    simp only [Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.re_tsum (hsum index),
      Complex.im_tsum (hsum index), Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, add_zero, Function.comp_apply]
  · apply congrArg nhds
    apply Prod.ext
    · have h := (integral_re hint).symm
      change (∫ point, (density point : ℂ) * test point ∂base).re =
        ∫ point, ((density point : ℂ) * test point).re ∂base at h
      simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Function.comp_apply] using h
    · have h := (integral_im hint).symm
      change (∫ point, (density point : ℂ) * test point ∂base).im =
        ∫ point, ((density point : ℂ) * test point).im ∂base at h
      simpa only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Function.comp_apply] using h

theorem tendsto_phaseSample_sum_phaseFourierTest (haar : Measure PhaseProduct)
    [IsFiniteMeasure haar] {scale : ℕ → ℝ} (hscale : ∀ index, 0 < scale index)
    (frequency : ℕ → PhaseProduct) (weight : ℕ → ℤ → ℝ) {lower upper : ℝ}
    (hband : ∀ index entry, weight index entry ≠ 0 → (entry : ℝ) / scale index ∈ Icc lower upper)
    (density : ℝ × PhaseProduct → ℝ) (hdensity : Measurable density)
    (hbound : ∀ point, ‖density point‖ ≤ 1)
    (hsupport : ∀ᵐ point ∂(volume : Measure ℝ).prod haar,
      density point ≠ 0 → point.1 ∈ Icc lower upper)
    (hweak : ∀ (test : ℝ × PhaseProduct → ℝ), Continuous test → HasCompactSupport test →
      Tendsto (fun index ↦ (∑' entry : ℤ, weight index entry *
        test (phaseSample (scale index) (frequency index) entry)) / scale index) atTop
        (𝓝 (∫ point, density point * test point ∂(volume : Measure ℝ).prod haar)))
    (character : ℕ →₀ ℤ) (drift : ℝ) :
    Tendsto (fun index ↦ (∑' entry : ℤ, (weight index entry : ℂ) *
      phaseFourierTest character drift (phaseSample (scale index) (frequency index) entry)) /
        (scale index : ℂ)) atTop
      (𝓝 (∫ point, (density point : ℂ) * phaseFourierTest character drift point
        ∂(volume : Measure ℝ).prod haar)) := by
  obtain ⟨cutoff, hone, _, hcompact, _⟩ := exists_continuous_one_zero_of_isCompact
    ((isCompact_Icc (a := lower) (b := upper)).prod
      (isCompact_univ : IsCompact (univ : Set PhaseProduct)))
    isClosed_empty (disjoint_empty _)
  let test := fun point ↦ (cutoff point : ℂ) * phaseFourierTest character drift point
  have htest : Continuous test := (Complex.continuous_ofReal.comp cutoff.continuous).mul
    (continuous_phaseFourierTest _ _)
  have htestCompact : HasCompactSupport test := (hcompact.comp_left Complex.ofReal_zero).mul_right
  have htestEq {point : ℝ × PhaseProduct} (hp : point.1 ∈ Icc lower upper) :
      test point = phaseFourierTest character drift point := by
    have hpoint := hone (show point ∈ Icc lower upper ×ˢ (univ : Set PhaseProduct) from
      ⟨hp, mem_univ _⟩)
    change cutoff point = 1 at hpoint
    simp only [test, hpoint, Complex.ofReal_one, one_mul]
  have hlim := tendsto_phaseSample_sum_complex frequency weight
    (fun index ↦ finite_support_of_div_mem_Icc (hscale index) (hband index))
    density hdensity hbound hweak test htest htestCompact
  have hEq : (∫ point, (density point : ℂ) * test point ∂(volume : Measure ℝ).prod haar) =
      ∫ point, (density point : ℂ) * phaseFourierTest character drift point
        ∂(volume : Measure ℝ).prod haar := by
    apply integral_congr_ae
    filter_upwards [hsupport] with point hp
    by_cases hzero : density point = 0
    · simp [hzero]
    · rw [htestEq (hp hzero)]
  rw [hEq] at hlim
  refine hlim.congr fun index ↦ congrArg (fun sum : ℂ ↦ sum / (scale index : ℂ)) ?_
  apply tsum_congr
  intro entry
  by_cases hzero : weight index entry = 0
  · simp [hzero]
  · rw [htestEq (hband index entry hzero)]

theorem tendsto_phaseSample_sum_of_tendsto_positive {haar : Measure PhaseProduct}
    [IsFiniteMeasure haar] {scale : ℕ → ℝ} (hscale : ∀ index, 0 < scale index)
    (frequency : ℕ → PhaseProduct)
    (hweak : ∀ (test : ℝ × PhaseProduct → ℝ), Continuous test → HasCompactSupport test →
      Tendsto (fun index ↦ (∑' entry : ℤ, if 0 < entry then
        test (phaseSample (scale index) (frequency index) entry) else 0) / scale index) atTop
        (𝓝 (∫ point, test point ∂(volume.restrict (Ioi (0 : ℝ))).prod haar)))
    (approx : ℝ × PhaseProduct → ℝ) (happrox : Continuous approx)
    (hcompact : HasCompactSupport approx) (hsupport : ∀ point, approx point ≠ 0 → 0 < point.1)
    (test : ℝ × PhaseProduct → ℝ) (hcontinuous : Continuous test) :
    Tendsto (fun index ↦ (∑' entry : ℤ, approx (phaseSample (scale index) (frequency index) entry) *
      test (phaseSample (scale index) (frequency index) entry)) / scale index) atTop
      (𝓝 (∫ point, approx point * test point ∂(volume : Measure ℝ).prod haar)) := by
  let weighted := approx * test
  have hrestrict : (∫ point, weighted point ∂(volume.restrict (Ioi (0 : ℝ))).prod haar) =
      ∫ point, weighted point ∂(volume : Measure ℝ).prod haar := by
    rw [Measure.restrict_prod_eq_prod_univ, ← integral_indicator
      (measurableSet_Ioi.prod MeasurableSet.univ)]
    apply integral_congr_ae
    filter_upwards [] with point
    by_cases hp : point ∈ Ioi (0 : ℝ) ×ˢ (univ : Set PhaseProduct)
    · exact indicator_of_mem hp _
    · rw [indicator_of_notMem hp]
      by_contra hne
      exact hp ⟨hsupport point (fun hz ↦ hne (by simp [weighted, hz])), mem_univ _⟩
  have hlim := hweak weighted (happrox.mul hcontinuous) hcompact.mul_right
  rw [hrestrict] at hlim
  refine hlim.congr fun index ↦ congrArg (fun sum : ℝ ↦ sum / scale index) ?_
  apply tsum_congr
  intro entry
  split_ifs with hp
  · rfl
  · have hz : approx (phaseSample (scale index) (frequency index) entry) = 0 := by
      by_contra hn
      have hpos := hsupport _ hn
      change 0 < (entry : ℝ) / scale index at hpos
      exact hp (by exact_mod_cast (div_pos_iff_of_pos_right (hscale index)).mp hpos)
    simp [hz]

theorem ae_support_subset_Icc_of_tendsto_phaseSample (haar : Measure PhaseProduct)
    [IsFiniteMeasure haar] {scale : ℕ → ℝ} (frequency : ℕ → PhaseProduct)
    (weight : ℕ → ℤ → ℝ) {lower upper : ℝ}
    (hband : ∀ index entry, weight index entry ≠ 0 → (entry : ℝ) / scale index ∈ Icc lower upper)
    {density : ℝ × PhaseProduct → ℝ} (hdensity : Measurable density)
    (hbound : ∀ point, density point ∈ Icc 0 1)
    (hweak : ∀ (test : ℝ × PhaseProduct → ℝ), Continuous test → HasCompactSupport test →
      Tendsto (fun index ↦ (∑' entry : ℤ, weight index entry *
        test (phaseSample (scale index) (frequency index) entry)) / scale index) atTop
        (𝓝 (∫ point, density point * test point ∂(volume : Measure ℝ).prod haar))) :
    ∀ᵐ point ∂(volume : Measure ℝ).prod haar, density point ≠ 0 → point.1 ∈ Icc lower upper := by
  let outside (point : ℝ × PhaseProduct) := min 1 (max 0 (max (lower - point.1) (point.1 - upper)))
  have hcontinuous : Continuous outside := by unfold outside; fun_prop
  have hnonneg (point : ℝ × PhaseProduct) : 0 ≤ outside point :=
    le_min zero_le_one (le_max_left _ _)
  have hzero {point : ℝ × PhaseProduct} (hp : point.1 ∈ Icc lower upper) : outside point = 0 := by
    simp only [outside, max_eq_left (max_le (sub_nonpos.mpr hp.1) (sub_nonpos.mpr hp.2)),
      min_eq_right zero_le_one]
  have hpos {point : ℝ × PhaseProduct} (hp : point.1 ∉ Icc lower upper) : 0 < outside point := by
    have hp' : 0 < max (lower - point.1) (point.1 - upper) := by
      simp only [mem_Icc, not_and_or, not_le] at hp
      rcases hp with hp | hp
      · exact (sub_pos.mpr hp).trans_le (le_max_left _ _)
      · exact (sub_pos.mpr hp).trans_le (le_max_right _ _)
    exact lt_min zero_lt_one (hp'.trans_le (le_max_right _ _))
  have heq : (fun point ↦ density point * outside point) =ᵐ[(volume : Measure ℝ).prod haar]
      (fun _ ↦ 0) := by
    refine ae_eq_of_integral_mul_eq_on_compactlySupported (hdensity.mul hcontinuous.measurable)
      measurable_const (fun point ↦ ⟨mul_nonneg (hbound point).1 (hnonneg point),
        (mul_le_of_le_one_right (hbound point).1 (min_le_left _ _)).trans (hbound point).2⟩)
      (fun _ ↦ ⟨le_rfl, zero_le_one⟩) ?_
    intro test htest hcompact
    have h := hweak (outside * test) (hcontinuous.mul htest) hcompact.mul_left
    have hs (index : ℕ) : (∑' entry : ℤ, weight index entry *
        (outside * test) (phaseSample (scale index) (frequency index) entry)) = 0 := by
      rw [show (fun entry : ℤ ↦ weight index entry *
          (outside * test) (phaseSample (scale index) (frequency index) entry)) =
          fun _ ↦ 0 by
        funext entry
        by_cases hw : weight index entry = 0
        · simp only [hw, zero_mul]
        · change weight index entry * (outside (phaseSample (scale index) (frequency index)
            entry) * test (phaseSample (scale index) (frequency index) entry)) = 0
          rw [hzero (hband index entry hw), zero_mul, mul_zero], tsum_zero]
    simp only [hs, zero_div] at h
    simp only [Pi.mul_apply, ← mul_assoc] at h
    simpa only [zero_mul, integral_zero] using tendsto_nhds_unique h tendsto_const_nhds
  filter_upwards [heq] with point hp hn
  by_contra hout
  exact (mul_ne_zero hn (hpos hout).ne') hp

end Erdos197

end Submission.Obl.E197__full_extension_of_dyadic_samples.Limit
