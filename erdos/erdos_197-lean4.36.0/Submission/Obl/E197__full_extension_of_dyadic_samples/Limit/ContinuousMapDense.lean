module

public import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.UrysohnsLemma

/-! Adapted from the supplied file `Submission/Erdos197/Analysis/MeasureTheory/Function/ContinuousMapDense.lean`. -/

public section

namespace Submission.Obl.E197__full_extension_of_dyadic_samples.Limit

open Set

namespace MeasureTheory

open _root_.MeasureTheory

variable {X : Type*} [TopologicalSpace X] [T2Space X] [NormalSpace X] [LocallyCompactSpace X]
  [MeasurableSpace X] [BorelSpace X] {measure : Measure X} [measure.Regular]

private theorem abs_sub_mul_clamp_le {value cutoff : ℝ} (hvalue : value ∈ Icc 0 1)
    (hcutoff : cutoff ∈ Icc 0 1) (hone : value ≠ 0 → cutoff = 1) (approx : ℝ) :
    |value - cutoff * max 0 (min 1 approx)| ≤ |value - approx| := by
  have hclip₀ : 0 ≤ max 0 (min 1 approx) := le_max_left _ _
  have hclip₁ : max 0 (min 1 approx) ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have hclip : |value - max 0 (min 1 approx)| ≤ |value - approx| := by
    rcases le_or_gt approx 0 with hzero | hpos
    · rw [max_eq_left ((min_le_right _ _).trans hzero), sub_zero, abs_of_nonneg hvalue.1,
        abs_of_nonneg (sub_nonneg.mpr (hzero.trans hvalue.1))]
      linarith
    rcases le_or_gt approx 1 with hle | hgt
    · rw [min_eq_right hle, max_eq_right hpos.le]
    rw [min_eq_left hgt.le, max_eq_right zero_le_one,
      abs_of_nonpos (sub_nonpos.mpr hvalue.2),
      abs_of_nonpos (sub_nonpos.mpr (hvalue.2.trans hgt.le))]
    linarith
  by_cases hzero : value = 0
  · refine (?_ : |value - cutoff * max 0 (min 1 approx)| ≤
        |value - max 0 (min 1 approx)|).trans hclip
    rw [hzero, zero_sub, zero_sub, abs_neg, abs_neg, abs_of_nonneg hclip₀,
      abs_of_nonneg (mul_nonneg hcutoff.1 hclip₀)]
    exact mul_le_of_le_one_left hclip₀ hcutoff.2
  · simpa only [hone hzero, one_mul] using hclip

theorem Integrable.exists_hasCompactSupport_integral_sub_le_of_ae_support_subset
    {weight : X → ℝ} (hweight : Integrable weight measure)
    (hbound : ∀ᵐ point ∂measure, weight point ∈ Icc 0 1)
    {band domain : Set X} (hband : IsCompact band) (hdomain : IsOpen domain)
    (hsubset : band ⊆ domain) (hsupport : ∀ᵐ point ∂measure, weight point ≠ 0 → point ∈ band)
    {error : ℝ} (herror : 0 < error) :
    ∃ approx : X → ℝ, Continuous approx ∧ HasCompactSupport approx ∧
      Function.support approx ⊆ domain ∧ (∀ point, approx point ∈ Icc 0 1) ∧
      (∫ point, ‖weight point - approx point‖ ∂measure) ≤ error := by
  obtain ⟨raw, _, hraw, hcontinuous, hint⟩ :=
    hweight.exists_hasCompactSupport_integral_sub_le herror
  obtain ⟨cutoff, hone, hzero, hcompact, hcutoff⟩ :=
    exists_continuous_one_zero_of_isCompact hband hdomain.isClosed_compl
      (disjoint_compl_right_iff_subset.mpr hsubset)
  let approx := fun point ↦ cutoff point * max 0 (min 1 (raw point))
  have hcont : Continuous approx := cutoff.continuous.mul
    (continuous_const.max (continuous_const.min hcontinuous))
  have hcompactApprox : HasCompactSupport approx := hcompact.mul_right
  refine ⟨approx, hcont, hcompactApprox, ?_, ?_, ?_⟩
  · intro point hp
    by_contra hout
    exact hp (show approx point = 0 by simp only [approx, hzero hout, Pi.zero_apply, zero_mul])
  · intro point
    have hclip₀ : 0 ≤ max 0 (min 1 (raw point)) := le_max_left _ _
    have hclip₁ : max 0 (min 1 (raw point)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
    exact ⟨mul_nonneg (hcutoff point).1 hclip₀,
      (mul_le_of_le_one_left hclip₀ (hcutoff point).2).trans hclip₁⟩
  · refine (integral_mono_ae (hweight.sub
      (hcont.integrable_of_hasCompactSupport hcompactApprox)).norm
      (hweight.sub hint).norm ?_).trans hraw
    filter_upwards [hbound, hsupport] with point hp hmem
    simpa only [Real.norm_eq_abs, Pi.sub_apply, approx] using
      abs_sub_mul_clamp_le hp (hcutoff point) (fun hn ↦ hone (hmem hn)) (raw point)

end MeasureTheory

end Submission.Obl.E197__full_extension_of_dyadic_samples.Limit
