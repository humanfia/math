/-
Adapted from: here:o023

Finite packet-score algebra and Hilbert/measure bounds, developed on branch x0075.
-/

import Mathlib

/-!
The final finite summation in Section 12.1: endpoint masses control the cubic
integral on a finite cover, and the box volume supplies the factor λ⁻³.
-/

open MeasureTheory
open scoped ENNReal

namespace Submission.Lib.BR3Packet

/-- Endpoint test masses on a finite cover bound the cubic integral. The cover
need not be disjoint, and it is required only on the support of the output. -/
theorem lintegral_cube_le_endpoint_sum
    {Q I : Type*} [MeasurableSpace Q] {μ : Measure Q}
    (s : Finset I) (box : I → Set Q) (mass : I → ℝ≥0∞) (g : Q → ℂ)
    (hbox : ∀ i ∈ s, MeasurableSet (box i))
    (hcover : ∀ q, g q ≠ 0 → ∃ i ∈ s, q ∈ box i)
    (htest : ∀ i ∈ s, ∀ q ∈ box i,
      ‖g q‖ₑ ^ (3 : ℝ) ≤ mass i ^ ((3 : ℝ) / 2)) :
    (∫⁻ q, ‖g q‖ₑ ^ (3 : ℝ) ∂μ) ≤
      ∑ i ∈ s, μ (box i) * mass i ^ ((3 : ℝ) / 2) := by
  classical
  calc
    _ ≤ ∫⁻ q, ∑ i ∈ s,
        (box i).indicator (fun _ => mass i ^ ((3 : ℝ) / 2)) q ∂μ := by
      apply lintegral_mono
      intro q
      by_cases hg : g q = 0
      · simp only [hg, enorm_zero, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 3)]
        exact zero_le
      · obtain ⟨i, hi, hqi⟩ := hcover q hg
        calc
          _ ≤ (box i).indicator (fun _ => mass i ^ ((3 : ℝ) / 2)) q := by
            simpa only [Set.indicator_of_mem hqi] using htest i hi q hqi
          _ ≤ ∑ j ∈ s,
              (box j).indicator (fun _ => mass j ^ ((3 : ℝ) / 2)) q :=
            Finset.single_le_sum
              (f := fun j => (box j).indicator (fun _ => mass j ^ ((3 : ℝ) / 2)) q)
              (fun j _ => zero_le) hi
    _ = ∑ i ∈ s, μ (box i) * mass i ^ ((3 : ℝ) / 2) := by
      rw [lintegral_finsetSum s (fun i hi => measurable_const.indicator (hbox i hi))]
      apply Finset.sum_congr rfl
      intro i hi
      rw [lintegral_indicator_const (hbox i hi), mul_comm]

/-- A uniform bound on the box volumes factors out of the endpoint sum. -/
theorem eLpNorm_three_le_endpoint_sum
    {Q I : Type*} [MeasurableSpace Q] {μ : Measure Q}
    (s : Finset I) (box : I → Set Q) (mass : I → ℝ≥0∞) (g : Q → ℂ)
    (hg : AEStronglyMeasurable g μ)
    (hbox : ∀ i ∈ s, MeasurableSet (box i))
    (hcover : ∀ q, g q ≠ 0 → ∃ i ∈ s, q ∈ box i)
    (htest : ∀ i ∈ s, ∀ q ∈ box i,
      ‖g q‖ₑ ^ (3 : ℝ) ≤ mass i ^ ((3 : ℝ) / 2))
    {v : ℝ≥0∞} (hvol : ∀ i ∈ s, μ (box i) ≤ v) :
    eLpNorm g 3 μ ≤ (v * ∑ i ∈ s, mass i ^ ((3 : ℝ) / 2)) ^ ((1 : ℝ) / 3) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (3 : ℝ≥0∞) ≠ 0)
    (by norm_num : (3 : ℝ≥0∞) ≠ ⊤) hg]
  norm_num only [ENNReal.toReal_ofNat]
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  refine (lintegral_cube_le_endpoint_sum s box mass g hbox hcover htest).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => mul_le_mul' (hvol i hi) le_rfl

/-- The endpoint cubic sum with loss `loss` gives the L3 frequency exponent
`-1 + loss / 3`. This keeps the box-volume and packet-growth constants separate. -/
theorem eLpNorm_three_le_of_endpoint_growth
    {Q I : Type*} [MeasurableSpace Q] {μ : Measure Q}
    (s : Finset I) (box : I → Set Q) (mass : I → ℝ≥0∞) (g : Q → ℂ)
    (hg : AEStronglyMeasurable g μ)
    (hbox : ∀ i ∈ s, MeasurableSet (box i))
    (hcover : ∀ q, g q ≠ 0 → ∃ i ∈ s, q ∈ box i)
    (htest : ∀ i ∈ s, ∀ q ∈ box i,
      ‖g q‖ₑ ^ (3 : ℝ) ≤ mass i ^ ((3 : ℝ) / 2))
    {lam : ℝ} (hlam : 0 < lam) (loss : ℝ) (Cv Cm V : ℝ≥0∞)
    (hvol : ∀ i ∈ s, μ (box i) ≤ Cv * ENNReal.ofReal lam ^ (-3 : ℝ))
    (hmass : (∑ i ∈ s, mass i ^ ((3 : ℝ) / 2)) ≤
      Cm * ENNReal.ofReal lam ^ loss * V) :
    eLpNorm g 3 μ ≤ (Cv * Cm) ^ ((1 : ℝ) / 3) *
      ENNReal.ofReal lam ^ (-1 + loss / 3) * V ^ ((1 : ℝ) / 3) := by
  refine (eLpNorm_three_le_endpoint_sum s box mass g hg hbox hcover htest hvol).trans ?_
  calc
    _ ≤ (Cv * ENNReal.ofReal lam ^ (-3 : ℝ) *
        (Cm * ENNReal.ofReal lam ^ loss * V)) ^ ((1 : ℝ) / 3) :=
      ENNReal.rpow_le_rpow (mul_le_mul' le_rfl hmass) (by norm_num)
    _ = ((Cv * Cm) * ENNReal.ofReal lam ^ (-3 + loss) * V) ^ ((1 : ℝ) / 3) := by
      rw [ENNReal.rpow_add _ _ (ENNReal.ofReal_ne_zero_iff.mpr hlam)
        ENNReal.ofReal_ne_top]
      congr 1
      ring
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
        show (-3 + loss) * ((1 : ℝ) / 3) = -1 + loss / 3 by ring]

end Submission.Lib.BR3Packet
