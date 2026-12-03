import Mathlib

namespace Submission.Obl.hs304_escape_cutoff_decay

open MeasureTheory Filter
open scoped InnerProductSpace

/-- Any bounded kernel bounded above by one has quadratic form at most one
on nonnegative probability densities. This uses only its a.e. integral formula. -/
theorem L2_quadratic_le_one_of_kernel_formula
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (k : X → X → ℝ)
    (hkm : ∀ x, AEStronglyMeasurable (k x) μ)
    (hbounded : ∀ x, ∃ C : ℝ, ∀ t, ‖k x t‖ ≤ C)
    (hk : ∀ x t, k x t ≤ 1)
    (hT : ∀ u : Lp ℝ 2 μ, T u =ᵐ[μ] fun x => ∫ t, u t * k x t ∂μ)
    (u : Lp ℝ 2 μ) (hupos : ∀ᵐ x ∂μ, 0 ≤ u x)
    (humass : ∫ x, u x ∂μ = 1) : ⟪u, T u⟫_ℝ ≤ 1 := by
  have hui : Integrable u μ := (Lp.memLp u).integrable (by norm_num)
  have hF (x : X) : (∫ t, u t * k x t ∂μ) ≤ 1 := by
    obtain ⟨C, hC⟩ := hbounded x
    have hrow : Integrable (fun t => u t * k x t) μ :=
      hui.mul_bdd (hkm x) (ae_of_all _ hC)
    rw [← humass]
    apply integral_mono_ae hrow hui
    filter_upwards [hupos] with t ht
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hk x t) ht
  have hbound : ∀ᵐ x ∂μ, (T u) x ≤ 1 := by
    filter_upwards [hT u] with x hx
    rw [hx]
    exact hF x
  rw [MeasureTheory.L2.inner_def, ← humass]
  simp only [Real.inner_apply]
  apply integral_mono_ae ((Lp.memLp u).integrable_mul (Lp.memLp (T u))) hui
  filter_upwards [hupos, hbound] with x hux hFx
  simpa only [Pi.mul_apply, mul_one] using mul_le_mul_of_nonneg_left hFx hux

/-- The probability energy bound for a multiplicative convolution, including
operators on a restricted measure of the ambient group. -/
theorem L2_convolution_quadratic_le_one
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsFiniteMeasure μ] (v : G → ℝ) (hv : Continuous v)
    (hvbound : ∀ z, |v z| ≤ 1)
    (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hT : ∀ u : Lp ℝ 2 μ, T u =ᵐ[μ] fun x => ∫ t, u t * v (t⁻¹ * x) ∂μ)
    (u : Lp ℝ 2 μ) (hupos : ∀ᵐ x ∂μ, 0 ≤ u x)
    (humass : ∫ x, u x ∂μ = 1) : ⟪u, T u⟫_ℝ ≤ 1 := by
  apply L2_quadratic_le_one_of_kernel_formula μ T (fun x t => v (t⁻¹ * x))
    ?_ ?_ ?_ hT u hupos humass
  · intro x
    exact (hv.comp (continuous_inv.mul_const x)).aestronglyMeasurable
  · intro x
    exact ⟨1, fun t => hvbound _⟩
  · intro x t
    exact (le_abs_self _).trans (hvbound _)

end Submission.Obl.hs304_escape_cutoff_decay
