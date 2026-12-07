import Mathlib

open MeasureTheory Set

namespace Submission.Obl.Forrelation__gaussian_poincare

/-- Cauchy--Schwarz against the constant function on a compact interval. -/
lemma interval_sq_integral_le {g : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hg : Continuous g) :
    (∫ t in a..b, g t) ^ 2 ≤ (b - a) * ∫ t in a..b, (g t) ^ 2 := by
  rcases hab.eq_or_lt with h | h
  · subst b
    simp
  let m : ℝ := b - a
  let q : ℝ := ∫ t in a..b, g t
  have hm : 0 < m := sub_pos.mpr h
  have hi : IntervalIntegrable g volume a b := hg.intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun t => (g t) ^ 2) volume a b :=
    (hg.pow 2).intervalIntegrable _ _
  have hnonneg : 0 ≤ ∫ t in a..b, (m * g t - q) ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall hab (fun _ => sq_nonneg _)
  have heq : (∫ t in a..b, (m * g t - q) ^ 2) =
      m ^ 2 * (∫ t in a..b, (g t) ^ 2) - m * q ^ 2 := by
    calc
      (∫ t in a..b, (m * g t - q) ^ 2) =
          ∫ t in a..b, (m ^ 2 * (g t) ^ 2 - (2 * m * q) * g t + q ^ 2) := by
        congr 1
        funext t
        ring
      _ = m ^ 2 * (∫ t in a..b, (g t) ^ 2) - (2 * m * q) * q + m * q ^ 2 := by
        rw [intervalIntegral.integral_add
          (f := fun t => m ^ 2 * (g t) ^ 2 - (2 * m * q) * g t)
          (g := fun _ => q ^ 2)
          ((hi2.const_mul (m ^ 2)).sub (hi.const_mul (2 * m * q))) (intervalIntegrable_const)]
        rw [intervalIntegral.integral_sub (hi2.const_mul (m ^ 2)) (hi.const_mul (2 * m * q))]
        simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
          smul_eq_mul]
        rfl
      _ = _ := by ring
  rw [heq] at hnonneg
  have hm' : 0 ≤ m * ((∫ t in a..b, (g t) ^ 2) * m - q ^ 2) := by
    nlinarith [hnonneg]
  have hh := (mul_nonneg_iff_of_pos_left hm).mp hm'
  dsimp [m, q] at hh
  nlinarith

/-- An `L²` form of the fundamental theorem of calculus. -/
lemma sq_sub_le_interval_integral_sq {g g' : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hderiv : ∀ t, HasDerivAt g (g' t) t) (hg' : Continuous g') :
    (g b - g a) ^ 2 ≤ (b - a) * ∫ t in a..b, (g' t) ^ 2 := by
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hderiv t) (hg'.intervalIntegrable a b)]
  exact interval_sq_integral_le hab hg'

/-- The path estimate after integrating an auxiliary probability variable. -/
lemma integral_sq_sub_le_integral_sq_deriv
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]
    {g g' : ℝ → Ω → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hderiv : ∀ ω t, HasDerivAt (fun s => g s ω) (g' t ω) t)
    (hg' : ∀ ω, Continuous (fun t => g' t ω))
    (hend : Integrable (fun ω => (g b ω - g a ω) ^ 2) μ)
    (hjoint : Integrable (fun z : ℝ × Ω => (g' z.1 z.2) ^ 2)
      ((volume.restrict (uIoc a b)).prod μ)) :
    (∫ ω, (g b ω - g a ω) ^ 2 ∂μ) ≤
      (b - a) * ∫ t in a..b, ∫ ω, (g' t ω) ^ 2 ∂μ := by
  have hint : Integrable (fun ω => ∫ t in a..b, (g' t ω) ^ 2) μ := by
    simpa only [intervalIntegral.integral_of_le hab, uIoc_of_le hab] using
      hjoint.integral_prod_right
  calc
    (∫ ω, (g b ω - g a ω) ^ 2 ∂μ) ≤
        ∫ ω, (b - a) * (∫ t in a..b, (g' t ω) ^ 2) ∂μ := by
      apply integral_mono hend (hint.const_mul _)
      exact fun ω => sq_sub_le_interval_integral_sq hab (hderiv ω) (hg' ω)
    _ = (b - a) * ∫ ω, (∫ t in a..b, (g' t ω) ^ 2) ∂μ := integral_const_mul _ _
    _ = (b - a) * ∫ t in a..b, ∫ ω, (g' t ω) ^ 2 ∂μ := by
      rw [intervalIntegral_integral_swap hjoint]

/-- Constant expected squared speed bounds the expected squared endpoint distance.
The product integrability needed for Fubini follows from the slice hypotheses. -/
lemma integral_sq_sub_le_of_constant_energy
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]
    {g g' : ℝ → Ω → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hderiv : ∀ ω t, HasDerivAt (fun s => g s ω) (g' t ω) t)
    (hg' : ∀ ω, Continuous (fun t => g' t ω))
    (hend : Integrable (fun ω => (g b ω - g a ω) ^ 2) μ)
    (hmeas : AEStronglyMeasurable (fun z : ℝ × Ω => (g' z.1 z.2) ^ 2)
      ((volume.restrict (uIoc a b)).prod μ))
    (hslice : ∀ t, Integrable (fun ω => (g' t ω) ^ 2) μ)
    (henergy : ∀ t, (∫ ω, (g' t ω) ^ 2 ∂μ) = C) :
    (∫ ω, (g b ω - g a ω) ^ 2 ∂μ) ≤ (b - a) ^ 2 * C := by
  haveI : IsFiniteMeasure (volume.restrict (uIoc a b)) := ⟨by simp⟩
  have hjoint : Integrable (fun z : ℝ × Ω => (g' z.1 z.2) ^ 2)
      ((volume.restrict (uIoc a b)).prod μ) := by
    apply (integrable_prod_iff hmeas).2
    refine ⟨Filter.Eventually.of_forall hslice, ?_⟩
    simp only [Real.norm_eq_abs, abs_sq, henergy]
    exact integrable_const C
  calc
    (∫ ω, (g b ω - g a ω) ^ 2 ∂μ) ≤
        (b - a) * ∫ t in a..b, ∫ ω, (g' t ω) ^ 2 ∂μ :=
      integral_sq_sub_le_integral_sq_deriv hab hderiv hg' hend hjoint
    _ = (b - a) ^ 2 * C := by
      simp only [henergy, intervalIntegral.integral_const, smul_eq_mul]
      ring

end Submission.Obl.Forrelation__gaussian_poincare
