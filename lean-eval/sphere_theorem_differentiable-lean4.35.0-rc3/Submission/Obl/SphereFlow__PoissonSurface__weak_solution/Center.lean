import Submission.Obl.SphereFlow__PoissonSurface__weak_solution.Chart

open Bundle MeasureTheory Set
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__PoissonSurface__weak_solution

set_option linter.unusedSectionVars false
set_option maxHeartbeats 500000

open Submission.Obl.SphereFlow__conformal_surface_rounding

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  (μ : Measure M) [IsFiniteMeasure μ]

/-- Subtract the integral mean, with the zero-measure case included. -/
noncomputable def energyCentered (a : M → ℝ) : M → ℝ :=
  fun x => a x + -(∫ y, a y ∂μ) / μ.real univ

lemma energyCentered_smooth {a : M → ℝ} (ha : ContMDiff I 𝓘(ℝ, ℝ) ∞ a) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (energyCentered μ a) :=
  ha.add contMDiff_const

lemma energyCentered_integral {a : M → ℝ} (ha : ContMDiff I 𝓘(ℝ, ℝ) ∞ a) :
    ∫ x, energyCentered μ a x ∂μ = 0 := by
  by_cases hμ : μ = 0
  · simp [hμ]
  have hm : μ.real univ ≠ 0 := by
    rw [Measure.real, ENNReal.toReal_ne_zero]
    exact ⟨Measure.measure_univ_ne_zero.mpr hμ, measure_ne_top _ _⟩
  dsimp only [energyCentered]
  rw [integral_add (smooth_integrable I μ ha) (integrable_const _),
    integral_const, smul_eq_mul]
  change (∫ x, a x ∂μ) + μ.real univ * (-(∫ y, a y ∂μ) / μ.real univ) = 0
  field_simp
  ring

noncomputable def energyCenter (a : M → ℝ) (ha : ContMDiff I 𝓘(ℝ, ℝ) ∞ a) : EnergyTest I μ :=
  ⟨energyCentered μ a, energyCentered_smooth I μ ha, energyCentered_integral I μ ha⟩

variable [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

lemma pairing_energyCentered_left {a : M → ℝ} (ha : ContMDiff I 𝓘(ℝ, ℝ) ∞ a)
    (b : M → ℝ) (x : M) : pairing (I := I) (energyCentered μ a) b x = pairing (I := I) a b x := by
  have hh := pairing_add_left (I := I) (a := a)
    (b := fun _ => -(∫ y, a y ∂μ) / μ.real univ) ha contMDiff_const b x
  have hc : energyCentered μ a = (a + fun _ => -(∫ y, a y ∂μ) / μ.real univ) := rfl
  rw [hc]
  exact hh.trans (by rw [pairing_const_left, add_zero])

lemma pairing_energyCentered_right (a : M → ℝ) {b : M → ℝ} (hb : ContMDiff I 𝓘(ℝ, ℝ) ∞ b)
    (x : M) : pairing (I := I) a (energyCentered μ b) x = pairing (I := I) a b x := by
  rw [pairing_symm, pairing_energyCentered_left I μ hb, pairing_symm]

lemma energy_energyCentered_right (a : M → ℝ) {b : M → ℝ} (hb : ContMDiff I 𝓘(ℝ, ℝ) ∞ b) :
    energy I μ a (energyCentered μ b) = energy I μ a b := by
  unfold energy
  simp only [pairing_energyCentered_right I μ a hb]

lemma integral_mul_energyCentered {f a : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (ha : ContMDiff I 𝓘(ℝ, ℝ) ∞ a) (hf0 : ∫ x, f x ∂μ = 0) :
    ∫ x, f x * energyCentered μ a x ∂μ = ∫ x, f x * a x ∂μ := by
  simp only [energyCentered, mul_add]
  have hfa : Integrable (fun x => f x * a x) μ := smooth_integrable I μ (hf.mul ha)
  rw [integral_add hfa
    ((smooth_integrable I μ hf).mul_const _), integral_mul_const, hf0, zero_mul, add_zero]

end Submission.Obl.SphereFlow__PoissonSurface__weak_solution
