/- Adapted from same-tree o119, session x0401, commit 19d6f4b3eda81f6d7228948a9996d889733ab672,
   Submission/Obl/k4_finite_width_critical_contradiction/LineCoordinates.lean (namespace renamed; any
   earlier provenance is kept below). -/
/- Adapted from same-tree o105, session x0351, commit 735310f,
   Submission/Obl/k4_critical_path_framework/LineCoordinates.lean. -/
import Submission.Obl.k4_finite_width_path_realization.Toolkit.Definitions
import Submission.Obl.k4_dk4_smoothed_problem.CoefficientCoordinates

/-! The affine change of trajectory coefficients used in chart normalization.
The time and spatial changes are performed on whole lines.
-/

namespace Submission.Obl.k4_finite_width_path_realization

section Linear

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The linear part of the passage from normalized lines to original lines. -/
noncomputable def lineChartLinear (e : E ≃ₗ[ℝ] E) (t₀ q : ℝ) (hq : q ≠ 0) :
    (E × E) ≃ₗ[ℝ] (E × E) where
  toFun p := (e p.1 - (t₀ / q) • e p.2, q⁻¹ • e p.2)
  invFun p := (e.symm (p.1 + t₀ • p.2), q • e.symm p.2)
  map_add' p r := by
    ext <;> simp only [Prod.fst_add, Prod.snd_add, map_add, smul_add] <;> abel
  map_smul' a p := by
    change (e (a • p.1) - (t₀ / q) • e (a • p.2), q⁻¹ • e (a • p.2)) =
      (a • (e p.1 - (t₀ / q) • e p.2), a • (q⁻¹ • e p.2))
    simp only [map_smul, smul_sub, smul_smul]
    ext <;> module
  left_inv p := by
    ext <;> simp only [map_add, map_sub, map_smul, LinearEquiv.symm_apply_apply, smul_smul] <;> match_scalars <;> field_simp [hq] <;> ring
  right_inv p := by
    ext <;> simp only [map_add, map_smul, LinearEquiv.apply_symm_apply, smul_smul] <;> match_scalars <;> field_simp [hq] <;> ring

/-- At the changed time, the lifted line has exactly the prescribed affine center. -/
theorem lineChartLinear_evaluate (e : E ≃ₗ[ℝ] E) (t₀ q : ℝ) (hq : q ≠ 0)
    (c u : E) (p : E × E) (τ : ℝ) :
    (c + (lineChartLinear e t₀ q hq p).1) +
      (t₀ + q * τ) • (u + (lineChartLinear e t₀ q hq p).2) =
      c + (t₀ + q * τ) • u + e (p.1 + τ • p.2) := by
  dsimp [lineChartLinear]
  simp only [map_add, map_smul, smul_add, smul_smul]
  match_scalars <;> field_simp [hq] <;> ring

end Linear

section Measurable

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The affine coefficient map is an equivalence of measurable spaces. -/
noncomputable def lineChartEquiv (e : E ≃ₗ[ℝ] E) (t₀ q : ℝ) (hq : q ≠ 0)
    (c u : E) : (E × E) ≃ᵐ (E × E) :=
  (lineChartLinear e t₀ q hq).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv.trans
    (MeasurableEquiv.addRight (c, u))

theorem lineChartEquiv_apply (e : E ≃ₗ[ℝ] E) (t₀ q : ℝ) (hq : q ≠ 0)
    (c u : E) (p : E × E) :
    lineChartEquiv e t₀ q hq c u p =
      (e p.1 - (t₀ / q) • e p.2 + c, q⁻¹ • e p.2 + u) := rfl

theorem lineChartEquiv_evaluate (e : E ≃ₗ[ℝ] E) (t₀ q : ℝ) (hq : q ≠ 0)
    (c u : E) (p : E × E) (τ : ℝ) :
    (lineChartEquiv e t₀ q hq c u p).1 +
      (t₀ + q * τ) • (lineChartEquiv e t₀ q hq c u p).2 =
      c + (t₀ + q * τ) • u + e (p.1 + τ • p.2) := by
  change ((lineChartLinear e t₀ q hq p).1 + c) +
    (t₀ + q * τ) • ((lineChartLinear e t₀ q hq p).2 + u) = _
  simpa only [add_comm] using lineChartLinear_evaluate e t₀ q hq c u p τ

/-- Affine coefficient transport preserves constant-density volume laws,
with the determinant of its linear part as the sole volume factor. -/
theorem map_lineChartEquiv (e : E ≃ₗ[ℝ] E) (t₀ q : ℝ) (hq : q ≠ 0)
    (c u : E) (μ : MeasureTheory.Measure (E × E)) [μ.IsAddHaarMeasure] :
    μ.map (lineChartEquiv e t₀ q hq c u) =
      ENNReal.ofReal |(LinearMap.det (lineChartLinear e t₀ q hq).toLinearMap)⁻¹| • μ := by
  let l := lineChartLinear e t₀ q hq
  have hl : LinearMap.det l.toLinearMap ≠ 0 := by
    rw [← LinearEquiv.coe_det]
    exact Units.ne_zero _
  have hmeas : Measurable (l : E × E → E × E) := by
    simpa only [LinearEquiv.coe_toContinuousLinearEquiv'] using
      l.toContinuousLinearEquiv.continuous.measurable
  have hlin := MeasureTheory.Measure.map_linearMap_addHaar_eq_smul_addHaar μ hl
  simp only [LinearEquiv.coe_coe] at hlin
  change μ.map ((fun p : E × E => p + (c, u)) ∘ l) = _
  rw [← MeasureTheory.Measure.map_map (by fun_prop) hmeas, hlin,
    MeasureTheory.Measure.map_smul _ (by fun_prop), MeasureTheory.map_add_right_eq_self]

end Measurable

end Submission.Obl.k4_finite_width_path_realization
