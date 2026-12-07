import Submission.Obl.SphereFlow__IsoperimetricComparison__curvature_bound.DiskMoments

open Set Filter MeasureTheory
open scoped Topology

namespace Submission.Obl.SphereFlow__IsoperimetricComparison__curvature_bound

def e₁ : ℝ × ℝ := (1, 0)
def e₂ : ℝ × ℝ := (0, 1)

noncomputable def circle (θ : ℝ) : ℝ × ℝ := (Real.cos θ, Real.sin θ)
noncomputable def circleTangent (θ : ℝ) : ℝ × ℝ := (-Real.sin θ, Real.cos θ)

lemma bilinear_pair_expand (B : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ) (p : ℝ × ℝ) :
    B p p = B e₁ e₁ * p.1 ^ 2 + (B e₁ e₂ + B e₂ e₁) * (p.1 * p.2) +
      B e₂ e₂ * p.2 ^ 2 := by
  have hp : p = p.1 • e₁ + p.2 • e₂ := by ext <;> simp [e₁, e₂]
  calc
    B p p = B (p.1 • e₁ + p.2 • e₂) (p.1 • e₁ + p.2 • e₂) := by
      rw [← hp]
    _ = _ := by simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]; ring

set_option maxHeartbeats 20000000 in
theorem integral_unitDisk_bilinear (B : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ) :
    (∫ p in unitDisk, B p p) = Real.pi / 4 * (B e₁ e₁ + B e₂ e₂) := by
  have he : (fun p => B p p) = (fun p : ℝ × ℝ =>
      B e₁ e₁ * p.1 ^ 2 + (B e₁ e₂ + B e₂ e₁) * (p.1 * p.2) +
        B e₂ e₂ * p.2 ^ 2) := funext (bilinear_pair_expand B)
  rw [he]
  rw [integral_add, integral_add, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_unitDisk_fst_sq, integral_unitDisk_snd_sq, integral_unitDisk_fst_mul_snd]
  · ring
  all_goals apply ContinuousOn.integrableOn_compact unitDisk_isCompact; fun_prop

lemma integral_circle_linear_three {f g h : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) (a b c : ℝ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), a * f θ + b * g θ + c * h θ) =
      a * (∫ θ in (0 : ℝ)..(2 * Real.pi), f θ) +
      b * (∫ θ in (0 : ℝ)..(2 * Real.pi), g θ) +
      c * (∫ θ in (0 : ℝ)..(2 * Real.pi), h θ) := by
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  all_goals apply Continuous.intervalIntegrable; fun_prop

lemma integral_circle_bilinear_sin_sq (B : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), B (circle θ) (circle θ) * Real.sin θ ^ 2) =
      Real.pi / 4 * (B e₁ e₁ + 3 * B e₂ e₂) := by
  have he (θ : ℝ) : B (circle θ) (circle θ) * Real.sin θ ^ 2 =
      B e₁ e₁ * (Real.sin θ ^ 2 * Real.cos θ ^ 2) +
      (B e₁ e₂ + B e₂ e₁) * (Real.sin θ ^ 3 * Real.cos θ) +
      B e₂ e₂ * Real.sin θ ^ 4 := by
    rw [bilinear_pair_expand]
    dsimp only [circle]
    ring
  simp_rw [he]
  rw [integral_circle_linear_three (by fun_prop) (by fun_prop) (by fun_prop),
    integral_circle_sin_sq_cos_sq, integral_circle_sin_cube_cos, integral_circle_sin_four]
  ring

lemma integral_circle_bilinear_cos_sq (B : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), B (circle θ) (circle θ) * Real.cos θ ^ 2) =
      Real.pi / 4 * (3 * B e₁ e₁ + B e₂ e₂) := by
  have he (θ : ℝ) : B (circle θ) (circle θ) * Real.cos θ ^ 2 =
      B e₁ e₁ * Real.cos θ ^ 4 +
      (B e₁ e₂ + B e₂ e₁) * (Real.sin θ * Real.cos θ ^ 3) +
      B e₂ e₂ * (Real.sin θ ^ 2 * Real.cos θ ^ 2) := by
    rw [bilinear_pair_expand]
    dsimp only [circle]
    ring
  simp_rw [he]
  rw [integral_circle_linear_three (by fun_prop) (by fun_prop) (by fun_prop),
    integral_circle_cos_four, integral_circle_sin_cos_cube, integral_circle_sin_sq_cos_sq]
  ring

lemma integral_circle_bilinear_sin_cos (B : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), B (circle θ) (circle θ) * (Real.sin θ * Real.cos θ)) =
      Real.pi / 4 * (B e₁ e₂ + B e₂ e₁) := by
  have he (θ : ℝ) : B (circle θ) (circle θ) * (Real.sin θ * Real.cos θ) =
      B e₁ e₁ * (Real.sin θ * Real.cos θ ^ 3) +
      (B e₁ e₂ + B e₂ e₁) * (Real.sin θ ^ 2 * Real.cos θ ^ 2) +
      B e₂ e₂ * (Real.sin θ ^ 3 * Real.cos θ) := by
    rw [bilinear_pair_expand]
    dsimp only [circle]
    ring
  simp_rw [he]
  rw [integral_circle_linear_three (by fun_prop) (by fun_prop) (by fun_prop),
    integral_circle_sin_cos_cube, integral_circle_sin_sq_cos_sq, integral_circle_sin_cube_cos]
  ring

end Submission.Obl.SphereFlow__IsoperimetricComparison__curvature_bound
