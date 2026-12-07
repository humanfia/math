import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.DiskRegularity
import Submission.Obl.SphereFlow__conformal_surface_rounding.Conformal

open Set Bundle MeasureTheory
open scoped Topology Manifold ContDiff

namespace Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations

open Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound
  (diskGram)

open Submission.Obl.SphereFlow__conformal_surface_rounding

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]

lemma diskGram_confMetric (u : M → ℝ) (F : ℝ × ℝ → M) (p v w : ℝ × ℝ) :
    diskGram (confMetric I u) F p v w =
      Real.exp (2 * u (F p)) * diskGram (I := I) RiemannianBundle.g F p v w := rfl

lemma diskAreaDensity_confMetric (u : M → ℝ) (F : ℝ × ℝ → M) (p : ℝ × ℝ) :
    Real.sqrt (diskGram (confMetric I u) F p (1, 0) (1, 0) *
      diskGram (confMetric I u) F p (0, 1) (0, 1) -
      diskGram (confMetric I u) F p (1, 0) (0, 1) ^ 2) =
    Real.exp (2 * u (F p)) * Real.sqrt
      (diskGram (I := I) RiemannianBundle.g F p (1, 0) (1, 0) *
        diskGram (I := I) RiemannianBundle.g F p (0, 1) (0, 1) -
        diskGram (I := I) RiemannianBundle.g F p (1, 0) (0, 1) ^ 2) := by
  simp only [diskGram_confMetric]
  rw [show Real.exp (2 * u (F p)) * diskGram (I := I) RiemannianBundle.g F p (1, 0) (1, 0) *
      (Real.exp (2 * u (F p)) * diskGram (I := I) RiemannianBundle.g F p (0, 1) (0, 1)) -
      (Real.exp (2 * u (F p)) * diskGram (I := I) RiemannianBundle.g F p (1, 0) (0, 1)) ^ 2 =
      Real.exp (2 * u (F p)) ^ 2 *
        (diskGram (I := I) RiemannianBundle.g F p (1, 0) (1, 0) *
          diskGram (I := I) RiemannianBundle.g F p (0, 1) (0, 1) -
          diskGram (I := I) RiemannianBundle.g F p (1, 0) (0, 1) ^ 2) by ring]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le]

lemma diskLengthDensity_confMetric (u : M → ℝ) (F : ℝ × ℝ → M) (p v : ℝ × ℝ) :
    Real.sqrt (diskGram (confMetric I u) F p v v) =
      Real.exp (u (F p)) * Real.sqrt (diskGram (I := I) RiemannianBundle.g F p v v) := by
  rw [diskGram_confMetric]
  have he : Real.exp (2 * u (F p)) = Real.exp (u (F p)) ^ 2 := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [he, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le]

lemma diskArea_confMetric (u a : M → ℝ) (F : ℝ × ℝ → M) :
    diskArea (confMetric I u) a F = diskArea (I := I) RiemannianBundle.g (u + a) F := by
  unfold diskArea
  apply setIntegral_congr_fun isCompact_diskDomain.measurableSet
  intro p hp
  dsimp only
  rw [diskAreaDensity_confMetric]
  simp only [Pi.add_apply]
  rw [mul_add, Real.exp_add]
  ring

lemma diskLength_confMetric (u a : M → ℝ) (F : ℝ × ℝ → M) :
    diskLength (confMetric I u) a F = diskLength (I := I) RiemannianBundle.g (u + a) F := by
  unfold diskLength
  apply intervalIntegral.integral_congr
  intro θ hθ
  dsimp only
  rw [diskLengthDensity_confMetric]
  simp only [Pi.add_apply]
  rw [Real.exp_add]
  ring

end Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations
