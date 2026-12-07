import Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay.MetricRescale

open Bundle Set
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The pointwise sectional defect under a constant change of metric.
Rescaling the orthonormal vectors by `sqrt a` uses only multilinearity. -/
theorem sectional_defect_scale
    (g : RiemannianMetric (TangentSpace I : M → Type _))
    {a : ℝ} (ha : 0 < a) (x : M)
    (R : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x) (b k ε : ℝ)
    (h : ∀ u v : TangentSpace I x,
      g.inner x u u = 1 → g.inner x v v = 1 → g.inner x u v = 0 →
      |b * g.inner x (R u v v) u - k| ≤ ε)
    (X Y : TangentSpace I x)
    (hXX : (constantScaleMetric g a ha).inner x X X = 1)
    (hYY : (constantScaleMetric g a ha).inner x Y Y = 1)
    (hXY : (constantScaleMetric g a ha).inner x X Y = 0) :
    |(b * a) * (constantScaleMetric g a ha).inner x (R X Y Y) X - k| ≤ ε := by
  have hs : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha.le
  have hq (u v : TangentSpace I x) :
      g.inner x (Real.sqrt a • u) (Real.sqrt a • v) = a * g.inner x u v := by
    simp only [map_smul, smul_apply, smul_eq_mul]
    rw [← mul_assoc, hs]
  have hX' : g.inner x (Real.sqrt a • X) (Real.sqrt a • X) = 1 := by
    rw [hq]
    exact hXX
  have hY' : g.inner x (Real.sqrt a • Y) (Real.sqrt a • Y) = 1 := by
    rw [hq]
    exact hYY
  have hXY' : g.inner x (Real.sqrt a • X) (Real.sqrt a • Y) = 0 := by
    rw [hq]
    exact hXY
  have hh := h (Real.sqrt a • X) (Real.sqrt a • Y) hX' hY' hXY'
  have hR : g.inner x
      (R (Real.sqrt a • X) (Real.sqrt a • Y) (Real.sqrt a • Y))
      (Real.sqrt a • X) = a * a * g.inner x (R X Y Y) X := by
    have hRlin : R (Real.sqrt a • X) (Real.sqrt a • Y) (Real.sqrt a • Y) =
        (Real.sqrt a * Real.sqrt a * Real.sqrt a) • R X Y Y := by
      simp only [map_smul, LinearMap.smul_apply, smul_smul, mul_assoc]
    rw [hRlin]
    simp only [map_smul, smul_apply, smul_eq_mul]
    calc
      _ = (Real.sqrt a * Real.sqrt a) * (Real.sqrt a * Real.sqrt a) *
          g.inner x (R X Y Y) X := by ring
      _ = _ := by rw [hs]
  rw [hR] at hh
  change |(b * a) * (a * g.inner x (R X Y Y) X) - k| ≤ ε
  simpa only [mul_assoc] using hh

/-- Polynomial curvature decay for a finite-time family yields exponential
sectional decay for its normalized family. -/
theorem extinctionMetric_sectional_decay {T : ℝ} (hT : 0 < T)
    (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
    (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E)
    (k C δ : ℝ)
    (hK : ∀ s ∈ Ico 0 T, ∀ x : M, ∀ u v : TangentSpace I x,
      (g s).inner x u u = 1 → (g s).inner x v v = 1 → (g s).inner x u v = 0 →
      |(T - s) * (g s).inner x (R s x u v v) u - k| ≤ C * (T - s) ^ δ)
    {t : ℝ} (ht : 0 ≤ t) (x : M) (u v : TangentSpace I x)
    (hu : (extinctionMetric T g t).inner x u u = 1)
    (hv : (extinctionMetric T g t).inner x v v = 1)
    (huv : (extinctionMetric T g t).inner x u v = 0) :
    |(extinctionMetric T g t).inner x (R (extinctionTime T t) x u v v) u - k / T| ≤
      (C * T ^ δ / T) * Real.exp (-(δ / T) * t) := by
  have hh := sectional_defect_scale (g (extinctionTime T t)) (extinctionScale_pos T t)
    x (R (extinctionTime T t) x) (T - extinctionTime T t) k
    (C * (T - extinctionTime T t) ^ δ) (hK _ (extinctionTime_mem hT ht) x) u v hu hv huv
  have hcancel : (T - extinctionTime T t) * extinctionScale T t = T := by
    rw [mul_comm, extinctionScale_remaining]
  rw [hcancel] at hh
  calc
    |(extinctionMetric T g t).inner x (R (extinctionTime T t) x u v v) u - k / T| =
        |(T * (extinctionMetric T g t).inner x (R (extinctionTime T t) x u v v) u - k) / T| := by
      congr 1
      field_simp
    _ = |T * (extinctionMetric T g t).inner x (R (extinctionTime T t) x u v v) u - k| / T := by
      rw [abs_div, abs_of_pos hT]
    _ ≤ (C * (T - extinctionTime T t) ^ δ) / T :=
      div_le_div_of_nonneg_right hh hT.le
    _ = _ := by rw [extinction_remaining_rpow hT]; ring

end Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay
