import Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists.Length
import Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists.Metric
import Submission.Obl.SphereFlow__metric_regularity

open Bundle Set Filter MeasureTheory Manifold
open scoped Manifold ContDiff Topology Bundle ENNReal

namespace Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The Riemannian extended distance for the metric supplied explicitly in the frozen statement. -/
noncomputable def metricEDist (h : RiemannianMetric (TangentSpace I : M → Type _))
    (x y : M) : ℝ≥0∞ :=
  letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨h⟩
  riemannianEDist I x y

/-- Speed, expressed directly in terms of the supplied metric. -/
noncomputable def speed (h : RiemannianMetric (TangentSpace I : M → Type _))
    (σ : ℝ → M) (t : ℝ) : ℝ :=
  Real.sqrt (h.inner (σ t) (mfderiv 𝓘(ℝ, ℝ) I σ t 1) (mfderiv 𝓘(ℝ, ℝ) I σ t 1))

variable [FiniteDimensional ℝ E] [CompleteSpace E]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [CompactSpace M]

/-- The weak metric smoothness assumption gives a continuous Riemannian bundle. -/
theorem continuousBundle_of_weak
    (h : RiemannianMetric (TangentSpace I : M → Type _))
    (hh : ∀ X Y : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
      ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => h.inner x (X x) (Y x))) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨h⟩
    IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) := by
  letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨h⟩
  exact ⟨h.inner, (Submission.SphereFlow.metric_regularity h hh).continuous,
    fun _ _ _ => rfl⟩

/-- In the frozen competitor class, the metric speed really is integrable. -/
theorem integrableOn_speed_of_weak
    (h : RiemannianMetric (TangentSpace I : M → Type _))
    (hh : ∀ X Y : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
      ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => h.inner x (X x) (Y x)))
    {σ : ℝ → M} {a b : ℝ} (hab : a ≤ b)
    (hσ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 σ (Icc a b)) :
    IntegrableOn (speed h σ) (Icc a b) := by
  letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨h⟩
  letI : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    continuousBundle_of_weak h hh
  have hin (x : M) (v w : TangentSpace I x) : inner ℝ v w = h.inner x v w := rfl
  unfold speed
  simpa only [norm_eq_sqrt_real_inner, hin] using integrableOn_norm_mfderiv hab hσ

/-- The final initial-arc comparison follows from endpoint-distance minimality. -/
theorem initial_arc_minimizes_of_weak
    (h : RiemannianMetric (TangentSpace I : M → Type _))
    (hh : ∀ X Y : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
      ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => h.inner x (X x) (Y x)))
    {γ : ℝ → M} {L : ℝ} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (hspeed : ∀ t ∈ Icc 0 L,
      h.inner (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t 1) (mfderiv 𝓘(ℝ, ℝ) I γ t 1) = 1)
    (hminimal : ENNReal.ofReal L ≤ metricEDist h (γ 0) (γ L)) :
    ∀ t ∈ Icc 0 L, ∀ (σ : ℝ → M) (a b : ℝ), a ≤ b →
      ContMDiffOn 𝓘(ℝ, ℝ) I 1 σ (Icc a b) → σ a = γ 0 → σ b = γ t →
      t ≤ ∫ u in a..b,
        Real.sqrt (h.inner (σ u) (mfderiv 𝓘(ℝ, ℝ) I σ u 1)
          (mfderiv 𝓘(ℝ, ℝ) I σ u 1)) := by
  letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨h⟩
  letI : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    continuousBundle_of_weak h hh
  have hv : ∀ t ∈ Icc 0 L, ‖mfderiv 𝓘(ℝ, ℝ) I γ t 1‖ = 1 := by
    intro t ht
    rw [norm_eq_sqrt_real_inner]
    change Real.sqrt (h.inner (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t 1)
      (mfderiv 𝓘(ℝ, ℝ) I γ t 1)) = 1
    rw [hspeed t ht, Real.sqrt_one]
  have hin (x : M) (v w : TangentSpace I x) : inner ℝ v w = h.inner x v w := rfl
  simpa only [norm_eq_sqrt_real_inner, hin] using
    initial_arc_minimizes (hγ.of_le (by simp)) hv hminimal

end Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
