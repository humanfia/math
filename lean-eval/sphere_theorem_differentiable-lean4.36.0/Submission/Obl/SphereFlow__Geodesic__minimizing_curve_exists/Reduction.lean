import Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists.MetricExistence

open Bundle Set Filter MeasureTheory Manifold
open scoped Manifold ContDiff Topology Bundle ENNReal

namespace Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- Reduction of the frozen conclusion to smooth regularity and extension of metric segments.
The metric-segment existence and every competitor comparison are proved in this obligation. -/
theorem minimizing_curve_exists_of_regularization
    (h : RiemannianMetric (TangentSpace I : M → Type _))
    (hh : ∀ X Y : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
      ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => h.inner x (X x) (Y x)))
    (hreg : ∀ (L : ℝ) (γ : ℝ → M), 0 < L → Continuous γ →
      (∀ s ∈ Icc (0 : ℝ) L, ∀ t ∈ Icc (0 : ℝ) L,
        metricEDist h (γ s) (γ t) = ENNReal.ofReal |s - t|) →
      ∃ η : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I ∞ η ∧ EqOn η γ (Icc 0 L) ∧
        ∀ t ∈ Icc 0 L,
          h.inner (η t) (mfderiv 𝓘(ℝ, ℝ) I η t 1) (mfderiv 𝓘(ℝ, ℝ) I η t 1) = 1)
    (x y : M) (hxy : x ≠ y) :
    ∃ (L : ℝ) (γ : ℝ → M), 0 < L ∧ ContMDiff 𝓘(ℝ, ℝ) I ∞ γ ∧ γ 0 = x ∧ γ L = y ∧
      (∀ t ∈ Icc (0 : ℝ) L,
        h.inner (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t 1) (mfderiv 𝓘(ℝ, ℝ) I γ t 1) = 1) ∧
      ∀ t ∈ Icc (0 : ℝ) L, ∀ (σ : ℝ → M) (a b : ℝ), a ≤ b →
        ContMDiffOn 𝓘(ℝ, ℝ) I 1 σ (Icc a b) → σ a = x → σ b = γ t →
        t ≤ ∫ u in a..b,
          Real.sqrt (h.inner (σ u) (mfderiv 𝓘(ℝ, ℝ) I σ u 1) (mfderiv 𝓘(ℝ, ℝ) I σ u 1)) := by
  obtain ⟨L, γ, hL, hγ, h0, h1, hd⟩ := exists_continuous_minimizer h hh x y hxy
  obtain ⟨η, hη, heq, hspeed⟩ := hreg L γ hL hγ hd
  have hη0 : η 0 = x := (heq ⟨le_rfl, hL.le⟩).trans h0
  have hηL : η L = y := (heq ⟨hL.le, le_rfl⟩).trans h1
  have hminimal : ENNReal.ofReal L ≤ metricEDist h (η 0) (η L) := by
    rw [heq ⟨le_rfl, hL.le⟩, heq ⟨hL.le, le_rfl⟩,
      hd 0 ⟨le_rfl, hL.le⟩ L ⟨hL.le, le_rfl⟩]
    simp only [zero_sub, abs_neg, abs_of_pos hL, le_refl]
  refine ⟨L, η, hL, hη, hη0, hηL, hspeed, ?_⟩
  intro t ht σ a b hab hσ hσa hσb
  exact initial_arc_minimizes_of_weak h hh hη hspeed hminimal t ht σ a b hab hσ
    (hσa.trans hη0.symm) hσb

end Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
