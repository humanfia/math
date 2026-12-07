import Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists.Midpoint

open Bundle Set Filter MeasureTheory Manifold
open scoped Manifold ContDiff Topology ENNReal

namespace Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]
  [IsRiemannianManifold I M]

/-- Each point of a C1 curve is within its total length of its initial point. -/
theorem dist_initial_le_total_length {σ : ℝ → M} {a b : ℝ} (hab : a ≤ b)
    (hσ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 σ (Icc a b)) {t : ℝ} (ht : t ∈ Icc a b) :
    dist (σ a) (σ t) ≤ ∫ u in a..b, ‖mfderiv 𝓘(ℝ, ℝ) I σ u 1‖ := by
  have hi : IntervalIntegrable (fun u => ‖mfderiv 𝓘(ℝ, ℝ) I σ u 1‖) volume a b := by
    apply IntegrableOn.intervalIntegrable
    simpa only [uIcc_of_le hab] using integrableOn_norm_mfderiv hab hσ
  exact (dist_le_integral_norm_mfderiv ht.1
    (hσ.mono (Icc_subset_Icc le_rfl ht.2))).trans
    (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
      (Filter.Eventually.of_forall (fun _ => norm_nonneg _)) hi)

/-- The Riemannian distance admits arbitrarily close globally C1 competitors. -/
theorem exists_short_competitor (x y : M) {δ : ℝ} (hδ : 0 < δ) :
    ∃ σ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I 1 σ ∧ σ 0 = x ∧ σ 1 = y ∧
      (∫ u in (0 : ℝ)..1, ‖mfderiv 𝓘(ℝ, ℝ) I σ u 1‖) < dist x y + δ := by
  have hpos : 0 < dist x y + δ := add_pos_of_nonneg_of_pos dist_nonneg hδ
  have hbound : riemannianEDist I x y < ENNReal.ofReal (dist x y + δ) := by
    rw [← IsRiemannianManifold.out, edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff hpos).mpr (lt_add_of_pos_right _ hδ)
  obtain ⟨σ, hσ0, hσ1, hσ, hlen, _⟩ :=
    exists_lt_locally_constant_of_riemannianEDist_lt hbound (a := 0) (b := 1) zero_lt_one
  refine ⟨σ, hσ, hσ0, hσ1, ?_⟩
  rw [pathELength_eq_ofReal_integral zero_le_one hσ.contMDiffOn] at hlen
  exact (ENNReal.ofReal_lt_ofReal_iff hpos).mp hlen

/-- A length bound together with a nearby initial point confines the entire competitor. -/
theorem short_competitor_in_ball {σ : ℝ → M} {a b R : ℝ} {p : M} (hab : a ≤ b)
    (hσ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 σ (Icc a b))
    (hsmall : (∫ u in a..b, ‖mfderiv 𝓘(ℝ, ℝ) I σ u 1‖) + dist (σ a) p < R) :
    MapsTo σ (Icc a b) (Metric.ball p R) := by
  intro t ht
  change dist (σ t) p < R
  have hdist := dist_initial_le_total_length hab hσ ht
  have htriangle := dist_triangle (σ t) (σ a) p
  rw [dist_comm (σ t) (σ a)] at htriangle
  linarith

end Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
