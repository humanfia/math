import Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists.Length

open Bundle Set Filter MeasureTheory Manifold
open scoped Manifold ContDiff Topology Bundle ENNReal

namespace Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]
  [IsRiemannianManifold I M]

omit [IsRiemannianManifold I M] in
/-- Speed is continuous along a globally C1 curve. -/
theorem continuous_norm_mfderiv {σ : ℝ → M} (hσ : ContMDiff 𝓘(ℝ, ℝ) I 1 σ) :
    Continuous (fun t => ‖mfderiv 𝓘(ℝ, ℝ) I σ t 1‖) := by
  have hi : Continuous (fun t : ℝ => TotalSpace.mk' ℝ t (1 : TangentSpace 𝓘(ℝ, ℝ) t)) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm.continuous.comp
      (continuous_id.prodMk continuous_const)
  have hv : Continuous (fun t => TotalSpace.mk' E (σ t) (mfderiv 𝓘(ℝ, ℝ) I σ t 1)) :=
    (hσ.continuous_tangentMap le_rfl).comp hi
  simpa only [norm_eq_sqrt_real_inner] using (hv.inner_bundle hv).sqrt

/-- Distance is bounded by the real length of every C1 competitor. -/
theorem dist_le_integral_norm_mfderiv {σ : ℝ → M} {a b : ℝ}
    (hab : a ≤ b) (hσ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 σ (Icc a b)) :
    dist (σ a) (σ b) ≤ ∫ t in a..b, ‖mfderiv 𝓘(ℝ, ℝ) I σ t 1‖ := by
  simpa only [← IsRiemannianManifold.out, edist_dist,
    ENNReal.toReal_ofReal dist_nonneg] using riemannianEDist_toReal_le_integral hab hσ

include I

/-- A nearly shortest C1 curve can be cut after any prescribed amount of length. -/
theorem exists_approximate_split (x y : M) {r ε : ℝ}
    (hr : 0 ≤ r) (hrd : r ≤ dist x y) (hε : 0 < ε) :
    ∃ z : M, dist x z ≤ r ∧ dist z y < dist x y - r + ε := by
  have hbound : riemannianEDist I x y < ENNReal.ofReal (dist x y + ε) := by
    rw [← IsRiemannianManifold.out, edist_dist]
    apply ENNReal.ofReal_lt_ofReal_iff (by linarith [dist_nonneg (x := x) (y := y)]) |>.mpr
    linarith
  obtain ⟨σ, hσ0, hσ1, hσ, hlen, -⟩ :=
    exists_lt_locally_constant_of_riemannianEDist_lt hbound (a := 0) (b := 1) zero_lt_one
  let v : ℝ → ℝ := fun t => ‖mfderiv 𝓘(ℝ, ℝ) I σ t 1‖
  have hv : Continuous v := continuous_norm_mfderiv hσ
  let ℓ : ℝ := ∫ t in (0 : ℝ)..1, v t
  have hdℓ : dist x y ≤ ℓ := by
    simpa [ℓ, v, hσ0, hσ1] using dist_le_integral_norm_mfderiv zero_le_one hσ.contMDiffOn
  have hℓ : ℓ < dist x y + ε := by
    rw [pathELength_eq_ofReal_integral zero_le_one hσ.contMDiffOn] at hlen
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [dist_nonneg (x := x) (y := y)])).mp hlen
  have hF : Continuous (fun s => ∫ t in (0 : ℝ)..s, v t) :=
    intervalIntegral.continuous_primitive (fun _ _ => hv.intervalIntegrable _ _) 0
  have hrange : r ∈ Icc (∫ t in (0 : ℝ)..0, v t) (∫ t in (0 : ℝ)..1, v t) := by
    simpa only [intervalIntegral.integral_same, mem_Icc] using ⟨hr, hrd.trans hdℓ⟩
  obtain ⟨t, ht, hcut⟩ := intermediate_value_Icc zero_le_one hF.continuousOn hrange
  change (∫ u in (0 : ℝ)..t, v u) = r at hcut
  refine ⟨σ t, ?_, ?_⟩
  · have h := dist_le_integral_norm_mfderiv ht.1 hσ.contMDiffOn
    change dist (σ 0) (σ t) ≤ ∫ u in (0 : ℝ)..t, v u at h
    rw [hσ0, hcut] at h
    exact h
  · have h := dist_le_integral_norm_mfderiv ht.2 hσ.contMDiffOn
    rw [hσ1] at h
    have hadd : (∫ u in (0 : ℝ)..t, v u) + (∫ u in t..1, v u) = ℓ :=
      intervalIntegral.integral_add_adjacent_intervals (hv.intervalIntegrable _ _) (hv.intervalIntegrable _ _)
    change dist (σ t) y ≤ ∫ u in t..1, v u at h
    linarith

/-- In a compact Riemannian manifold, distance can be split in any prescribed proportion. -/
theorem exists_exact_split [CompactSpace M] (x y : M) {r : ℝ}
    (hr : 0 ≤ r) (hrd : r ≤ dist x y) :
    ∃ z : M, dist x z = r ∧ dist z y = dist x y - r := by
  obtain ⟨z, hz, hmin⟩ := (Metric.isClosed_closedBall (x := x) (ε := r)).isCompact.exists_isMinOn
    ⟨x, Metric.mem_closedBall_self hr⟩ (continuous_id.dist continuous_const).continuousOn
  have hzx : dist x z ≤ r := by simpa [dist_comm] using hz
  have hzy : dist z y ≤ dist x y - r := by
    by_contra h
    have hε : 0 < dist z y - (dist x y - r) := by linarith
    obtain ⟨w, hwx, hwy⟩ := exists_approximate_split (I := I) x y hr hrd hε
    have hw : w ∈ Metric.closedBall x r := by simpa [dist_comm] using hwx
    have hm : dist z y ≤ dist w y := hmin hw
    linarith
  have htriangle := dist_triangle x z y
  exact ⟨z, by linarith, by linarith⟩

/-- Compact Riemannian manifolds have exact metric midpoints. -/
theorem exists_metric_midpoint [CompactSpace M] (x y : M) :
    ∃ z : M, dist x z = dist x y / 2 ∧ dist z y = dist x y / 2 := by
  obtain ⟨z, hz, hz'⟩ := exists_exact_split (I := I) x y
    (r := dist x y / 2) (by positivity) (by linarith [dist_nonneg (x := x) (y := y)])
  exact ⟨z, hz, by linarith⟩

end Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
