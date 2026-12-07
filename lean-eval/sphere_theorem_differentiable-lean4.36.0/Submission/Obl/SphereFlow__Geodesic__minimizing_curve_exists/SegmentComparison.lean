import Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists.MetricExistence

open Bundle Set Filter MeasureTheory Manifold
open scoped Manifold ContDiff Topology ENNReal

namespace Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [CompactSpace M]

/-- The distance characterization of a metric segment gives both sharp lower length bounds
and arbitrarily close C1 competitors, with the precise integral in the frozen statement. -/
theorem segment_comparison_of_metricEDist
    (h : RiemannianMetric (TangentSpace I : M → Type _))
    (hh : ∀ X Y : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
      ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => h.inner x (X x) (Y x)))
    {γ : ℝ → M} {L : ℝ}
    (hd : ∀ s ∈ Icc (0 : ℝ) L, ∀ t ∈ Icc (0 : ℝ) L,
      metricEDist h (γ s) (γ t) = ENNReal.ofReal |s - t|) :
    (∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ L →
      ∀ (σ : ℝ → M) (a b : ℝ), a ≤ b → ContMDiffOn 𝓘(ℝ, ℝ) I 1 σ (Icc a b) →
      σ a = γ s → σ b = γ t →
      t - s ≤ ∫ u in a..b, Real.sqrt
        (h.inner (σ u) (mfderiv 𝓘(ℝ, ℝ) I σ u 1) (mfderiv 𝓘(ℝ, ℝ) I σ u 1))) ∧
    (∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ L → ∀ δ : ℝ, 0 < δ →
      ∃ σ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I 1 σ ∧ σ 0 = γ s ∧ σ 1 = γ t ∧
      (∫ u in (0 : ℝ)..1, Real.sqrt
        (h.inner (σ u) (mfderiv 𝓘(ℝ, ℝ) I σ u 1) (mfderiv 𝓘(ℝ, ℝ) I σ u 1))) < t - s + δ) := by
  letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨h⟩
  letI : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    continuousBundle_of_weak h hh
  have hin (x : M) (v w : TangentSpace I x) : inner ℝ v w = h.inner x v w := rfl
  have hd' (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ L) :
      riemannianEDist I (γ s) (γ t) = ENNReal.ofReal (t - s) := by
    change metricEDist h (γ s) (γ t) = _
    rw [hd s ⟨hs, hst.trans ht⟩ t ⟨hs.trans hst, ht⟩,
      abs_of_nonpos (sub_nonpos.mpr hst), neg_sub]
  constructor
  · intro s t hs hst ht σ a b hab hσ hσa hσb
    have hcomp := riemannianEDist_toReal_le_integral hab hσ
    rw [hσa, hσb, hd' s t hs hst ht, ENNReal.toReal_ofReal (sub_nonneg.mpr hst)] at hcomp
    simpa only [norm_eq_sqrt_real_inner, hin] using hcomp
  · intro s t hs hst ht δ hδ
    have hpos : 0 < t - s + δ := add_pos_of_nonneg_of_pos (sub_nonneg.mpr hst) hδ
    have hbound : riemannianEDist I (γ s) (γ t) < ENNReal.ofReal (t - s + δ) := by
      rw [hd' s t hs hst ht]
      exact (ENNReal.ofReal_lt_ofReal_iff hpos).mpr (lt_add_of_pos_right _ hδ)
    obtain ⟨σ, hσ0, hσ1, hσ, hlen, _⟩ :=
      exists_lt_locally_constant_of_riemannianEDist_lt hbound (a := 0) (b := 1) zero_lt_one
    refine ⟨σ, hσ, hσ0, hσ1, ?_⟩
    rw [pathELength_eq_ofReal_integral zero_le_one hσ.contMDiffOn] at hlen
    have hlt := (ENNReal.ofReal_lt_ofReal_iff hpos).mp hlen
    simpa only [norm_eq_sqrt_real_inner, hin] using hlt

end Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
