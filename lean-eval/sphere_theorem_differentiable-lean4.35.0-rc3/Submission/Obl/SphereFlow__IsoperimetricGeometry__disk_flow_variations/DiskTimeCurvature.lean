import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.TimeSlices

open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff

namespace Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations

open Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound
  (diskGram)

lemma integral_flow_decomposition {V : Type*} [MeasurableSpace V] (μ : Measure V)
    {a v : V → ℝ} (ha : Integrable a μ) (hva : Integrable (fun x => v x * a x) μ)
    (c k : ℝ) :
    (∫ x, c * v x * a x ∂μ) = c * k * (∫ x, a x ∂μ) -
      c * (∫ x, (k - v x) * a x ∂μ) := by
  have hk : (∫ x, (k - v x) * a x ∂μ) = k * (∫ x, a x ∂μ) - ∫ x, v x * a x ∂μ := by
    simp_rw [sub_mul]
    rw [integral_sub (ha.const_mul k) hva, integral_const_mul]
  rw [hk]
  have hc : (∫ x, c * v x * a x ∂μ) = c * ∫ x, v x * a x ∂μ := by
    simp_rw [mul_assoc]
    exact integral_const_mul c _
  rw [hc]
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
  (hg : ContMDiff I (I.prod (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ∞
    (fun x : M => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x)))

include hg

/-- Fixed-disk area evolution written using `k - d_t w`, the curvature along the flow. -/
theorem hasDerivAt_diskArea_time_curvature {U : Set (ℝ × M)} (hU : IsOpen U)
    {w : ℝ → M → ℝ}
    (hw : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (fun p : ℝ × M => w p.1 p.2) U)
    {a b t : ℝ} (hAB : Icc a b ×ˢ (univ : Set M) ⊆ U) (ht : t ∈ Ioo a b)
    {F : ℝ × ℝ → M} (hF : IsEmbeddedDisk I F) (k : ℝ) :
    HasDerivAt (fun r => diskArea g (w r) F)
      (2 * k * diskArea g (w t) F - 2 *
        ∫ p in {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1},
          (k - deriv (fun r => w r (F p)) t) * Real.exp (2 * w t (F p)) * Real.sqrt
            (diskGram g F p (1, 0) (1, 0) * diskGram g F p (0, 1) (0, 1) -
              diskGram g F p (1, 0) (0, 1) ^ 2)) t := by
  have hwt := contMDiffOn_time_deriv hU hw
  have htx (x : M) : (t, x) ∈ U := hAB ⟨⟨ht.1.le, ht.2.le⟩, mem_univ x⟩
  have hu := (contMDiff_time_slice hw htx).continuous
  have hv := (contMDiff_time_deriv_slice hU hw htx).continuous
  have hraw := hasDerivAt_diskArea g hg ht hF (hw.continuousOn.mono hAB)
    (hwt.continuousOn.mono hAB)
    (fun s hs x => hasDerivAt_time_slice hU hw (hAB ⟨⟨hs.1.le, hs.2.le⟩, mem_univ x⟩))
  have hFc : ContinuousOn F {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1} :=
    hF.1.continuousOn.mono (fun p hp => lt_of_le_of_lt hp (show (1 : ℝ) < 2 by norm_num))
  have harea := continuousOn_diskArea_integrand g hg hF hu
  have hweighted := ((hv.comp_continuousOn hFc).mul harea).integrableOn_compact (μ := volume) isCompact_diskDomain
  have he := integral_flow_decomposition
    (volume.restrict {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1})
    (harea.integrableOn_compact (μ := volume) isCompact_diskDomain) hweighted 2 k
  have he' : (∫ p in {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1},
      2 * deriv (fun r => w r (F p)) t * Real.exp (2 * w t (F p)) * Real.sqrt
        (diskGram g F p (1, 0) (1, 0) * diskGram g F p (0, 1) (0, 1) -
          diskGram g F p (1, 0) (0, 1) ^ 2)) =
      2 * k * diskArea g (w t) F - 2 *
        ∫ p in {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1},
          (k - deriv (fun r => w r (F p)) t) * Real.exp (2 * w t (F p)) * Real.sqrt
            (diskGram g F p (1, 0) (1, 0) * diskGram g F p (0, 1) (0, 1) -
              diskGram g F p (1, 0) (0, 1) ^ 2) := by
    simpa only [diskArea, mul_assoc, Function.comp_apply] using he
  exact he' ▸ hraw

/-- Fixed-disk boundary-length evolution written using the flow curvature. -/
theorem hasDerivAt_diskLength_time_curvature {U : Set (ℝ × M)} (hU : IsOpen U)
    {w : ℝ → M → ℝ}
    (hw : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (fun p : ℝ × M => w p.1 p.2) U)
    {a b t : ℝ} (hAB : Icc a b ×ˢ (univ : Set M) ⊆ U) (ht : t ∈ Ioo a b)
    {F : ℝ × ℝ → M} (hF : IsEmbeddedDisk I F) (k : ℝ) :
    HasDerivAt (fun r => diskLength g (w r) F)
      (k * diskLength g (w t) F -
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (k - deriv (fun r => w r (F (Real.cos θ, Real.sin θ))) t) *
          Real.exp (w t (F (Real.cos θ, Real.sin θ))) * Real.sqrt
            (diskGram g F (Real.cos θ, Real.sin θ)
              (-Real.sin θ, Real.cos θ) (-Real.sin θ, Real.cos θ))) t := by
  have hwt := contMDiffOn_time_deriv hU hw
  have htx (x : M) : (t, x) ∈ U := hAB ⟨⟨ht.1.le, ht.2.le⟩, mem_univ x⟩
  have hu := (contMDiff_time_slice hw htx).continuous
  have hv := (contMDiff_time_deriv_slice hU hw htx).continuous
  have hraw := hasDerivAt_diskLength g hg ht hF (hw.continuousOn.mono hAB)
    (hwt.continuousOn.mono hAB)
    (fun s hs x => hasDerivAt_time_slice hU hw (hAB ⟨⟨hs.1.le, hs.2.le⟩, mem_univ x⟩))
  have hFc : Continuous (fun θ => F (Real.cos θ, Real.sin θ)) :=
    hF.1.continuousOn.comp_continuous (Real.continuous_cos.prodMk Real.continuous_sin)
      (fun θ => by
        change Real.cos θ ^ 2 + Real.sin θ ^ 2 < 2
        nlinarith [Real.cos_sq_add_sin_sq θ])
  let q : ℝ → ℝ := fun θ => Real.exp (w t (F (Real.cos θ, Real.sin θ))) * Real.sqrt
    (diskGram g F (Real.cos θ, Real.sin θ) (-Real.sin θ, Real.cos θ) (-Real.sin θ, Real.cos θ))
  let v : ℝ → ℝ := fun θ => deriv (fun r => w r (F (Real.cos θ, Real.sin θ))) t
  have hq : Continuous q := continuous_diskLength_integrand g hg hF hu
  have hvq : Continuous (fun θ => v θ * q θ) := (hv.comp hFc).mul hq
  have he : (∫ θ in (0 : ℝ)..(2 * Real.pi), (k - v θ) * q θ) =
      k * (∫ θ in (0 : ℝ)..(2 * Real.pi), q θ) -
        ∫ θ in (0 : ℝ)..(2 * Real.pi), v θ * q θ := by
    simp_rw [sub_mul]
    rw [intervalIntegral.integral_sub ((hq.intervalIntegrable _ _).const_mul k)
      (hvq.intervalIntegrable _ _), intervalIntegral.integral_const_mul]
  have he' : (∫ θ in (0 : ℝ)..(2 * Real.pi), v θ * q θ) =
      k * (∫ θ in (0 : ℝ)..(2 * Real.pi), q θ) -
        ∫ θ in (0 : ℝ)..(2 * Real.pi), (k - v θ) * q θ := by linarith only [he]
  simp only [q, v, mul_assoc] at he'
  simpa only [diskLength, mul_assoc, he'] using hraw

end Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations
