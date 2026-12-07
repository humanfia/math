import Submission.Lib.MonopoleVortices

namespace Submission.Obl.Weinstein__vortexDiskCompactness

open Real Set MeasureTheory Metric Filter
open scoped Topology

/-- Angular mean over one full turn. -/
noncomputable def angularMean (f : ℝ → ℝ) : ℝ := (∫ t in 0..2 * π, f t) / (2 * π)

theorem angularMean_const (k : ℝ) : angularMean (fun _ ↦ k) = k := by
  simp [angularMean, mul_div_cancel_left₀, Real.pi_ne_zero]

theorem angularMean_mono {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ t, f t ≤ g t) : angularMean f ≤ angularMean g :=
  div_le_div_of_nonneg_right (intervalIntegral.integral_mono_on Real.two_pi_pos.le
    (hf.intervalIntegrable ..) (hg.intervalIntegrable ..) (fun x _ ↦ h x)) Real.two_pi_pos.le

theorem angularMean_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    angularMean (fun t ↦ f t + g t) = angularMean f + angularMean g := by
  simp only [angularMean, intervalIntegral.integral_add (hf.intervalIntegrable ..)
    (hg.intervalIntegrable ..), add_div]

theorem angularMean_mul (k : ℝ) (f : ℝ → ℝ) :
    angularMean (fun t ↦ k * f t) = k * angularMean f := by
  simp only [angularMean, intervalIntegral.integral_const_mul, mul_div_assoc]

/-- Integrate a radial derivative estimate for circular averages. This form only
requires joint continuity of the derivative on the closed rectangle. -/
theorem angularMean_comparison {F D : ℝ → ℝ → ℝ} {a b : ℝ} {B : ℝ → ℝ} (hab : a ≤ b)
    (hFa : Continuous (F a)) (hFb : Continuous (F b))
    (hc : ContinuousOn D.uncurry (Icc a b ×ˢ univ))
    (hd : ∀ r ∈ Icc a b, ∀ t, HasDerivAt (F · t) (D r t) r)
    (hB : IntervalIntegrable B volume a b) (hle : ∀ r ∈ Icc a b, angularMean (D r) ≤ B r) :
    angularMean (F b) - angularMean (F a) ≤ ∫ r in a..b, B r := by
  have hint : Integrable D.uncurry
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc 0 (2*π)))) := by
    rw [Measure.prod_restrict]
    exact (ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      (hc.mono (prod_mono_right (subset_univ (Icc 0 (2*π)))))).mono_set
        (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hD (t : ℝ) : IntervalIntegrable (D · t) volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc hab (hc.comp (by fun_prop)
      (fun r hr ↦ show (r,t) ∈ Icc a b ×ˢ univ from ⟨hr, trivial⟩))
  have hswap : (∫ r in a..b, ∫ t in 0..2*π, D r t) =
      ∫ t in 0..2*π, ∫ r in a..b, D r t := by
    simp_rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le Real.two_pi_pos.le]
    exact integral_integral_swap hint
  have hv : (∫ r in a..b, angularMean (D r)) = angularMean (F b) - angularMean (F a) := by
    simp only [angularMean, intervalIntegral.integral_div, hswap, ← sub_div,
      ← intervalIntegral.integral_sub (hFb.intervalIntegrable ..) (hFa.intervalIntegrable ..)]
    congr 1
    apply intervalIntegral.integral_congr
    intro t _
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r hr ↦ hd r (uIcc_of_le hab ▸ hr) t) (hD t)
  rw [← hv]
  apply intervalIntegral.integral_mono_on hab _ hB hle
  apply IntervalIntegrable.div_const
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  simp_rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
  exact hint.integral_prod_left

end Submission.Obl.Weinstein__vortexDiskCompactness
