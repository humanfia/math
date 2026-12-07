-- Adapted from this LOT tree, o008/x0024 at ccf3df7, Submission/Obl/Weinstein__fixedDegreeCriticalFamily/ScaledRows.lean.
import Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Evolution.HeatScale

namespace Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Evolution.ScaledRows

open HeatDuhamel ParametrixTrace HeatScale Real Set MeasureTheory Filter
open scoped Interval Topology

noncomputable section

universe w

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Endpoint trace comparison at the frozen Gaussian width, uniform in the
curvature scale. The two residual hypotheses use the physical operator and
squared Hilbert–Schmidt estimates at their native spatial width. -/
theorem trace_bound (U A D L : ℝ) (hU : 0 ≤ U) (hA : 0 ≤ A) (hD : 0 ≤ D) (hL : 0 < L) :
    ∃ C ≥ (0:ℝ), ∀ (ι : Type w) (r : ℝ), 1 ≤ r → ∀ (e : ι → ℝ) (B : H →L[ℝ] H) (u R : ι → ℝ → H),
      ‖B‖ ≤ U*r →
      Summable (fun i => exp (-((e i/width r)^2)/4)) →
      (∑' i, exp (-((e i/width r)^2)/4)) ≤ A*r^(9/5:ℝ) →
      (∀ i, ContinuousOn (u i) (Icc 0 (time r))) →
      (∀ i s, s ∈ Ioo 0 (time r) → HasDerivAt (u i) (R i s - (e i)^2 • u i s) s) →
      (∀ i, ContinuousOn (R i) (Ioc 0 (time r))) →
      (∀ i, ‖u i 0‖ ≤ 1) →
      (∀ s ∈ Ioc 0 (time r), ∀ i, ‖R i s‖ ≤ D*envelope r s) →
      (∀ s ∈ Ioc 0 (time r), ∀ S : Finset ι,
        ∑ i ∈ S, ‖R i s‖^2 ≤ (D*envelope r s)^2*((L*sqrt s)^3)⁻¹) →
      let q := fun i => exp (-((e i/width r)^2))*inner ℝ (u i 0) (B (u i 0)) -
        inner ℝ (u i (time r)) (B (u i (time r)))
      (∀ S : Finset ι, ∑ i ∈ S, ‖u i (time r) - exp (-time r*(e i)^2) • u i 0‖^2 ≤ C*r^(6/5:ℝ)) ∧
      Summable (fun i => ‖q i‖) ∧ (width r)⁻¹*(∑' i, ‖q i‖) ≤ C*r^(19/10:ℝ) := by
  let N := max A (8/L^3)
  have hN : 0 ≤ N := hA.trans (le_max_left ..)
  let J := 6*D
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  let C₁ := sqrt 2*3*U*N*J*(1+J)*2
  let C₂ := N*(2*sqrt 2)*J^2
  have hC₁ : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  refine ⟨max C₁ C₂,hC₁.trans (le_max_left ..),?_⟩
  intro ι r hr e B u R hB hs hg hc hd hR hinit hop hHS
  have hrp := zero_lt_one.trans_le hr
  let t := time r
  have ht : 0 < t := time_pos hrp
  let K := sqrt (N*dimension t)
  have hdim : 0 ≤ dimension t := by dsimp only [dimension]; positivity
  have hK : 0 ≤ K := sqrt_nonneg _
  have hK₂ : K^2 = N*dimension t := sq_sqrt (mul_nonneg hN hdim)
  let f (s : ℝ) := D*envelope r s
  have hfi : IntegrableOn f (Ioc 0 t) := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mp
    ((envelope_integrable r t).const_mul D)
  have hf₀ (s : ℝ) (hs : s ∈ Ioc 0 t) : 0 ≤ f s := by
    have hp := hs.1
    dsimp only [f,envelope]
    positivity
  have hI (i : ι) : IntegrableOn (fun s => weight t s (e i) • R i s) (Ioc 0 t) := by
    have hw : Continuous (fun s => weight t s (e i)) := continuous_iff_continuousAt.mpr
      (fun s => (weight_deriv t s (e i)).continuousAt)
    apply hfi.mono' ((hw.continuousOn.smul (hR i)).aestronglyMeasurable measurableSet_Ioc)
    apply ae_restrict_of_forall_mem measurableSet_Ioc
    intro s hst
    change ‖weight t s (e i) • R i s‖ ≤ f s
    rw [norm_smul,Real.norm_of_nonneg (show 0 ≤ weight t s (e i) from exp_nonneg _)]
    have hle : weight t s (e i) ≤ 1 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hst.2) (sq_nonneg _))
    exact (mul_le_of_le_one_left (norm_nonneg _) hle).trans (hop s hst i)
  have hcount (S : Finset ι) : ∑ i ∈ S, exp (-t*(e i)^2) ≤ K^2 := by
    rw [hK₂]
    exact (heat_bound e hrp hA hs hg S).trans (mul_le_mul_of_nonneg_right (le_max_left ..) hdim)
  have hlate (s : ℝ) (hst : s ∈ Ioc (t/2) t) (S : Finset ι) :
      ∑ i ∈ S, ‖R i s‖^2 ≤ (K*f s)^2 := by
    have hss := hHS s ⟨(half_pos ht).trans hst.1,hst.2⟩ S
    have hscale := (late_width ht hst.1.le hL).trans (mul_le_mul_of_nonneg_right (le_max_right A _) hdim)
    rw [mul_pow,hK₂,mul_comm (N*dimension t)]
    exact hss.trans (mul_le_mul_of_nonneg_left hscale (sq_nonneg _))
  have hearly (s : ℝ) (hst : s ∈ Ioc 0 (t/2)) := hop s ⟨hst.1,hst.2.trans (half_le_self ht.le)⟩
  obtain ⟨hq,hq'⟩ := comparison B e u R ht.le hK f hfi hf₀ hc hd hI hinit hcount hearly hlate
  have he (x : ℝ) : -(2*t)*x^2 = -((x/width r)^2) := by dsimp only [t,time]; rw [div_pow]; ring
  simp only [he] at hq hq'
  have ha₀ : 0 ≤ ∫ s in (0:ℝ)..t, f s := by
    rw [intervalIntegral.integral_of_le ht.le]
    exact integral_nonneg_of_ae (ae_restrict_of_forall_mem measurableSet_Ioc hf₀)
  have ha : (∫ s in (0:ℝ)..t, f s) ≤ J*r^(-(3/10):ℝ) := by
    rw [show (∫ s in (0:ℝ)..t, f s) = D*(∫ s in (0:ℝ)..t, envelope r s) from intervalIntegral.integral_const_mul ..]
    exact (mul_le_mul_of_nonneg_left (envelope_at_scale hr ht.le (time_le hrp)) hD).trans_eq (by dsimp only [J]; ring)
  refine ⟨?_,hq,?_⟩
  · intro S
    obtain ⟨hi,hv⟩ := split_rows e R ht.le hK f hfi hf₀ hI hcount hearly hlate
    have hdist (i : ι) : u i t-exp (-t*(e i)^2) • u i 0 = ∫ s in (0:ℝ)..t, weight t s (e i) • R i s := by
      simpa only [weight,zero_sub] using duhamel ht.le (hc i) (hd i)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mpr (hI i))
    change ∑ i ∈ S, ‖u i t-exp (-t*(e i)^2) • u i 0‖^2 ≤ _
    simp_rw [hdist]
    refine ((hi.sum_le_tsum S (fun _ _ => sq_nonneg _)).trans hv).trans ?_
    rw [mul_pow,hK₂]
    calc
      _ ≤ (N*dimension t)*(J*r^(-(3/10):ℝ))^2 := mul_le_mul_of_nonneg_left
        ((sq_le_sq₀ ha₀ (by positivity)).mpr ha) (mul_nonneg hN hdim)
      _ = C₂*r^(6/5:ℝ) := by
        rw [show dimension t = _ from dimension_at_time hrp,mul_pow,← rpow_natCast (r^(_ : ℝ)),← rpow_mul hrp.le]
        calc
          _ = C₂*(r^(9/5:ℝ)*r^((-(3/10):ℝ)*2)) := by dsimp only [C₂]; ring
          _ = _ := by rw [← rpow_add hrp]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (rpow_nonneg hrp.le _)
  · rw [← normalized hrp]
    have hk : K^2 ≤ N*t⁻¹*sqrt t⁻¹ := by rw [hK₂,dimension,mul_assoc]
    exact (normalized_rate hr ht hU hN hJ ha₀ hB hk ha (inv_time hrp.le).le hq').trans
      (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) (rpow_nonneg hrp.le _))

end
end Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Evolution.ScaledRows
