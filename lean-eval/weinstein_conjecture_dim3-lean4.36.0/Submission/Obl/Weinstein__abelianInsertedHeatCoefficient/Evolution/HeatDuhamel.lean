-- Adapted from this LOT tree, o008/x0024 at a1bfcad, Submission/Obl/Weinstein__fixedDegreeCriticalFamily/HeatDuhamel.lean.
import Mathlib

/-! # Hilbert–Schmidt estimates for Gaussian heat-kernel approximations -/

namespace Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Evolution.HeatDuhamel

open MeasureTheory Real Set
open scoped BigOperators Interval

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- The diagonal heat propagator on the mode of eigenvalue e, from s to t. -/
def weight (t s e : ℝ) := exp ((s-t)*e^2)

theorem weight_deriv (t s e : ℝ) : HasDerivAt (fun u => weight t u e) (weight t s e*e^2) s := by
  simpa [weight] using ((((hasDerivAt_id s).sub_const t).mul_const (e^2)).exp)

theorem duhamel {t e : ℝ} (ht : 0 ≤ t) {u R : ℝ → V}
    (hc : ContinuousOn u (Icc 0 t))
    (hd : ∀ s ∈ Ioo 0 t, HasDerivAt u (R s-e^2 • u s) s)
    (hi : IntervalIntegrable (fun s => weight t s e • R s) volume 0 t) :
    u t - weight t 0 e • u 0 = ∫ s in (0:ℝ)..t, weight t s e • R s := by
  let f := fun s => weight t s e • u s
  have hw : Continuous (fun s => weight t s e) := continuous_iff_continuousAt.mpr fun s => (weight_deriv t s e).continuousAt
  have hf : ContinuousOn f (Icc 0 t) := hw.continuousOn.smul hc
  have hder (s) (hs : s ∈ Ioo 0 t) : HasDerivAt f (weight t s e • R s) s := by
    convert (weight_deriv t s e).smul (hd s hs) using 1
    simp [smul_sub,smul_smul]
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hf hder hi
  simpa only [f,weight,sub_self,zero_mul,exp_zero,one_smul] using h.symm

/-- Minkowski's integral inequality for square-summable families of Banach-space rows,
obtained directly on every finite coordinate subspace. -/
theorem rows_integral {ι X : Type*} [MeasurableSpace X] (μ : Measure X) (R : ι → X → V)
    (A : X → ℝ) (hI : ∀ i, Integrable (R i) μ) (hA : Integrable A μ)
    (hpos : ∀ᵐ x ∂μ, 0 ≤ A x)
    (hrow : ∀ S : Finset ι, ∀ᵐ x ∂μ, ∑ i ∈ S, ‖R i x‖^2 ≤ (A x)^2) :
    Summable (fun i => ‖∫ x, R i x ∂μ‖^2) ∧
    (∑' i, ‖∫ x, R i x ∂μ‖^2) ≤ (∫ x, A x ∂μ)^2 := by
  classical
  have hb (S : Finset ι) : (∑ i ∈ S, ‖∫ x, R i x ∂μ‖^2) ≤ (∫ x, A x ∂μ)^2 := by
    let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : S => V)).symm
    let F (x : X) := L (fun i : S => R i x)
    have hi : Integrable F μ := L.toContinuousLinearMap.integrable_comp
      (integrable_pi_iff.mpr fun i : S => hI (i:ι))
    have hcoord (i : S) : (∫ x, F x ∂μ) i = ∫ x, R (i:ι) x ∂μ :=
      ((PiLp.proj 2 (𝕜 := ℝ) (fun _ : S => V) i).integral_comp_comm hi).symm
    have hn : ∀ᵐ x ∂μ, ‖F x‖ ≤ A x := by
      filter_upwards [hpos,hrow S] with x hp hx
      apply le_of_sq_le_sq _ hp
      rw [PiLp.norm_sq_eq_of_L2]
      change (∑ i : S, ‖R (i:ι) x‖^2) ≤ _
      exact (S.sum_coe_sort (fun i => ‖R i x‖^2)).le.trans hx
    have hnorm := (norm_integral_le_integral_norm F).trans (integral_mono_ae hi.norm hA hn)
    have hsq := (sq_le_sq₀ (norm_nonneg _) (integral_nonneg_of_ae hpos)).mpr hnorm
    rw [PiLp.norm_sq_eq_of_L2] at hsq
    simp only [hcoord] at hsq
    exact (S.sum_coe_sort (fun i => ‖∫ x, R i x ∂μ‖^2)).ge.trans hsq
  exact ⟨summable_of_sum_le (fun _ => sq_nonneg _) hb,Real.tsum_le_of_sum_le (fun _ => sq_nonneg _) hb⟩

private theorem weight_sq {t s : ℝ} (hs : s ≤ t/2) (e : ℝ) : (weight t s e)^2 ≤ exp (-t*e^2) := by
  rw [weight,sq,← exp_add,exp_le_exp]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hs) (sq_nonneg e)]

private theorem weight_le_one {t s : ℝ} (hs : s ≤ t) (e : ℝ) : weight t s e ≤ 1 :=
  exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) (sq_nonneg _))

/-- Before the midpoint the heat trace controls the damped rows by the operator
bound for the residual. After the midpoint its Hilbert–Schmidt bound suffices. -/
theorem split_rows {ι : Type*} (e : ι → ℝ) (R : ι → ℝ → V) {t K : ℝ} (ht : 0 ≤ t)
    (hK : 0 ≤ K) (A : ℝ → ℝ) (hA : IntegrableOn A (Ioc 0 t))
    (hpos : ∀ s ∈ Ioc 0 t, 0 ≤ A s)
    (hI : ∀ i, IntegrableOn (fun s => weight t s (e i) • R i s) (Ioc 0 t))
    (hheat : ∀ S : Finset ι, ∑ i ∈ S, exp (-t*(e i)^2) ≤ K^2)
    (hearly : ∀ s ∈ Ioc 0 (t/2), ∀ i, ‖R i s‖ ≤ A s)
    (hlate : ∀ s ∈ Ioc (t/2) t, ∀ S : Finset ι, ∑ i ∈ S, ‖R i s‖^2 ≤ (K*A s)^2) :
    let X := fun i => ∫ s in (0:ℝ)..t, weight t s (e i) • R i s
    Summable (fun i => ‖X i‖^2) ∧ (∑' i, ‖X i‖^2) ≤ (K*∫ s in (0:ℝ)..t, A s)^2 := by
  let F (i : ι) (s : ℝ) := weight t s (e i) • R i s
  have hrow (S : Finset ι) (s) (hs : s ∈ Ioc 0 t) : ∑ i ∈ S, ‖F i s‖^2 ≤ (K*A s)^2 := by
    have hsq (i) : ‖F i s‖^2 = (weight t s (e i))^2*‖R i s‖^2 := by
      simp only [F,norm_smul,Real.norm_of_nonneg (exp_nonneg _),mul_pow,weight]
    simp_rw [hsq]
    by_cases hm : s ≤ t/2
    · calc
        _ ≤ ∑ i ∈ S, exp (-t*(e i)^2)*(A s)^2 := by
          apply Finset.sum_le_sum
          intro i _
          exact mul_le_mul (weight_sq hm _) ((sq_le_sq₀ (norm_nonneg _) (hpos s hs)).mpr (hearly s ⟨hs.1,hm⟩ i))
            (sq_nonneg _) (exp_nonneg _)
        _ ≤ _ := by rw [← Finset.sum_mul,mul_pow]; exact mul_le_mul_of_nonneg_right (hheat S) (sq_nonneg _)
    · refine (Finset.sum_le_sum fun i _ => ?_).trans (hlate s ⟨lt_of_not_ge hm,hs.2⟩ S)
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (exp_nonneg _) (weight_le_one hs.2 _))
  have h := rows_integral (volume.restrict (Ioc 0 t)) F (fun s => K*A s) hI (hA.const_mul K)
    (ae_restrict_of_forall_mem measurableSet_Ioc (fun s hs => mul_nonneg hK (hpos s hs)))
    (fun S => ae_restrict_of_forall_mem measurableSet_Ioc (hrow S))
  simpa only [F,intervalIntegral.integral_of_le ht,integral_const_mul] using h

/-- The time envelope of the residual for a first-order magnetic heat approximation. -/
def envelope (r s : ℝ) := s^(-(1/2):ℝ) + r^(3/2:ℝ)*s^(1/2:ℝ) + r^2*s

theorem envelope_integrable (r t : ℝ) : IntervalIntegrable (envelope r) volume 0 t :=
  ((intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1:ℝ) < -(1/2))).add
    ((intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1:ℝ) < 1/2)).const_mul _)).add
    (continuous_id.intervalIntegrable 0 t |>.const_mul _)

theorem envelope_integral (r t : ℝ) : (∫ s in (0:ℝ)..t, envelope r s) =
    2*t^(1/2:ℝ) + (2/3)*r^(3/2:ℝ)*t^(3/2:ℝ) + (1/2)*r^2*t^2 := by
  have h₁ := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t) (by norm_num : (-1:ℝ) < -(1/2))
  have h₂ := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t) (by norm_num : (-1:ℝ) < 1/2)
  have h₃ : IntervalIntegrable (fun x : ℝ => x) volume 0 t := continuous_id.intervalIntegrable 0 t
  delta envelope
  rw [intervalIntegral.integral_add (h₁.add (h₂.const_mul (r^(3/2:ℝ)))) (h₃.const_mul (r^2)),intervalIntegral.integral_add h₁ (h₂.const_mul (r^(3/2:ℝ))),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,integral_id,
    integral_rpow (Or.inl (by norm_num : (-1:ℝ) < -(1/2))),integral_rpow (Or.inl (by norm_num : (-1:ℝ) < 1/2))]
  norm_num
  ring

theorem envelope_bound {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) :
    (∫ s in (0:ℝ)..t, envelope r s) ≤ 2*(sqrt t + (r*t)^(3/2:ℝ) + (r*t)^2) := by
  rw [envelope_integral,sqrt_eq_rpow,Real.mul_rpow hr ht,mul_pow]
  have hp := mul_nonneg (rpow_nonneg hr (3/2:ℝ)) (rpow_nonneg ht (3/2:ℝ))
  nlinarith only [hp,mul_nonneg (sq_nonneg r) (sq_nonneg t)]

/-- Comparing two square-summable systems of rows controls the inserted heat trace.
The insertion may be any continuous operator on the real or complex Hilbert space. -/
theorem trace_error {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    (B : H →L[𝕜] H) (X Y : ι → H) (D E F : ℝ)
    (hD : 0 ≤ D) (hE : 0 ≤ E) (hF : 0 ≤ F)
    (hd : ∀ S : Finset ι, ∑ i ∈ S, ‖X i-Y i‖^2 ≤ D^2)
    (hx : ∀ S : Finset ι, ∑ i ∈ S, ‖X i‖^2 ≤ E^2) (hy : ∀ S : Finset ι, ∑ i ∈ S, ‖Y i‖^2 ≤ F^2) :
    let q := fun i => inner 𝕜 (X i) (B (X i)) - inner 𝕜 (Y i) (B (Y i))
    Summable (fun i => ‖q i‖) ∧ (∑' i, ‖q i‖) ≤ ‖B‖*D*(E+F) := by
  let q := fun i => inner 𝕜 (X i) (B (X i)) - inner 𝕜 (Y i) (B (Y i))
  have hp (i) : ‖q i‖ ≤ ‖B‖*(‖X i-Y i‖*‖X i‖ + ‖X i-Y i‖*‖Y i‖) := by
    have he : q i = inner 𝕜 (X i-Y i) (B (X i)) + inner 𝕜 (Y i) (B (X i-Y i)) := by
      dsimp only [q]; rw [inner_sub_left,map_sub,inner_sub_right]; abel
    have l := (norm_inner_le_norm (𝕜 := 𝕜) (X i-Y i) (B (X i))).trans
      (mul_le_mul_of_nonneg_left (B.le_opNorm _) (norm_nonneg _))
    have r := (norm_inner_le_norm (𝕜 := 𝕜) (Y i) (B (X i-Y i))).trans
      (mul_le_mul_of_nonneg_left (B.le_opNorm _) (norm_nonneg _))
    rw [he]
    exact (norm_add_le ..).trans ((add_le_add l r).trans_eq (by ring))
  have hsum (S : Finset ι) : ∑ i ∈ S, ‖q i‖ ≤ ‖B‖*D*(E+F) := by
    have hc (Z : ι → H) (z : ℝ) (hz : 0 ≤ z) (h : ∑ i ∈ S, ‖Z i‖^2 ≤ z^2) :
        ∑ i ∈ S, ‖X i-Y i‖*‖Z i‖ ≤ D*z :=
      (sum_mul_le_sqrt_mul_sqrt S _ _).trans (mul_le_mul (sqrt_le_iff.mpr ⟨hD,hd S⟩) (sqrt_le_iff.mpr ⟨hz,h⟩)
        (sqrt_nonneg _) hD)
    refine (Finset.sum_le_sum fun i _ => hp i).trans ?_
    rw [← Finset.mul_sum,Finset.sum_add_distrib]
    exact (mul_le_mul_of_nonneg_left (add_le_add (hc X E hE (hx S)) (hc Y F hF (hy S))) B.opNorm_nonneg).trans_eq (by ring)
  exact ⟨summable_of_sum_le (fun i => norm_nonneg (q i)) hsum,Real.tsum_le_of_sum_le (fun i => norm_nonneg (q i)) hsum⟩

end
end Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Evolution.HeatDuhamel
