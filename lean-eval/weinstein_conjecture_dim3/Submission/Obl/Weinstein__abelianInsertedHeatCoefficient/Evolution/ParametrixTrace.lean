-- Adapted from this LOT tree, o008/x0024 at a1bfcad, Submission/Obl/Weinstein__fixedDegreeCriticalFamily/ParametrixTrace.lean.
import Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Evolution.HeatDuhamel

namespace Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Evolution.ParametrixTrace

open HeatDuhamel Real MeasureTheory Set
open scoped Interval

noncomputable section

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The heat-weighted inserted trace is approximated by squaring the trial rows.
The initial row may be an orthogonal projection of the eigenvector. -/
theorem comparison (B : H →L[ℝ] H) (e : ι → ℝ) (u R : ι → ℝ → H) {t K : ℝ}
    (ht : 0 ≤ t) (hK : 0 ≤ K) (A : ℝ → ℝ) (hA : IntegrableOn A (Ioc 0 t))
    (hpos : ∀ s ∈ Ioc 0 t, 0 ≤ A s)
    (hc : ∀ i, ContinuousOn (u i) (Icc 0 t))
    (hd : ∀ i s, s ∈ Ioo 0 t → HasDerivAt (u i) (R i s-(e i)^2 • u i s) s)
    (hI : ∀ i, IntegrableOn (fun s => weight t s (e i) • R i s) (Ioc 0 t))
    (hinit : ∀ i, ‖u i 0‖ ≤ 1)
    (hheat : ∀ S : Finset ι, ∑ i ∈ S, exp (-t*(e i)^2) ≤ K^2)
    (hearly : ∀ s ∈ Ioc 0 (t/2), ∀ i, ‖R i s‖ ≤ A s)
    (hlate : ∀ s ∈ Ioc (t/2) t, ∀ S : Finset ι, ∑ i ∈ S, ‖R i s‖^2 ≤ (K*A s)^2) :
    let a := ∫ s in (0:ℝ)..t, A s
    let q := fun i => exp (-(2*t)*(e i)^2) * inner ℝ (u i 0) (B (u i 0)) - inner ℝ (u i t) (B (u i t))
    Summable (fun i => ‖q i‖) ∧ (∑' i, ‖q i‖) ≤ 3*‖B‖*K^2*a*(1+a) := by
  let a := ∫ s in (0:ℝ)..t, A s
  let X (i) := weight t 0 (e i) • u i 0
  let Y (i) := u i t
  have ha : 0 ≤ a := by
    rw [show a = _ from intervalIntegral.integral_of_le ht]
    exact integral_nonneg_of_ae (ae_restrict_of_forall_mem measurableSet_Ioc hpos)
  obtain ⟨hs,htotal⟩ := split_rows e R ht hK A hA hpos hI hheat hearly hlate
  have hdiff (i) : ‖X i-Y i‖^2 = ‖∫ s in (0:ℝ)..t, weight t s (e i) • R i s‖^2 := by
    rw [← duhamel ht (hc i) (hd i) ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).2 (hI i))]
    rw [norm_sub_rev]
  have hD (S : Finset ι) : ∑ i ∈ S, ‖X i-Y i‖^2 ≤ (K*a)^2 := by
    simp only [hdiff]
    exact (hs.sum_le_tsum S (fun _ _ => sq_nonneg _)).trans htotal
  have hX (S : Finset ι) : ∑ i ∈ S, ‖X i‖^2 ≤ K^2 := by
    refine (Finset.sum_le_sum fun i _ => ?_).trans (hheat S)
    rw [show ‖X i‖ = exp (-t*(e i)^2)*‖u i 0‖ by
      dsimp only [X,weight]; rw [norm_smul,Real.norm_of_nonneg (exp_nonneg _),zero_sub],mul_pow]
    have he : exp (-t*(e i)^2) ≤ 1 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (sq_nonneg _))
    calc
      _ ≤ (exp (-t*(e i)^2))^2 := mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) (hinit i))
      _ ≤ _ := by rw [sq]; exact mul_le_of_le_one_left (exp_nonneg _) he
  have hY (S : Finset ι) : ∑ i ∈ S, ‖Y i‖^2 ≤ (2*(K*a+K))^2 := by
    have hpart (i) : ‖Y i‖^2 ≤ 2*(‖X i-Y i‖^2 + ‖X i‖^2) := by
      have hnorm : ‖Y i‖ ≤ ‖X i-Y i‖ + ‖X i‖ := by
        calc
          _ = ‖(Y i-X i)+X i‖ := by rw [sub_add_cancel]
          _ ≤ _ := (norm_add_le ..).trans_eq (by rw [norm_sub_rev])
      have hsq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hnorm
      nlinarith only [hsq,sq_nonneg (‖X i-Y i‖-‖X i‖)]
    refine (Finset.sum_le_sum fun i _ => hpart i).trans ?_
    rw [← Finset.mul_sum,Finset.sum_add_distrib]
    nlinarith only [hD S,hX S,sq_nonneg K,sq_nonneg (K*a),mul_nonneg (sq_nonneg K) ha]
  obtain ⟨hqs,hqt⟩ := trace_error B X Y (K*a) K (2*(K*a+K)) (mul_nonneg hK ha) hK (by positivity) hD hX hY
  have hform (i) : inner ℝ (X i) (B (X i)) = exp (-(2*t)*(e i)^2)*inner ℝ (u i 0) (B (u i 0)) := by
    simp only [X,weight,zero_sub,map_smul,real_inner_smul_left,real_inner_smul_right]
    rw [← mul_assoc,← exp_add]
    congr 2; ring
  simp only [hform,Y] at hqs hqt
  refine ⟨hqs,hqt.trans ?_⟩
  nlinarith only [mul_nonneg (mul_nonneg B.opNorm_nonneg (sq_nonneg K)) (sq_nonneg a)]

/-- At heat time at most r⁻⁶ᐟ⁵ the integrated residual is of order r⁻³ᐟ¹⁰. -/
theorem envelope_at_scale {r t : ℝ} (hr : 1 ≤ r) (ht : 0 ≤ t) (hscale : t ≤ r^(-(6/5):ℝ)) :
    (∫ s in (0:ℝ)..t, envelope r s) ≤ 6*r^(-(3/10):ℝ) := by
  have hr₀ := zero_le_one.trans hr
  have hrp := zero_lt_one.trans_le hr
  have hsqrt : sqrt t ≤ r^(-(3/10):ℝ) := calc
    _ ≤ sqrt (r^(-(6/5):ℝ)) := sqrt_le_sqrt hscale
    _ = r^(-(3/5):ℝ) := by rw [sqrt_eq_rpow,← rpow_mul hr₀]; norm_num
    _ ≤ _ := rpow_le_rpow_of_exponent_le hr (by norm_num)
  have hrt : r*t ≤ r^(-(1/5):ℝ) := calc
    _ ≤ r*r^(-(6/5):ℝ) := mul_le_mul_of_nonneg_left hscale hr₀
    _ = r^(1+ -(6/5):ℝ) := by rw [rpow_add hrp,rpow_one]
    _ = _ := by norm_num
  have h₁ : (r*t)^(3/2:ℝ) ≤ r^(-(3/10):ℝ) := calc
    _ ≤ (r^(-(1/5):ℝ))^(3/2:ℝ) := rpow_le_rpow (mul_nonneg hr₀ ht) hrt (by norm_num)
    _ = _ := by rw [← rpow_mul hr₀]; norm_num
  have h₂ : (r*t)^2 ≤ r^(-(3/10):ℝ) := calc
    _ ≤ (r^(-(1/5):ℝ))^2 := (sq_le_sq₀ (mul_nonneg hr₀ ht) (rpow_nonneg hr₀ _)).mpr hrt
    _ = r^(-(2/5):ℝ) := by rw [← rpow_natCast,← rpow_mul hr₀]; norm_num
    _ ≤ _ := rpow_le_rpow_of_exponent_le hr (by norm_num)
  exact (envelope_bound hr₀ ht).trans (by linarith only [hsqrt,h₁,h₂])

/-- The normalization W⁻¹ = √(2t) of the inserted trace cancels half the heat
singularity. At t comparable to r⁻⁶ᐟ⁵ the comparison error is O(r¹⁹ᐟ¹⁰). -/
theorem normalized_rate {r t b k a err U N D L : ℝ} (hr : 1 ≤ r) (ht : 0 < t)
    (hU : 0 ≤ U) (hN : 0 ≤ N) (hL : 0 ≤ L) (ha₀ : 0 ≤ a)
    (hb : b ≤ U*r) (hk : k^2 ≤ N*t⁻¹*sqrt t⁻¹) (ha : a ≤ L*r^(-(3/10):ℝ))
    (hlow : t⁻¹ ≤ D*r^(6/5:ℝ)) (h : err ≤ 3*b*k^2*a*(1+a)) :
    sqrt (2*t)*err ≤ (sqrt 2*3*U*N*L*(1+L)*D)*r^(19/10:ℝ) := by
  have hr₀ := zero_lt_one.trans_le hr
  have hs := sqrt_pos.mpr ht
  let F := sqrt 2*3*U*N*L*(1+L)
  have hF : 0 ≤ F := by dsimp only [F]; positivity
  have ha' : a ≤ L := ha.trans (mul_le_of_le_one_right hL (rpow_le_one_of_one_le_of_nonpos hr (by norm_num)))
  have hwide : 3*b*k^2*a*(1+a) ≤ 3*(U*r)*(N*t⁻¹*sqrt t⁻¹)*(L*r^(-(3/10):ℝ))*(1+L) := by
    gcongr
  have he : sqrt (2*t)*(3*(U*r)*(N*t⁻¹*sqrt t⁻¹)*(L*r^(-(3/10):ℝ))*(1+L)) =
      F*(r*r^(-(3/10):ℝ))*t⁻¹ := by
    rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 2),sqrt_inv]
    dsimp only [F]
    field_simp [hs.ne']
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left (h.trans hwide) (sqrt_nonneg _)
    _ = _ := he
    _ ≤ F*(r*r^(-(3/10):ℝ))*(D*r^(6/5:ℝ)) := mul_le_mul_of_nonneg_left hlow (by positivity)
    _ = (F*D)*(r^(1:ℝ)*r^(-(3/10):ℝ)*r^(6/5:ℝ)) := by rw [rpow_one]; ring
    _ = _ := by rw [← rpow_add hr₀,← rpow_add hr₀]; norm_num [F]


end
end Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Evolution.ParametrixTrace
