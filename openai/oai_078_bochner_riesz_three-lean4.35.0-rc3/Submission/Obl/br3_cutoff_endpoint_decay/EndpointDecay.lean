import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/- Adapted from this LOT tree, obligation o007, session x0019, commit 2581ce0.
   Source: Submission/Obl/br3_endpoint_expansion/EndpointDecay.lean. -/

/-!
An endpoint estimate for oscillatory integrals. The derivative hypotheses are
expressed as a sequence so that the estimate also applies to moments of a
fractional power times a smooth cutoff.
-/

namespace Submission.Obl.br3_cutoff_endpoint_decay

open MeasureTheory Set
open scoped Interval Topology

lemma norm_exp_mul_real (q : ℂ) (hq : q.re = 0) (t : ℝ) :
    ‖Complex.exp (q * (t : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]
  simp [Complex.mul_re, hq]

lemma hasDerivAt_exp_mul_real (q : ℂ) (t : ℝ) :
    HasDerivAt (fun x : ℝ => Complex.exp (q * (x : ℂ)))
      (q * Complex.exp (q * (t : ℂ))) t := by
  simpa [mul_comm] using ((hasDerivAt_id t).ofReal_comp.const_mul q).cexp

lemma mul_norm_integral_exp_le {f f' : ℝ → ℂ} {a b R : ℝ} (q : ℂ)
    (hq : q.re = 0) (hRq : R ≤ ‖q‖)
    (hf : ∀ t ∈ uIcc a b, HasDerivAt f (f' t) t)
    (hf' : IntervalIntegrable f' volume a b) (hb : f b = 0) :
    R * ‖∫ t in a..b, f t * Complex.exp (q * (t : ℂ))‖ ≤
      ‖f a‖ + ‖∫ t in a..b, f' t * Complex.exp (q * (t : ℂ))‖ := by
  have he : Continuous (fun t : ℝ => Complex.exp (q * (t : ℂ))) := by fun_prop
  have hi := intervalIntegral.integral_mul_deriv_eq_deriv_mul hf
    (fun t _ => hasDerivAt_exp_mul_real q t) hf' ((he.const_mul q).intervalIntegrable a b)
  have hid : q * (∫ t in a..b, f t * Complex.exp (q * (t : ℂ))) =
      -(f a * Complex.exp (q * (a : ℂ))) -
        ∫ t in a..b, f' t * Complex.exp (q * (t : ℂ)) := by
    calc
      _ = ∫ t in a..b, q * (f t * Complex.exp (q * (t : ℂ))) :=
        (intervalIntegral.integral_const_mul _ _).symm
      _ = ∫ t in a..b, f t * (q * Complex.exp (q * (t : ℂ))) := by
        congr 1
        funext t
        ring
      _ = _ := by simpa [hb] using hi
  calc
    _ ≤ ‖q‖ * ‖∫ t in a..b, f t * Complex.exp (q * (t : ℂ))‖ :=
      mul_le_mul_of_nonneg_right hRq (norm_nonneg _)
    _ = ‖q * (∫ t in a..b, f t * Complex.exp (q * (t : ℂ)))‖ := (norm_mul _ _).symm
    _ ≤ ‖f a‖ + ‖∫ t in a..b, f' t * Complex.exp (q * (t : ℂ))‖ := by
      rw [hid]
      simpa [norm_mul, norm_exp_mul_real q hq] using
        norm_sub_le (-(f a * Complex.exp (q * (a : ℂ))))
          (∫ t in a..b, f' t * Complex.exp (q * (t : ℂ)))

lemma integral_rpow_tail_le {β a b : ℝ} (hβ : β < -1) (ha : 0 < a) (hab : a ≤ b) :
    (∫ t in a..b, t ^ β) ≤ a ^ (β + 1) / (-β - 1) := by
  have hzero : (0 : ℝ) ∉ uIcc a b := by
    rw [uIcc_of_le hab]
    exact fun h => (not_le_of_gt ha) h.1
  rw [integral_rpow (Or.inr ⟨by linarith, hzero⟩)]
  calc
    (b ^ (β + 1) - a ^ (β + 1)) / (β + 1) =
        (a ^ (β + 1) - b ^ (β + 1)) / (-β - 1) := by
      rw [show -β - 1 = -(β + 1) by ring, div_neg]
      ring
    _ ≤ a ^ (β + 1) / (-β - 1) :=
      div_le_div_of_nonneg_right (sub_le_self _ (Real.rpow_nonneg (ha.le.trans hab) _))
        (by linarith)

lemma endpoint_far_bound (N : ℕ) (β : ℝ) (F : ℕ → ℝ → ℂ)
    (hN : β + 1 < (N : ℝ))
    (hder : ∀ k t, 0 < t → t ≤ 2 → HasDerivAt (F k) (F (k + 1) t) t)
    (hvan : ∀ k, F k 2 = 0)
    (hbound : ∀ k, ∃ B : ℝ, 0 ≤ B ∧
      ∀ t : ℝ, 0 < t → t ≤ 2 → ‖F k t‖ ≤ B * t ^ (β - (k : ℝ))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ q : ℂ, q.re = 0 → R ≤ ‖q‖ →
      ‖∫ t in R⁻¹..2, F 0 t * Complex.exp (q * (t : ℂ))‖ ≤
        C * R ^ (-β - 1) := by
  induction N generalizing β F with
  | zero =>
    have hβ : β < -1 := by norm_num at hN; linarith
    obtain ⟨B, hB, hFB⟩ := hbound 0
    refine ⟨B / (-β - 1), div_nonneg hB (by linarith), ?_⟩
    intro R hR q hq hRq
    have hRp : 0 < R := lt_of_lt_of_le zero_lt_one hR
    have ha : 0 < R⁻¹ := inv_pos.mpr hRp
    have ha2 : R⁻¹ ≤ 2 := by
      have : R⁻¹ ≤ (1 : ℝ) := (inv_le_one₀ hRp).mpr hR
      linarith
    have hzero : (0 : ℝ) ∉ uIcc R⁻¹ 2 := by
      rw [uIcc_of_le ha2]
      exact fun h => (not_le_of_gt ha) h.1
    calc
      _ ≤ ∫ t in R⁻¹..2, B * t ^ β := by
        apply intervalIntegral.norm_integral_le_of_norm_le ha2
          (Filter.Eventually.of_forall fun t ht => ?_)
          ((intervalIntegral.intervalIntegrable_rpow (Or.inr hzero)).const_mul B)
        simpa [norm_mul, norm_exp_mul_real q hq] using hFB t (ha.trans ht.1) ht.2
      _ = B * (∫ t in R⁻¹..2, t ^ β) := intervalIntegral.integral_const_mul _ _
      _ ≤ B * ((R⁻¹) ^ (β + 1) / (-β - 1)) :=
        mul_le_mul_of_nonneg_left (integral_rpow_tail_le hβ ha ha2) hB
      _ = B / (-β - 1) * R ^ (-β - 1) := by
        rw [Real.inv_rpow hRp.le, ← Real.rpow_neg hRp.le]
        rw [show -(β + 1) = -β - 1 by ring]
        ring
  | succ N ih =>
    have hNs : β - 1 + 1 < (N : ℝ) := by
      push_cast at hN
      linarith
    have hder' : ∀ k t, 0 < t → t ≤ 2 →
        HasDerivAt ((fun k => F (k + 1)) k)
          ((fun k => F (k + 1)) (k + 1) t) t := by
      intro k t ht ht2
      exact hder (k + 1) t ht ht2
    have hbound' : ∀ k, ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, 0 < t → t ≤ 2 →
        ‖F (k + 1) t‖ ≤ B * t ^ ((β - 1) - (k : ℝ)) := by
      intro k
      obtain ⟨B, hB, hFB⟩ := hbound (k + 1)
      refine ⟨B, hB, ?_⟩
      intro t ht ht2
      convert hFB t ht ht2 using 1; congr 2; push_cast; ring
    obtain ⟨C, hC, hFC⟩ := ih (β - 1) (fun k => F (k + 1)) hNs hder'
      (fun k => hvan (k + 1)) hbound'
    obtain ⟨B, hB, hFB⟩ := hbound 0
    refine ⟨B + C, add_nonneg hB hC, ?_⟩
    intro R hR q hq hRq
    have hRp : 0 < R := lt_of_lt_of_le zero_lt_one hR
    have ha : 0 < R⁻¹ := inv_pos.mpr hRp
    have ha2 : R⁻¹ ≤ 2 := by
      have : R⁻¹ ≤ (1 : ℝ) := (inv_le_one₀ hRp).mpr hR
      linarith
    have hmem : ∀ t ∈ uIcc R⁻¹ 2, 0 < t ∧ t ≤ 2 := by
      rw [uIcc_of_le ha2]
      exact fun t ht => ⟨ha.trans_le ht.1, ht.2⟩
    have hfi : IntervalIntegrable (F 1) volume R⁻¹ 2 :=
      (show ContinuousOn (F 1) (uIcc R⁻¹ 2) from fun t ht =>
        (hder 1 t (hmem t ht).1 (hmem t ht).2).continuousAt.continuousWithinAt).intervalIntegrable
    have hi := mul_norm_integral_exp_le q hq hRq
      (fun t ht => hder 0 t (hmem t ht).1 (hmem t ht).2) hfi (hvan 0)
    have hp : R * R ^ (-β - 1) = R ^ (-β) := by
      nth_rw 1 [← Real.rpow_one R]
      rw [← Real.rpow_add hRp]
      congr 1
      ring
    apply (mul_le_mul_iff_right₀ hRp).mp
    calc
      _ ≤ ‖F 0 R⁻¹‖ +
          ‖∫ t in R⁻¹..2, F 1 t * Complex.exp (q * (t : ℂ))‖ := hi
      _ ≤ B * (R⁻¹) ^ β + C * R ^ (-(β - 1) - 1) :=
        add_le_add (by simpa using hFB R⁻¹ ha ha2) (hFC R hR q hq hRq)
      _ = (B + C) * R ^ (-β) := by
        rw [Real.inv_rpow hRp.le, ← Real.rpow_neg hRp.le]
        rw [show -(β - 1) - 1 = -β by ring]
        ring
      _ = R * ((B + C) * R ^ (-β - 1)) := by rw [mul_left_comm, hp]

/-- Fractional endpoint decay, uniformly for purely imaginary frequencies of
norm at least `R`. The sequence `F` supplies the derivatives away from zero. -/
theorem endpoint_integral_bound (β : ℝ) (F : ℕ → ℝ → ℂ) (hβ : -1 < β)
    (hcont : ContinuousOn (F 0) (Icc 0 2))
    (hder : ∀ k t, 0 < t → t ≤ 2 → HasDerivAt (F k) (F (k + 1) t) t)
    (hvan : ∀ k, F k 2 = 0)
    (hbound : ∀ k, ∃ B : ℝ, 0 ≤ B ∧
      ∀ t : ℝ, 0 < t → t ≤ 2 → ‖F k t‖ ≤ B * t ^ (β - (k : ℝ))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ q : ℂ, q.re = 0 → R ≤ ‖q‖ →
      ‖∫ t in (0 : ℝ)..2, F 0 t * Complex.exp (q * (t : ℂ))‖ ≤
        C * R ^ (-β - 1) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (β + 1)
  obtain ⟨D, hD, hfar⟩ := endpoint_far_bound N β F hN hder hvan hbound
  obtain ⟨B, hB, hFB⟩ := hbound 0
  refine ⟨B / (β + 1) + D, add_nonneg (div_nonneg hB (by linarith)) hD, ?_⟩
  intro R hR q hq hRq
  have hRp : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have ha : 0 < R⁻¹ := inv_pos.mpr hRp
  have ha2 : R⁻¹ ≤ 2 := by
    have : R⁻¹ ≤ (1 : ℝ) := (inv_le_one₀ hRp).mpr hR
    linarith
  have he : Continuous (fun t : ℝ => Complex.exp (q * (t : ℂ))) := by fun_prop
  have hc := hcont.mul he.continuousOn
  have hnear_i : IntervalIntegrable
      (fun t => F 0 t * Complex.exp (q * (t : ℂ))) volume 0 R⁻¹ := by
    apply ContinuousOn.intervalIntegrable
    apply hc.mono
    rw [uIcc_of_le ha.le]
    exact fun t ht => ⟨ht.1, ht.2.trans ha2⟩
  have hfar_i : IntervalIntegrable
      (fun t => F 0 t * Complex.exp (q * (t : ℂ))) volume R⁻¹ 2 := by
    apply ContinuousOn.intervalIntegrable
    apply hc.mono
    rw [uIcc_of_le ha2]
    exact fun t ht => ⟨ha.le.trans ht.1, ht.2⟩
  have hnear : ‖∫ t in (0 : ℝ)..R⁻¹, F 0 t * Complex.exp (q * (t : ℂ))‖ ≤
      B / (β + 1) * R ^ (-β - 1) := by
    calc
      _ ≤ ∫ t in (0 : ℝ)..R⁻¹, B * t ^ β := by
        apply intervalIntegral.norm_integral_le_of_norm_le ha.le
          (Filter.Eventually.of_forall fun t ht => ?_)
          ((intervalIntegral.intervalIntegrable_rpow' hβ).const_mul B)
        simpa [norm_mul, norm_exp_mul_real q hq] using hFB t ht.1 (ht.2.trans ha2)
      _ = B * ((R⁻¹) ^ (β + 1) / (β + 1)) := by
        rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl hβ),
          Real.zero_rpow (by linarith : β + 1 ≠ 0), sub_zero]
      _ = B / (β + 1) * R ^ (-β - 1) := by
        rw [Real.inv_rpow hRp.le, ← Real.rpow_neg hRp.le]
        rw [show -(β + 1) = -β - 1 by ring]
        ring
  rw [← intervalIntegral.integral_add_adjacent_intervals hnear_i hfar_i]
  calc
    _ ≤ ‖∫ t in (0 : ℝ)..R⁻¹, F 0 t * Complex.exp (q * (t : ℂ))‖ +
        ‖∫ t in R⁻¹..2, F 0 t * Complex.exp (q * (t : ℂ))‖ := norm_add_le _ _
    _ ≤ B / (β + 1) * R ^ (-β - 1) + D * R ^ (-β - 1) :=
      add_le_add hnear (hfar R hR q hq hRq)
    _ = _ := by ring

end Submission.Obl.br3_cutoff_endpoint_decay
