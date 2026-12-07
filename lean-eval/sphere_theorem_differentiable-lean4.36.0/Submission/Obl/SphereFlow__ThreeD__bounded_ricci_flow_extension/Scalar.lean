import Mathlib

namespace Submission.Obl.SphereFlow__ThreeD__bounded_ricci_flow_extension

open Set Filter
open scoped Topology NNReal

/-- A relative derivative bound controls the logarithmic change of a positive function. -/
lemma log_sub_le_of_relative_deriv_bound
    {q q' : ℝ → ℝ} {T B : ℝ}
    (hq : ∀ t ∈ Ico 0 T, 0 < q t)
    (hd : ∀ t ∈ Ico 0 T, HasDerivWithinAt q (q' t) (Ico 0 T) t)
    (hb : ∀ t ∈ Ico 0 T, |q' t| ≤ B * q t)
    {s t : ℝ} (hs : s ∈ Ico 0 T) (ht : t ∈ Ico 0 T) :
    |Real.log (q t) - Real.log (q s)| ≤ B * |t - s| := by
  have hdlog (u : ℝ) (hu : u ∈ Ico 0 T) :
      HasDerivWithinAt (fun t => Real.log (q t)) (q' u / q u) (Ico 0 T) u :=
    (hd u hu).log (ne_of_gt (hq u hu))
  have hb' (u : ℝ) (hu : u ∈ Ico 0 T) : ‖q' u / q u‖ ≤ B := by
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (hq u hu)]
    exact (div_le_iff₀ (hq u hu)).2 (hb u hu)
  simpa only [Real.norm_eq_abs] using
    (convex_Ico (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le hdlog hb' hs ht

/-- Upper exponential comparison under a relative derivative bound. -/
lemma le_exp_mul_of_relative_deriv_bound
    {q q' : ℝ → ℝ} {T B : ℝ}
    (hq : ∀ t ∈ Ico 0 T, 0 < q t)
    (hd : ∀ t ∈ Ico 0 T, HasDerivWithinAt q (q' t) (Ico 0 T) t)
    (hb : ∀ t ∈ Ico 0 T, |q' t| ≤ B * q t)
    {s t : ℝ} (hs : s ∈ Ico 0 T) (ht : t ∈ Ico 0 T) :
    q t ≤ Real.exp (B * |t - s|) * q s := by
  have h := Real.exp_le_exp.mpr
    (abs_le.mp (log_sub_le_of_relative_deriv_bound hq hd hb hs ht)).2
  rw [Real.exp_sub, Real.exp_log (hq t ht), Real.exp_log (hq s hs)] at h
  exact (div_le_iff₀ (hq s hs)).mp h

/-- Lower exponential comparison under a relative derivative bound. -/
lemma exp_mul_le_of_relative_deriv_bound
    {q q' : ℝ → ℝ} {T B : ℝ}
    (hq : ∀ t ∈ Ico 0 T, 0 < q t)
    (hd : ∀ t ∈ Ico 0 T, HasDerivWithinAt q (q' t) (Ico 0 T) t)
    (hb : ∀ t ∈ Ico 0 T, |q' t| ≤ B * q t)
    {s t : ℝ} (hs : s ∈ Ico 0 T) (ht : t ∈ Ico 0 T) :
    Real.exp (-(B * |t - s|)) * q s ≤ q t := by
  have h := le_exp_mul_of_relative_deriv_bound hq hd hb ht hs
  rw [abs_sub_comm s t] at h
  have h' := mul_le_mul_of_nonneg_left h (Real.exp_pos (-(B * |t - s|))).le
  simpa only [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] using h'

/-- On a finite interval, the relative derivative estimate gives a uniform absolute bound. -/
lemma deriv_le_of_relative_deriv_bound
    {q q' : ℝ → ℝ} {T B : ℝ} (hT : 0 < T) (hB : 0 ≤ B)
    (hq : ∀ t ∈ Ico 0 T, 0 < q t)
    (hd : ∀ t ∈ Ico 0 T, HasDerivWithinAt q (q' t) (Ico 0 T) t)
    (hb : ∀ t ∈ Ico 0 T, |q' t| ≤ B * q t)
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    |q' t| ≤ B * (Real.exp (B * T) * q 0) := by
  have h0 : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, hT⟩
  have h := le_exp_mul_of_relative_deriv_bound hq hd hb h0 ht
  rw [sub_zero, abs_of_nonneg ht.1] at h
  apply (hb t ht).trans
  apply mul_le_mul_of_nonneg_left _ hB
  exact h.trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2.le hB)) (hq 0 h0).le)

/-- A positive scalar function with a bounded relative derivative has a finite positive limit
at a finite endpoint. The conclusion alone makes no regularity assertion in other variables. -/
lemma exists_pos_limit_of_relative_deriv_bound
    {q q' : ℝ → ℝ} {T B : ℝ} (hT : 0 < T) (hB : 0 ≤ B)
    (hq : ∀ t ∈ Ico 0 T, 0 < q t)
    (hd : ∀ t ∈ Ico 0 T, HasDerivWithinAt q (q' t) (Ico 0 T) t)
    (hb : ∀ t ∈ Ico 0 T, |q' t| ≤ B * q t) :
    ∃ a : ℝ, 0 < a ∧ Tendsto q (𝓝[<] T) (𝓝 a) := by
  have h0 : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, hT⟩
  have hq0 : 0 < q 0 := hq 0 h0
  let C : ℝ≥0 := ⟨B * (Real.exp (B * T) * q 0), by positivity⟩
  have hLip : LipschitzOnWith C q (Ico 0 T) := by
    apply (convex_Ico (0 : ℝ) T).lipschitzOnWith_of_nnnorm_hasDerivWithin_le hd
    intro t ht
    change ‖q' t‖ ≤ B * (Real.exp (B * T) * q 0)
    simpa only [Real.norm_eq_abs] using
      deriv_le_of_relative_deriv_bound hT hB hq hd hb ht
  obtain ⟨Q, hQ, heq⟩ := hLip.extend_real
  have hevent : ∀ᶠ t in 𝓝[<] T, t ∈ Ico 0 T := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (eventually_ge_nhds hT)] with t ht ht0
    exact ⟨ht0, ht⟩
  have hlim : Tendsto q (𝓝[<] T) (𝓝 (Q T)) :=
    hQ.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds |>.congr'
      (hevent.mono (fun t ht => (heq ht).symm))
  have hlower : Real.exp (-(B * T)) * q 0 ≤ Q T := by
    apply ge_of_tendsto hlim
    filter_upwards [hevent] with t ht
    have h := exp_mul_le_of_relative_deriv_bound hq hd hb h0 ht
    rw [sub_zero, abs_of_nonneg ht.1] at h
    apply le_trans _ h
    apply mul_le_mul_of_nonneg_right _ (hq 0 h0).le
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left ht.2.le hB))
  exact ⟨Q T, lt_of_lt_of_le (mul_pos (Real.exp_pos _) (hq 0 h0)) hlower, hlim⟩

end Submission.Obl.SphereFlow__ThreeD__bounded_ricci_flow_extension
