import Submission.Port.RealIrreducible
import Mathlib
-- v4.36 port: heartbeats
set_option maxHeartbeats 4000000

/-!
# A parabolic fixed point attracts an open set

A polynomial (not the identity) with a fixed point of multiplier one has an attracting petal:
a nonempty open set of points whose orbits converge to the fixed point (Leau–Fatou).
-/

open Set Filter Topology Metric

namespace Submission.Obl.equator_fatou_free_points_accumulate

/-- Factorization of `p - X` at a parabolic fixed point: the fixed point is a root of
multiplicity `k + 1 ≥ 2` of `p - X`. -/
private lemma pp_factor {p : Polynomial ℂ} {q : ℂ}
    (hq : p.eval q = q) (hd : p.derivative.eval q = 1) (hp : p ≠ Polynomial.X) :
    ∃ k : ℕ, ∃ R : Polynomial ℂ, 1 ≤ k ∧ R.eval q ≠ 0 ∧
      ∀ w, p.eval w = w + (w - q) ^ (k + 1) * R.eval w := by
  have hg : p - Polynomial.X ≠ 0 := sub_ne_zero.mpr hp
  obtain ⟨R, hR, hndvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ hg q
  have hm : 1 < (p - Polynomial.X).rootMultiplicity q := by
    rw [Polynomial.one_lt_rootMultiplicity_iff_isRoot hg]
    constructor
    · simp [Polynomial.IsRoot, hq]
    · simp [Polynomial.IsRoot, hd]
  refine ⟨(p - Polynomial.X).rootMultiplicity q - 1, R, by omega, ?_, ?_⟩
  · intro h
    exact hndvd (Polynomial.dvd_iff_isRoot.mpr h)
  · intro w
    have h := congrArg (Polynomial.eval w) hR
    rw [Nat.sub_add_cancel (by omega)]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C] at h
    linear_combination h

/-- The algebraic identity behind the Fatou coordinate `-1 / (a (w - q) ^ k)`. -/
private lemma pp_alg {a d E r S : ℂ} {k : ℕ} (ha : a ≠ 0) (hd : d ≠ 0) (hE : E ≠ 0)
    (hEdef : E = 1 + d ^ k * r) (hS : S * (E - 1) = E ^ k - 1) :
    -1 / (a * (d * E) ^ k) = -1 / (a * d ^ k) + r * S / (a * E ^ k) := by
  rw [div_add_div _ _ (mul_ne_zero ha (pow_ne_zero _ hd)) (mul_ne_zero ha (pow_ne_zero _ hE)),
    div_eq_div_iff (mul_ne_zero ha (pow_ne_zero _ (mul_ne_zero hd hE)))
      (mul_ne_zero (mul_ne_zero ha (pow_ne_zero _ hd)) (mul_ne_zero ha (pow_ne_zero _ hE))),
    mul_pow]
  linear_combination (-a ^ 2 * d ^ k * E ^ k) * hS + (a ^ 2 * d ^ k * E ^ k * S) * hEdef

/-- Leau–Fatou in the coordinate `U w = -1 / (a (w - q) ^ k)`: if `f w = w + (w - q)^(k+1) r w`
with `k ≥ 1` and `r q ≠ 0`, then `f` attracts a nonempty open set to `q`. -/
private lemma pp_attract {f r : ℂ → ℂ} {q : ℂ} {k : ℕ} (hk : 1 ≤ k)
    (hr : Continuous r) (ha : r q ≠ 0)
    (hf : ∀ w, f w = w + (w - q) ^ (k + 1) * r w) :
    ∃ V : Set ℂ, IsOpen V ∧ V.Nonempty ∧
      ∀ w ∈ V, Tendsto (fun n : ℕ => f^[n] w) atTop (𝓝 q) := by
  set a := r q with ha_def
  let U : ℂ → ℂ := fun w => -1 / (a * (w - q) ^ k)
  let e : ℂ → ℂ := fun w => (w - q) ^ k * r w
  let G : ℂ → ℂ := fun w =>
    r w * (∑ i ∈ Finset.range k, (1 + e w) ^ i) / (a * (1 + e w) ^ k)
  have he_cont : Continuous e := by fun_prop
  have heq : e q = 0 := by simp [e, zero_pow (by omega : k ≠ 0)]
  have hG_cont : ContinuousAt G q := by
    apply ContinuousAt.div
    · exact (hr.mul (continuous_finsetSum _ fun i _ =>
        (continuous_const.add he_cont).pow i)).continuousAt
    · exact (continuous_const.mul ((continuous_const.add he_cont).pow k)).continuousAt
    · simp [heq, ha]
  have hGq : G q = k := by
    simp only [G, heq, add_zero, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one]
    rw [← ha_def]
    field_simp
  have hstep : ∀ w, w ≠ q → 1 + e w ≠ 0 →
      f w - q = (w - q) * (1 + e w) ∧ U (f w) = U w + G w := by
    intro w hw h1
    have hfw : f w - q = (w - q) * (1 + e w) := by rw [hf]; simp only [e]; ring
    refine ⟨hfw, ?_⟩
    have hS := geom_sum_mul (1 + e w) k
    show -1 / (a * (f w - q) ^ k) = -1 / (a * (w - q) ^ k) +
      r w * (∑ i ∈ Finset.range k, (1 + e w) ^ i) / (a * (1 + e w) ^ k)
    rw [hfw]
    exact pp_alg ha (sub_ne_zero.mpr hw) h1 rfl hS
  have hev1 : ∀ᶠ w in 𝓝 q, G w ∈ ball (k : ℂ) (1 / 2) := by
    have := hG_cont.tendsto
    rw [hGq] at this
    exact this.eventually_mem (ball_mem_nhds _ (by norm_num))
  have hev2 : ∀ᶠ w in 𝓝 q, e w ∈ ball (0 : ℂ) (1 / 2) := by
    have := (he_cont.continuousAt (x := q)).tendsto
    rw [heq] at this
    exact this.eventually_mem (ball_mem_nhds _ (by norm_num))
  obtain ⟨δ, hδ, hδball⟩ := Metric.eventually_nhds_iff.mp (hev1.and hev2)
  have hapos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  set M : ℝ := 1 / (‖a‖ * δ ^ k) with hM
  have hMpos : 0 < M := by positivity
  let V : Set ℂ := {w | w ≠ q} ∩ U ⁻¹' {z | M < z.re}
  have hnormU : ∀ w, w ≠ q → ‖U w‖ = 1 / (‖a‖ * ‖w - q‖ ^ k) := by
    intro w hw
    simp [U, norm_pow, norm_neg]
  have hVsmall : ∀ w ∈ V, ‖w - q‖ < δ := by
    intro w hw
    obtain ⟨hwq, hwM⟩ := hw
    have h1 : M < ‖U w‖ := lt_of_lt_of_le hwM (Complex.re_le_norm _)
    rw [hnormU w hwq] at h1
    have hpos : 0 < ‖w - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hwq)
    rw [hM, one_div_lt_one_div (by positivity) (by positivity)] at h1
    have h2 : ‖w - q‖ ^ k < δ ^ k := lt_of_mul_lt_mul_left h1 hapos.le
    exact lt_of_pow_lt_pow_left₀ k hδ.le h2
  have hVstep : ∀ w ∈ V, f w ∈ V ∧ (U w).re + 1 / 2 ≤ (U (f w)).re := by
    intro w hw
    obtain ⟨hG, he⟩ := hδball (show dist w q < δ by rw [dist_eq_norm]; exact hVsmall w hw)
    have he' : ‖e w‖ < 1 / 2 := by simpa using he
    have h1 : 1 + e w ≠ 0 := by
      intro h
      have h' : e w = -1 := by linear_combination h
      rw [h'] at he'
      norm_num at he'
    obtain ⟨hfw, hU⟩ := hstep w hw.1 h1
    have hGre : 1 / 2 ≤ (G w).re := by
      have h3 : ‖G w - k‖ < 1 / 2 := by simpa [dist_eq_norm] using hG
      have h4 := Complex.abs_re_le_norm (G w - k)
      simp only [Complex.sub_re, Complex.natCast_re] at h4
      have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have h5 := (abs_le.mp (h4.trans h3.le)).1
      linarith
    have hfwq : f w ≠ q := by
      intro h
      rw [h, sub_self] at hfw
      exact (mul_ne_zero (sub_ne_zero.mpr hw.1) h1) hfw.symm
    have hre : (U (f w)).re = (U w).re + (G w).re := by rw [hU, Complex.add_re]
    have hwM : M < (U w).re := hw.2
    refine ⟨⟨hfwq, ?_⟩, ?_⟩
    · show M < (U (f w)).re
      linarith
    · linarith
  have hVorbit : ∀ w ∈ V, ∀ n : ℕ, f^[n] w ∈ V ∧ (U w).re + n / 2 ≤ (U (f^[n] w)).re := by
    intro w hw n
    induction n with
    | zero => simp [hw]
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨h1, h2⟩ := hVstep _ ih.1
      refine ⟨h1, ?_⟩
      push_cast
      linarith [ih.2]
  refine ⟨V, ?_, ?_, ?_⟩
  · apply ContinuousOn.isOpen_inter_preimage
    · intro w hw
      apply ContinuousAt.continuousWithinAt
      apply ContinuousAt.div continuousAt_const (by fun_prop)
      exact mul_ne_zero ha (pow_ne_zero _ (sub_ne_zero.mpr hw))
    · exact isOpen_ne
    · exact isOpen_lt continuous_const Complex.continuous_re
  · have hM1 : ((M : ℂ) + 1) ≠ 0 := by
      intro h
      have h' := congrArg Complex.re h
      simp at h'
      linarith
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (-1 / (a * ((M : ℂ) + 1))) (by omega : 0 < k)
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [zero_pow (by omega)] at hz
      have : -1 / (a * ((M : ℂ) + 1)) ≠ 0 := div_ne_zero (by norm_num) (mul_ne_zero ha hM1)
      exact this hz.symm
    refine ⟨q + z, ?_, ?_⟩
    · show q + z ≠ q
      simpa using hz0
    · show M < (U (q + z)).re
      have hU : U (q + z) = (M : ℂ) + 1 := by
        show -1 / (a * (q + z - q) ^ k) = (M : ℂ) + 1
        rw [add_sub_cancel_left, hz]
        field_simp
      rw [hU]
      simp
  · intro w hw
    have hbound : ∀ n : ℕ, ‖f^[n] w - q‖ ^ k ≤ 1 / (‖a‖ * ((U w).re + n / 2)) := by
      intro n
      obtain ⟨hV, hre⟩ := hVorbit w hw n
      have hwM : M < (U w).re := hw.2
      have hpos : 0 < (U w).re + n / 2 := by
        have : (0 : ℝ) ≤ n / 2 := by positivity
        linarith
      have h1 : (U w).re + n / 2 ≤ ‖U (f^[n] w)‖ := hre.trans (Complex.re_le_norm _)
      rw [hnormU _ hV.1] at h1
      have ht : 0 < ‖f^[n] w - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hV.1)
      rw [le_div_iff₀ (by positivity)] at h1
      rw [le_div_iff₀ (by positivity)]
      calc ‖f^[n] w - q‖ ^ k * (‖a‖ * ((U w).re + n / 2))
          = ((U w).re + n / 2) * (‖a‖ * ‖f^[n] w - q‖ ^ k) := by ring
        _ ≤ 1 := h1
    have hlim : Tendsto (fun n : ℕ => ‖f^[n] w - q‖ ^ k) atTop (𝓝 0) := by
      apply squeeze_zero (fun n => by positivity) hbound
      apply Tendsto.const_div_atTop
      apply Tendsto.const_mul_atTop hapos
      apply tendsto_atTop_add_const_left
      exact tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num)
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) (ε ^ k) (pow_pos hε k)
    refine ⟨N, fun n hn => ?_⟩
    have h := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    rw [dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ k hε.le h

theorem polynomial_parabolic_attracts_open {p : Polynomial ℂ} {q : ℂ}
    (hq : p.eval q = q) (hd : p.derivative.eval q = 1) (hp : p ≠ Polynomial.X) :
    ∃ V : Set ℂ, IsOpen V ∧ V.Nonempty ∧
      ∀ w ∈ V, Tendsto (fun n : ℕ => p.eval^[n] w) atTop (𝓝 q) := by
  obtain ⟨k, R, hk, hR, hfac⟩ := pp_factor hq hd hp
  exact pp_attract (f := p.eval) (r := R.eval) hk (Polynomial.continuous R) hR hfac

end Submission.Obl.equator_fatou_free_points_accumulate
