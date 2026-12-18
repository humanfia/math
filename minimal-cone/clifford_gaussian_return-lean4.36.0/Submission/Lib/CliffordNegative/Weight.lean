import Submission.Lib.CliffordNegative.Compute
import Submission.Lib.CliffordEnergy

/-! # Mass of a radial cell for the Gaussian second variation

Integrate the weight exactly using the reciprocal boundary distance.
At either endpoint, enclose its exponential by two rational powers.
-/
open MeasureTheory Set Filter
open scoped Topology
open Submission.Lib.CliffordRanges
open Submission.Lib.CliffordEnergy

noncomputable section
set_option autoImplicit false

namespace Submission.Lib.CliffordNegative

private theorem squares_has {a : Box} {x : ℝ} (h : a.Has x) (k : ℕ) :
    (squares a k).Has (x ^ (2^k : ℕ)) := by
  induction k with
  | zero => simpa only [pow_zero,pow_one,squares]
  | succ k ih =>
    rw [pow_succ,pow_mul,sq,squares]
    exact ih.mul ih

private theorem exp_bounds {x : ℝ} {n : ℕ} (hn : 0 < n) (h0 : 0 ≤ x) (h1 : x ≤ n) :
    0 ≤ (1-x/n)^n ∧ (1-x/n)^n ≤ Real.exp (-x) ∧ Real.exp (-x) ≤ ((1+x/n)⁻¹)^n := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hx := sub_nonneg.mpr ((div_le_one hn').mpr h1)
  have e : (Real.exp (-(x/n)))^n = Real.exp (-x) := by
    rw [← Real.exp_nat_mul,mul_neg,mul_div_cancel₀ _ hn'.ne']
  refine ⟨pow_nonneg hx _, ?_, ?_⟩ <;> rw [← e]
  · apply pow_le_pow_left₀ hx
    rw [sub_eq_neg_add]
    exact Real.add_one_le_exp _
  · apply pow_le_pow_left₀ (Real.exp_pos _).le
    rw [Real.exp_neg]
    exact inv_anti₀ (by positivity) (by rw [add_comm]; exact Real.add_one_le_exp _)

private theorem stage_exp {x : ℝ} {a : Box} (h : a.Has x) (h0 : 0 ≤ x)
    (h1 : x ≤ ((2^21 : ℕ) : ℝ)) :
    (stage a).Has ((x+1/2)*Real.exp (-x)/2) := by
  have hy := h.byNat (show 0 < 2^21 by decide)
  have hl := squares_has (Box.one_has.sub hy) 21
  have hi : (K:ℝ) ≤ (1 + x / ((2^21 : ℕ) : ℝ)) * K := by
    exact le_mul_of_one_le_left K_real.le (le_add_of_nonneg_right (by positivity))
  have hu := squares_has ((Box.one_has.add hy).inv K_pos hi) 21
  obtain ⟨hn,hl',hu'⟩ := exp_bounds (by decide) h0 h1
  have hm := (hl.lo (c := 0) (by rw [Nat.cast_zero]; exact mul_nonneg hn K_real.le)).trans
    (mul_le_mul_of_nonneg_right hl' K_real.le)
  have hn' := (mul_le_mul_of_nonneg_right hu' K_real.le).trans hu.hi
  have hE := Box.bracket_has hm hn'
  have hs := ((h.add (Box.one_has.byNat (show 0 < 2 by decide))).mul hE).byNat
    (show 0 < 2 by decide)
  rw [Nat.cast_ofNat] at hs
  exact hs

def remaining (r : ℝ) : ℝ :=
  ((2*(1-r))^2+(2*(1-r))^3/2)*weight r/2

theorem remaining_cont : Continuous remaining := by
  have := weight_cont
  delta remaining
  fun_prop

theorem remaining_eq {r : ℝ} (hr : r < 1) :
    remaining r = ((2*(1-r))⁻¹ + 1/2) * Real.exp (-(2*(1-r))⁻¹) / 2 := by
  have hp : 0 < 1-r := by linarith
  rw [remaining,weight_eq hr]
  delta Submission.Lib.CliffordWindow.rho
  field_simp

theorem remaining_deriv {r : ℝ} (hr : r < 1) :
    HasDerivAt remaining (-(r*weight r)) r := by
  have hn : 2*(1-r) ≠ 0 := by linarith
  have hp : 0 < 1-r := by linarith
  have hd := (((hasDerivAt_id' r).const_sub 1).const_mul 2).fun_inv hn
  apply HasDerivAt.congr_of_eventuallyEq (f := fun s : ℝ =>
    ((2*(1-s))⁻¹ + 1/2) * Real.exp (-(2*(1-s))⁻¹) / 2)
  · convert! (((hd.add_const (1/2)).fun_mul hd.fun_neg.exp).div_const 2) using 1
    rw [weight_eq hr]
    delta Submission.Lib.CliffordWindow.rho
    field_simp
    ring
  · filter_upwards [gt_mem_nhds hr] with s hs
    exact remaining_eq hs

theorem weight_integral {a b : ℝ} (hab : a ≤ b) (hb : b ≤ 1) :
    (∫ r in Ioo a b, r*weight r) = remaining a - remaining b := by
  have hc : Continuous (fun r => r*weight r) := continuous_id.mul weight_cont
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f' := fun r => -(r*weight r)) hab remaining_cont.continuousOn
    (fun r hr => remaining_deriv (hr.2.trans_le hb)) (hc.neg.intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo,integral_neg] at h
  rw [← neg_sub, ← h, neg_neg]

private theorem point_frac {a d : ℕ} (hd : 0 < d) : (frac a a d).Has ((a:ℝ)/d) := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  obtain ⟨l,u⟩ := Box.round_bounds (a*K) d hd
  rw [Nat.cast_mul] at l u
  apply Box.bracket_has
  · rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hd').mpr l
  · rw [div_mul_eq_mul_div,Nat.cast_add,Nat.cast_one]
    exact (div_le_iff₀ hd').mpr u

theorem tail_has {n i : ℕ} (hn : 0 < n) (hmax : n ≤ 4194304) (hi : i ≤ n) :
    (tail n i).Has (remaining ((i:ℝ)/n)) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rcases hi.eq_or_lt with h|h
  · subst i
    rw [tail,ite_eq_right (lt_irrefl _),div_self hn'.ne',remaining]
    simpa using Box.zero_has
  have hd : 0 < 2*(n-i) := by omega
  have hd' : (0:ℝ) < ↑(2*(n-i) : ℕ) := by exact_mod_cast hd
  have hb := point_frac (a := n) hd
  have hl : (n:ℝ) / ↑(2*(n-i) : ℕ) ≤ ↑(2^21 : ℕ) := by
    rw [div_le_iff₀ hd']
    exact_mod_cast (show n ≤ 2^21*(2*(n-i)) by omega)
  have he := stage_exp hb (by positivity) hl
  have hr : (i:ℝ)/n < 1 := (div_lt_one hn').mpr (by exact_mod_cast h)
  have heq : (2*(1-(i:ℝ)/n))⁻¹ = (n:ℝ)/↑(2*(n-i) : ℕ) := by
    rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub h.le]
    field_simp
  rw [tail,ite_eq_left h,remaining_eq hr,heq]
  exact he

/-- The mass factor in step encloses the integral over this whole cell,
including the last cell against the outer boundary. -/
theorem weight_has {n i : ℕ} (hmax : n ≤ 4194304) (hi : i < n) :
    ((tail n i).sub (tail n (i+1))).Has (∫ r in Ioo ((i:ℝ)/n) ((i+1:ℝ)/n), r*weight r) := by
  have hn : 0 < n := by omega
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [weight_integral (div_le_div_of_nonneg_right (by linarith) hn'.le)
    ((div_le_one hn').mpr (by exact_mod_cast hi))]
  simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_succ] using
    (tail_has hn hmax hi.le).sub (tail_has hn hmax (Nat.succ_le_of_lt hi))

end Submission.Lib.CliffordNegative
