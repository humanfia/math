import Submission.Obl.Root.Definitions
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
noncomputable section

open Filter

namespace Submission.Obl.Root

noncomputable def pointerEquiv (t : ℕ) : (Fin (2 * t) → Bool) ≃ Fin (4 ^ t) :=
  Fintype.equivOfCardEq (by
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    rw [pow_mul]
    norm_num)

lemma layout_pos (t N S : ℕ) : 1 ≤ Fintype.card (Layout t N S) := by
  apply Nat.succ_le_of_lt
  apply Fintype.card_pos_iff.mpr
  exact ⟨Sum.inl (⟨0, by positivity⟩, ⟨0, by positivity⟩)⟩

lemma exp_over_poly (d s : ℝ) (hd : 0 < d) :
    Tendsto (fun t : ℕ => Real.exp (d * (t : ℝ)) / ((t : ℝ) + 1) ^ s)
      atTop atTop := by
  have ht : Tendsto (fun t : ℕ => (t : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have h := ((tendsto_exp_mul_div_rpow_atTop s d hd).comp ht).const_mul_atTop
    (Real.exp_pos (-d))
  convert h using 1
  ext t
  dsimp only [Function.comp_apply]
  rw [← mul_div_assoc, ← Real.exp_add]
  congr 2
  ring

lemma natpow_eq_exp (x : ℝ) (hx : 0 < x) (t : ℕ) :
    x ^ t = Real.exp (Real.log x * (t : ℝ)) := by
  rw [mul_comm, Real.exp_nat_mul, Real.exp_log hx]

lemma rpow_natpow_eq_exp (x p : ℝ) (hx : 0 < x) (t : ℕ) :
    (x ^ t) ^ p = Real.exp (p * Real.log x * (t : ℝ)) := by
  rw [Real.rpow_def_of_pos (pow_pos hx t), Real.log_pow]
  congr 1
  ring

lemma budget_tendsto (p : ℝ) (hp : 0 < p) :
    Tendsto (fun t : ℕ => ((4 : ℝ) ^ t) ^ p / ((t : ℝ) + 1) ^ 2)
      atTop atTop := by
  simpa only [rpow_natpow_eq_exp 4 p (by norm_num), Real.rpow_two] using
    exp_over_poly (p * Real.log 4) 2 (mul_pos hp (Real.log_pos (by norm_num)))

lemma ratio_tendsto (a p : ℝ) (K b : ℕ) (hgap : a < 2 * (1 + p)) :
    Tendsto (fun t : ℕ =>
      ((4 : ℝ) ^ t * (((4 : ℝ) ^ t) ^ p / ((t : ℝ) + 1) ^ 2)) /
      (((K : ℝ) + 1) * (2 : ℝ) ^ t * ((t : ℝ) + 1) ^ b) ^ a)
      atTop atTop := by
  let d := (1 + p) * Real.log 4 - a * Real.log 2
  have hlog : Real.log 4 = 2 * Real.log 2 := by
    have := Real.log_pow (2 : ℝ) 2
    norm_num at this
    exact this
  have hd : 0 < d := by
    dsimp [d]
    rw [hlog]
    have h2 := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
    nlinarith [mul_pos (sub_pos.mpr hgap) h2]
  have h := (exp_over_poly d (2 + (b : ℝ) * a) hd).const_mul_atTop
    (show 0 < 1 / ((K : ℝ) + 1) ^ a by positivity)
  convert h using 1
  ext t
  have hK : 0 < (K : ℝ) + 1 := by positivity
  have ht : 0 < (t : ℝ) + 1 := by positivity
  rw [Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity)]
  rw [rpow_natpow_eq_exp 4 p (by norm_num),
    rpow_natpow_eq_exp 2 a (by norm_num), natpow_eq_exp 4 (by norm_num)]
  rw [← Real.rpow_natCast ((t : ℝ) + 1) b, ← Real.rpow_mul ht.le]
  rw [Real.rpow_def_of_pos hK a, natpow_eq_exp ((t : ℝ) + 1) ht 2,
    Real.rpow_def_of_pos ht ((b : ℝ) * a),
    Real.rpow_def_of_pos ht (2 + (b : ℝ) * a)]
  simp only [div_eq_mul_inv, one_mul, ← Real.exp_neg, ← Real.exp_add]
  congr 1
  dsimp [d]
  ring

lemma choose_order (a : ℝ) (ha : a < 4) :
    ∃ k : ℕ, a < 2 * (1 + (1 - 1 / (k + 2 : ℝ))) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / (4 - a))
  have hpos : 0 < 4 - a := by linarith
  have hkpos : 0 < (k + 2 : ℝ) := by positivity
  have hx : 2 / (4 - a) < (k + 2 : ℝ) := by
    exact hk.trans (by linarith)
  have hx' : 2 < (k + 2 : ℝ) * (4 - a) := (div_lt_iff₀ hpos).mp hx
  refine ⟨k, ?_⟩
  have hdiv : 2 / (k + 2 : ℝ) < 4 - a :=
    (div_lt_iff₀ hkpos).mpr (by nlinarith)
  have heq : 2 * (1 + (1 - 1 / (k + 2 : ℝ))) = 4 - 2 / (k + 2 : ℝ) := by ring
  rw [heq]
  linarith

lemma scale_exists (k K b t0 : ℕ) (a C : ℝ)
    (hgap : a < 2 * (1 + (1 - 1 / (k + 2 : ℝ)))) :
    ∃ t : ℕ, t0 ≤ t ∧ 1 ≤ t ∧ 1 ≤ lowerBudget k t ∧
      lowerBudget k t ≤ 4 ^ t ∧
      C * (((K : ℝ) + 1) * (2 : ℝ) ^ t * ((t : ℝ) + 1) ^ b) ^ a <
        (4 : ℝ) ^ t * (lowerBudget k t : ℝ) / 100 := by
  let p : ℝ := 1 - 1 / (k + 2 : ℝ)
  have hp : 0 < p := by
    dsimp [p]
    have hden : (1 : ℝ) < k + 2 := by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    have hi : 1 / (k + 2 : ℝ) < 1 :=
      (div_lt_iff₀ (by positivity : 0 < (k + 2 : ℝ))).mpr (by simpa using hden)
    linarith
  have hp1 : p ≤ 1 := by
    dsimp [p]
    have hi : 0 ≤ 1 / (k + 2 : ℝ) := by positivity
    linarith
  have hu := (budget_tendsto p hp).eventually (eventually_ge_atTop (2 : ℝ))
  have hr := (ratio_tendsto a p K b hgap).eventually (eventually_gt_atTop (200 * C))
  obtain ⟨t, ht0, ht1, hut, hrt⟩ :=
    ((eventually_ge_atTop t0).and
      ((eventually_ge_atTop 1).and (hu.and hr))).exists
  refine ⟨t, ht0, ht1, ?_, ?_, ?_⟩
  · exact (Nat.one_le_floor_iff _).mpr (by linarith)
  · apply Nat.floor_le_of_le
    have hm : (1 : ℝ) ≤ (4 : ℝ) ^ t := one_le_pow₀ (by norm_num)
    have hpow : ((4 : ℝ) ^ t) ^ p ≤ (4 : ℝ) ^ t := by
      simpa using Real.rpow_le_rpow_of_exponent_le hm hp1
    have ht : (1 : ℝ) ≤ ((t : ℝ) + 1) ^ 2 := one_le_pow₀ (by
      have ht0 : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
      linarith)
    have hdivle : ((4 : ℝ) ^ t) ^ p / ((t : ℝ) + 1) ^ 2 ≤ ((4 : ℝ) ^ t) ^ p :=
      div_le_self (Real.rpow_nonneg (by positivity : 0 ≤ (4 : ℝ) ^ t) p) ht
    simpa only [Nat.cast_pow, Nat.cast_ofNat, p] using (hdivle.trans hpow)
  · have hf : ((4 : ℝ) ^ t) ^ p / ((t : ℝ) + 1) ^ 2 / 2 ≤
        (lowerBudget k t : ℝ) := by
      have hf := Nat.lt_floor_add_one
        (((4 : ℝ) ^ t) ^ p / ((t : ℝ) + 1) ^ 2)
      change ((4 : ℝ) ^ t) ^ p / ((t : ℝ) + 1) ^ 2 <
        (lowerBudget k t : ℝ) + 1 at hf
      linarith
    have hq : 0 < (((K : ℝ) + 1) * (2 : ℝ) ^ t * ((t : ℝ) + 1) ^ b) ^ a :=
      Real.rpow_pos_of_pos (by positivity) _
    have hrt' := (lt_div_iff₀ hq).mp hrt
    have hm : 0 ≤ (4 : ℝ) ^ t := by positivity
    have hmul := mul_le_mul_of_nonneg_left hf hm
    nlinarith

lemma nat_div_lt_real {m d R : ℕ} (hd : 0 < d) (h : m / d < R) :
    (m : ℝ) / d < R := by
  have h' : m < R * d := (Nat.div_lt_iff_lt_mul hd).mp h
  have hr : (m : ℝ) < (R : ℝ) * (d : ℝ) := by exact_mod_cast h'
  exact (div_lt_iff₀ (by exact_mod_cast hd)).mpr hr

end Submission.Obl.Root
