import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false

namespace Submission.Obl.Quartic__tournament

noncomputable def rounds (m : ℕ) : ℕ :=
  Nat.ceil (Real.log (1000 * (m : ℝ)) / Real.log 2)

noncomputable def scale (m : ℕ) : ℕ := Nat.ceil (Real.sqrt (m : ℝ))

lemma rounds_pos (m : ℕ) (hm : 2 ≤ m) : 1 ≤ rounds m := by
  apply Nat.one_le_ceil_iff.mpr
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  exact div_pos (Real.log_pos (by linarith)) (Real.log_pos (by norm_num))

lemma rounds_power (m : ℕ) (hm : 2 ≤ m) :
    (1000 : ℝ) * m ≤ (2 : ℝ) ^ rounds m := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hp : (0 : ℝ) < 1000 * m := by positivity
  have hl : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have h := (div_le_iff₀ hl).mp (Nat.le_ceil (Real.log (1000 * (m : ℝ)) / Real.log 2))
  calc
    (1000 : ℝ) * m = Real.exp (Real.log (1000 * (m : ℝ))) := (Real.exp_log hp).symm
    _ ≤ Real.exp ((rounds m : ℝ) * Real.log 2) := Real.exp_le_exp.mpr h
    _ = (2 : ℝ) ^ rounds m := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]

lemma rounds_bound (m : ℕ) (hm : 2 ≤ m) :
    ((rounds m : ℝ) + 1) ≤ 2000 * (1 + Real.log (m : ℝ)) := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hlm := Real.log_natCast_nonneg m
  have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
    rw [Real.log_inv] at h
    norm_num at h
    linarith
  have hl2p : (0 : ℝ) < Real.log 2 := by linarith
  have h1000 : Real.log (1000 : ℝ) ≤ 999 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1000)
    norm_num at h ⊢
    exact h
  have hlog : Real.log (1000 * (m : ℝ)) = Real.log 1000 + Real.log (m : ℝ) :=
    Real.log_mul (by norm_num) (ne_of_gt hm0)
  have hratio : Real.log (1000 * (m : ℝ)) / Real.log 2 ≤ 2 * (999 + Real.log (m : ℝ)) := by
    apply (div_le_iff₀ hl2p).mpr
    rw [hlog]
    nlinarith [mul_nonneg (show 0 ≤ 999 + Real.log (m : ℝ) by linarith) (show 0 ≤ 2 * Real.log 2 - 1 by linarith)]
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ Real.log (1000 * (m : ℝ)) / Real.log 2 by
    exact div_nonneg (Real.log_nonneg (by linarith)) hl2p.le)
  change (rounds m : ℝ) < _ at hceil
  linarith

lemma scale_pos (m : ℕ) (hm : 2 ≤ m) : 1 ≤ scale m := by
  apply Nat.one_le_ceil_iff.mpr
  exact Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < m))

lemma scale_bound (m : ℕ) (hm : 2 ≤ m) :
    (scale m : ℝ) ≤ 2 * Real.sqrt (m : ℝ) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hs : (1 : ℝ) ≤ Real.sqrt (m : ℝ) := Real.one_le_sqrt.mpr hm'
  have h := Nat.ceil_lt_add_one (Real.sqrt_nonneg (m : ℝ))
  change (scale m : ℝ) < _ at h
  linarith

lemma cost_bound (a p e c m Q : ℕ) (hc : 1 ≤ c) (hm : 2 ≤ m)
    (hQ : Q ≤ e * rounds m * (a * (p * c * (rounds m + 1) + 1) * scale m * (rounds m + 1) + 1)) :
    (Q : ℝ) ≤ ((2 * e * (a * (p + 1) + 1) * 2000 ^ 3 : ℕ) : ℝ) *
      (c : ℝ) * Real.sqrt (m : ℝ) * (1 + Real.log (m : ℝ)) ^ 3 := by
  let T := rounds m
  let D := scale m
  have hD : 1 ≤ D := scale_pos m hm
  have hcp : 1 ≤ c * (T + 1) :=
    one_le_mul_of_one_le_of_one_le hc (by omega)
  have hprep : p * c * (T + 1) + 1 ≤ (p + 1) * c * (T + 1) := by
    nlinarith only [hcp]
  have hC : a * (p * c * (T + 1) + 1) * D * (T + 1) ≤
      a * (p + 1) * c * D * (T + 1) ^ 2 := by
    calc
      _ ≤ a * ((p + 1) * c * (T + 1)) * D * (T + 1) := by gcongr
      _ = _ := by ring
  have hunit : 1 ≤ c * D * (T + 1) ^ 2 := by
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hc hD) (one_le_pow₀ (by omega))
  have hC1 : a * (p * c * (T + 1) + 1) * D * (T + 1) + 1 ≤
      (a * (p + 1) + 1) * c * D * (T + 1) ^ 2 := by nlinarith only [hC, hunit]
  have hQ' : Q ≤ e * (a * (p + 1) + 1) * c * D * (T + 1) ^ 3 := by
    calc
      Q ≤ e * T * (a * (p * c * (T + 1) + 1) * D * (T + 1) + 1) := hQ
      _ ≤ e * (T + 1) * ((a * (p + 1) + 1) * c * D * (T + 1) ^ 2) := by gcongr; omega
      _ = _ := by ring
  have hQr : (Q : ℝ) ≤ (e : ℝ) * ((a : ℝ) * ((p : ℝ) + 1) + 1) * c * D * ((T : ℝ) + 1) ^ 3 := by
    exact_mod_cast hQ'
  have hDb : (D : ℝ) ≤ 2 * Real.sqrt (m : ℝ) := scale_bound m hm
  have hTb : (T : ℝ) + 1 ≤ 2000 * (1 + Real.log (m : ℝ)) := rounds_bound m hm
  calc
    (Q : ℝ) ≤ (e : ℝ) * ((a : ℝ) * ((p : ℝ) + 1) + 1) * c * D * ((T : ℝ) + 1) ^ 3 := hQr
    _ ≤ (e : ℝ) * ((a : ℝ) * ((p : ℝ) + 1) + 1) * c *
        (2 * Real.sqrt (m : ℝ)) * (2000 * (1 + Real.log (m : ℝ))) ^ 3 := by gcongr
    _ = _ := by push_cast; ring

end Submission.Obl.Quartic__tournament
