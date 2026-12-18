import Submission.Lib.CliffordBernsteinFit.Arithmetic

/-! # Recovering signed coefficients from the large integer evaluation -/

open Finset
set_option autoImplicit false
set_option exponentiation.threshold 1024
set_option maxRecDepth 4000
namespace Submission.Lib.CliffordBernsteinFit

def code (a : ℕ → ℤ) (n : ℕ) : ℤ := ∑ i ∈ range n, a i * (R:ℤ)^i

variable {a : ℕ → ℤ} {i n : ℕ}

theorem tail_bound (h : ∀ j < n, |a j| ≤ 2^520) : 2*|code a n| < (R:ℤ)^n := by
  have hR : (2:ℤ)*2^520 + 1 ≤ R := by norm_num [R]
  have hr : 0 < (R:ℤ) := by norm_num [R]
  induction n with
  | zero => unfold code; simp
  | succ n ih =>
    have hl := ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
    rw [show code a (n+1) = code a n + a n * (R:ℤ)^n by unfold code; rw [sum_range_succ]]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num))
    rw [abs_mul,abs_of_pos (pow_pos hr n),pow_succ]
    linarith only [hl, mul_le_mul_of_nonneg_right hR (pow_pos hr n).le,
      mul_le_mul_of_nonneg_right (h n (Nat.lt_succ_self _)) (pow_pos hr n).le]

theorem digit_code (hi : i < n) (h : ∀ j < n, |a j| ≤ 2^520) :
    digit (code a n) i = a i := by
  have hd : (R:ℤ)^(i+1) ∣ ∑ j ∈ Ico (i+1) n, a j * (R:ℤ)^j :=
    dvd_sum fun j hj => dvd_mul_of_dvd_right (pow_dvd_pow _ (mem_Ico.mp hj).1) _
  obtain ⟨t,ht⟩ := hd
  have hc : code a n = code a i + a i*(R:ℤ)^i + (R:ℤ)^(i+1) * t := by
    unfold code
    rw [← sum_range_add_sum_Ico _ hi, ht,sum_range_succ]
  have hl := tail_bound (a := a) (n := i) (fun j hj => h j (hj.trans hi))
  have hr : (0:ℤ) < R := by norm_num [R]
  have he : 2*code a n + (R:ℤ)^i =
      (2*code a i+(R:ℤ)^i) + (a i+t*R)*(2*(R:ℤ)^i) := by
    rw [hc,pow_succ]
    ring
  have h₀ : (2*code a i+(R:ℤ)^i) / (2*(R:ℤ)^i) = 0 :=
    Int.ediv_eq_zero_of_lt (by linarith [neg_le_abs (code a i)])
      (by linarith [le_abs_self (code a i)])
  unfold digit
  dsimp only
  rw [Nat.cast_pow,he,Int.add_mul_ediv_right _ _ (by positivity),h₀,zero_add,add_right_comm,
    Int.add_mul_emod_self_right]
  have hb := abs_le.mp (h i hi)
  have hm : 0 ≤ a i + ↑(R/2) ∧ a i + ↑(R/2) < (R:ℤ) := by
    norm_num [R]
    constructor <;> linarith
  rw [Int.emod_eq_of_lt hm.1 hm.2,add_sub_cancel_right]

end Submission.Lib.CliffordBernsteinFit
