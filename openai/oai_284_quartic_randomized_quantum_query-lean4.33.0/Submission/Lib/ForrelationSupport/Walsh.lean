/-
Adapted from: here:o001
Checked workspace proofs by sessions x0011, x0018 and x0021.
-/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Real.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.NormNum

namespace Submission.Lib.ForrelationSupport

/-- Convert a bit to the sign convention used by the frozen Forrelation form. -/
def bitSign (b : Bool) : ℝ := if b then -1 else 1

theorem bitSign_sq (b : Bool) : bitSign b ^ 2 = 1 := by
  cases b <;> norm_num [bitSign]

theorem bitSign_mul_self (b : Bool) : bitSign b * bitSign b = 1 := by
  simpa only [pow_two] using bitSign_sq b

theorem bitSign_abs (b : Bool) : |bitSign b| = 1 := by
  cases b <;> norm_num [bitSign]

theorem bitSign_xor (b c : Bool) : bitSign (xor b c) = bitSign b * bitSign c := by
  cases b <;> cases c <;> norm_num [bitSign]

/-- The finite Boolean word represented by the low `n` bits. -/
def bitWord (n : ℕ) (i : Fin (2 ^ n)) : Fin n → Bool :=
  fun b => i.val.testBit b.val

theorem bitWord_injective (n : ℕ) : Function.Injective (bitWord n) := by
  intro i j hij
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < n
  · exact congrFun hij ⟨b, hb⟩
  · have hnb : n ≤ b := Nat.le_of_not_gt hb
    have hp : 2 ^ n ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hnb
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le i.isLt hp),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le j.isLt hp)]

/-- Numbering Boolean words by their binary values. -/
noncomputable def bitWordEquiv (n : ℕ) : Fin (2 ^ n) ≃ (Fin n → Bool) :=
  Equiv.ofBijective (bitWord n)
    ((Fintype.bijective_iff_injective_and_card _).2
      ⟨bitWord_injective n, by simp⟩)

/-- The unnormalized Walsh kernel on a Boolean cube. -/
def wordWalsh {ι : Type*} [Fintype ι] (x y : ι → Bool) : ℝ :=
  ∏ b, bitSign (x b && y b)

theorem wordWalsh_comm {ι : Type*} [Fintype ι] (x y : ι → Bool) :
    wordWalsh x y = wordWalsh y x := by
  simp only [wordWalsh, Bool.and_comm]

theorem wordWalsh_sq {ι : Type*} [Fintype ι] (x y : ι → Bool) :
    wordWalsh x y ^ 2 = 1 := by
  simp only [wordWalsh, ← Finset.prod_pow, bitSign_sq, Finset.prod_const_one]

theorem wordWalsh_orthogonality {ι : Type*} [Fintype ι] [DecidableEq ι] (y z : ι → Bool) :
    (∑ x : ι → Bool, wordWalsh x y * wordWalsh x z) =
      if y = z then (2 : ℝ) ^ Fintype.card ι else 0 := by
  classical
  have hfactor (b : ι) :
      (∑ c : Bool, bitSign (c && y b) * bitSign (c && z b)) =
        if y b = z b then 2 else 0 := by
    cases hy : y b <;> cases hz : z b <;> norm_num [bitSign, hy, hz, Fintype.sum_bool]
  calc
    (∑ x : ι → Bool, wordWalsh x y * wordWalsh x z) =
        ∏ b, ∑ c : Bool, bitSign (c && y b) * bitSign (c && z b) := by
      simp only [wordWalsh, ← Finset.prod_mul_distrib]
      exact (Fintype.prod_sum (fun (b : ι) (c : Bool) =>
        bitSign (c && y b) * bitSign (c && z b))).symm
    _ = ∏ b : ι, if y b = z b then (2 : ℝ) else 0 := by
      simp only [hfactor]
    _ = if y = z then (2 : ℝ) ^ Fintype.card ι else 0 := by
      split_ifs with h
      · simp [h]
      · obtain ⟨b, hb⟩ : ∃ b, y b ≠ z b := Function.ne_iff.mp h
        apply Finset.prod_eq_zero (Finset.mem_univ b)
        simp [hb]

/-- The unnormalized Walsh kernel with the numeric indexing in the obligation. -/
def walshKernel (t : ℕ) (i j : Fin (4 ^ t)) : ℝ :=
  ∏ b : Fin (2 * t), bitSign (i.val.testBit b.val && j.val.testBit b.val)

theorem four_pow_eq_two_pow (t : ℕ) : (4 : ℕ) ^ t = 2 ^ (2 * t) := by
  rw [pow_mul]
  norm_num

/-- The same bit-word equivalence at the problem's powers-of-four dimensions. -/
noncomputable def fourBitWordEquiv (t : ℕ) : Fin (4 ^ t) ≃ (Fin (2 * t) → Bool) :=
  (finCongr (four_pow_eq_two_pow t)).trans (bitWordEquiv (2 * t))

theorem fourBitWordEquiv_apply (t : ℕ) (i : Fin (4 ^ t)) (b : Fin (2 * t)) :
    fourBitWordEquiv t i b = i.val.testBit b.val := rfl

theorem walshKernel_eq_wordWalsh (t : ℕ) (i j : Fin (4 ^ t)) :
    walshKernel t i j = wordWalsh (fourBitWordEquiv t i) (fourBitWordEquiv t j) := rfl

theorem walshKernel_comm (t : ℕ) (i j : Fin (4 ^ t)) : walshKernel t i j = walshKernel t j i := by
  simp only [walshKernel, Bool.and_comm]

theorem walshKernel_sq (t : ℕ) (i j : Fin (4 ^ t)) : walshKernel t i j ^ 2 = 1 := by
  exact wordWalsh_sq _ _

theorem walshKernel_orthogonality (t : ℕ) (i j : Fin (4 ^ t)) :
    (∑ p : Fin (4 ^ t), walshKernel t p i * walshKernel t p j) =
      if i = j then (4 : ℝ) ^ t else 0 := by
  classical
  rw [show (∑ p : Fin (4 ^ t), walshKernel t p i * walshKernel t p j) =
      ∑ x : Fin (2 * t) → Bool,
        wordWalsh x (fourBitWordEquiv t i) * wordWalsh x (fourBitWordEquiv t j) from
    Fintype.sum_equiv (fourBitWordEquiv t) _ _ (fun _ => rfl)]
  rw [wordWalsh_orthogonality]
  simp only [Equiv.apply_eq_iff_eq, Fintype.card_fin]
  congr 1
  rw [pow_mul]
  norm_num

end Submission.Lib.ForrelationSupport
