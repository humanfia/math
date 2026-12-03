import Mathlib
import ChallengeDeps
import Submission.Obl.Quartic__forrelation_integer_program.Construction
set_option linter.unusedVariables false

/-!
# `Submission.Quartic.forrelation_integer_program`

A vector butterfly network computes the exact integer numerator. It has
`(k + 2) * (2 * t) + (k + 1)` layers, each containing `4 ^ t` operations.
The layer compiler bounds every wire by two to the number of layers;
`A = 3 * (k + 2)` gives both bounds in the frozen statement.
-/

open Submission.Obl.Quartic__forrelation_integer_program

theorem Submission.Quartic.forrelation_integer_program : ∀ k : ℕ, ∃ A : ℕ, 1 ≤ A ∧ ∀ t : ℕ, ∃ (s : ℕ) (op : Fin s → Fin 4) (left right : Fin s → Fin (((k + 2) * (4 ^ t)) + s)) (control : Fin s → Fin ((k + 2) * (4 ^ t))) (out : Fin (((k + 2) * (4 ^ t)) + s)) (v : (Fin ((k + 2) * (4 ^ t)) → Bool) → Fin (((k + 2) * (4 ^ t)) + s) → ℤ), s ≤ A * (4 ^ t) * (t + 1) ∧ ((∀ j : Fin s, (left j).val < ((k + 2) * (4 ^ t)) + j.val) ∧ (∀ j : Fin s, (right j).val < ((k + 2) * (4 ^ t)) + j.val) ∧ (∀ (a : Fin ((k + 2) * (4 ^ t)) → Bool) (i : Fin ((k + 2) * (4 ^ t))), v a (Fin.castAdd s i) = (if a i then (-1 : ℤ) else 1)) ∧ (∀ (a : Fin ((k + 2) * (4 ^ t)) → Bool) (j : Fin s), v a (Fin.natAdd ((k + 2) * (4 ^ t)) j) = (if op j = 0 then v a (left j) + v a (right j) else if op j = 1 then v a (left j) - v a (right j) else if op j = 2 then (if a (control j) then -v a (left j) else v a (left j)) else 1))) ∧ (∀ (a : Fin ((k + 2) * (4 ^ t)) → Bool) (i : Fin (((k + 2) * (4 ^ t)) + s)), |v a i| < (2 : ℤ) ^ (A * (t + 1))) ∧ ∀ a : Fin ((k + 2) * (4 ^ t)) → Bool, v a out = (fun a => (∑ p : Fin (k + 2) → Fin (4 ^ t), (∏ h : Fin (k + 2), if a (finProdFinEquiv (h, p h)) then (-1 : ℤ) else 1) * (∏ h : Fin (k + 1), ∏ b : Fin (2 * t), if (p h.castSucc).val.testBit b.val && (p h.succ).val.testBit b.val then (-1 : ℤ) else 1))) a := by
  intro k
  refine ⟨3 * (k + 2), by omega, ?_⟩
  intro t
  let n := (k + 2) * (4 ^ t)
  let P := integerProgram k t
  have hd : (k + 2) * (2 * t) + (k + 1) < 3 * (k + 2) * (t + 1) := by
    nlinarith
  have hs : P.size ≤ 3 * (k + 2) * (4 ^ t) * (t + 1) := by
    rw [P.size_eq]
    calc
      _ ≤ (3 * (k + 2) * (t + 1)) * (4 ^ t) := Nat.mul_le_mul_right _ hd.le
      _ = _ := by ring
  let left : Fin P.size → Fin (n + P.size) := fun j =>
    ⟨(P.instruction j.val).left, by
      have := P.left_lt j.val j.isLt
      omega⟩
  let right : Fin P.size → Fin (n + P.size) := fun j =>
    ⟨(P.instruction j.val).right, by
      have := P.right_lt j.val j.isLt
      omega⟩
  refine ⟨P.size, (fun j => (P.instruction j.val).op), left, right,
    (fun j => (P.instruction j.val).control),
    ⟨P.output (fun _ => false), P.output_lt _⟩,
    (fun a i => P.value a i.val), hs, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro j
    exact P.left_lt j.val j.isLt
  · intro j
    exact P.right_lt j.val j.isLt
  · intro a i
    exact P.input_eq a i
  · intro a j
    exact P.gate_eq a j.val j.isLt
  · intro a i
    exact (P.value_le a i.val i.isLt).trans_lt
      (pow_lt_pow_right₀ (by norm_num : (1 : ℤ) < 2) hd)
  · intro a
    exact integerProgram_output k t a
