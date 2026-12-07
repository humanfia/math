import Submission.Obl.Quartic__forrelation_easy.CircuitRecovery
import Submission.Obl.Quartic__forrelation_easy.CircuitExport
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Submission.Obl.Quartic__forrelation_easy

open Submission.Lib.BooleanCircuit
open Submission.Lib.BooleanCircuit.Network
open BooleanWords

/-- One universal constant absorbs the word width, program and final comparisons. -/
theorem compiler_size_budget (n s L r h T G : ℕ) (hL : 1 ≤ L)
    (hT : T ≤ n * (L + r + h + 2) + s * (15 * (L + r + h + 2) + 3))
    (hG : G = T + (35 * (L + r + h + 2) + 19)) :
    G ≤ 128 * (n + s + 1) * (L + r + h + 1) := by
  let w := L + r + h + 2
  have hw : 1 ≤ w := by dsimp [w]; omega
  have hw' : w ≤ 2 * (L + r + h + 1) := by dsimp [w]; omega
  have hinst : 15 * w + 3 ≤ 18 * w := by omega
  have hT' : T ≤ 18 * (n + s) * w := by
    calc
      T ≤ n * w + s * (15 * w + 3) := hT
      _ ≤ n * (18 * w) + s * (18 * w) :=
        Nat.add_le_add (Nat.mul_le_mul_left n (by omega)) (Nat.mul_le_mul_left s hinst)
      _ = _ := by ring
  calc
    G = T + (35 * w + 19) := hG
    _ ≤ 18 * (n + s) * w + 54 * w := Nat.add_le_add hT' (by omega)
    _ = (18 * (n + s) + 54) * w := by ring
    _ ≤ (54 * (n + s + 1)) * w := Nat.mul_le_mul_right w (by omega)
    _ ≤ (54 * (n + s + 1)) * (2 * (L + r + h + 1)) := Nat.mul_le_mul_left _ hw'
    _ = 108 * (n + s + 1) * (L + r + h + 1) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))

/-- Bounded integer straight-line programs have linear-width binary circuits
computing the exact promise flag and its answer. -/
theorem bounded_integer_boolean_compiler :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ (n s L r h : ℕ), 1 ≤ n → 1 ≤ L →
    ∀ (op : Fin s → Fin 4) (left right : Fin s → Fin (n + s))
      (control : Fin s → Fin n) (out : Fin (n + s))
      (v : (Fin n → Bool) → Fin (n + s) → ℤ),
    ((∀ j : Fin s, (left j).val < n + j.val) ∧
      (∀ j : Fin s, (right j).val < n + j.val) ∧
      (∀ (a : Fin n → Bool) (i : Fin n),
        v a (Fin.castAdd s i) = (if a i then (-1 : ℤ) else 1)) ∧
      (∀ (a : Fin n → Bool) (j : Fin s), v a (Fin.natAdd n j) =
        (if op j = 0 then v a (left j) + v a (right j)
        else if op j = 1 then v a (left j) - v a (right j)
        else if op j = 2 then (if a (control j) then -v a (left j) else v a (left j))
        else 1))) →
    (∀ (a : Fin n → Bool) (i : Fin (n + s)), |v a i| < (2 : ℤ) ^ L) →
    ∃ (G : ℕ) (opB : Fin G → Bool → Bool → Bool)
      (leftB rightB : Fin G → Fin (n + G)) (domain answer : Fin (n + G))
      (e : (Fin n → Bool) → Fin (n + G) → Bool),
      G ≤ C * (n + s + 1) * (L + r + h + 1) ∧
      ((∀ j : Fin G, (leftB j).val < n + j.val) ∧
        (∀ j : Fin G, (rightB j).val < n + j.val) ∧
        (∀ (a : Fin n → Bool) (i : Fin n), e a (Fin.castAdd G i) = a i) ∧
        (∀ (a : Fin n → Bool) (j : Fin G),
          e a (Fin.natAdd n j) = opB j (e a (leftB j)) (e a (rightB j)))) ∧
      ∀ (a : Fin n → Bool) (b : Bool),
        (fun a => if (2 : ℤ) ^ r ≤ (2 : ℤ) ^ h * v a out then some true
          else if (2 : ℤ) ^ (h + 1) * |v a out| ≤ (2 : ℤ) ^ r then some false else none) a = some b ↔
          e a domain = true ∧ e a answer = b := by
  refine ⟨128, by decide, ?_⟩
  intro n s L r h hn hL op left right control out v hspec hbound
  rcases hspec with ⟨hleft, hright, hinput, hgate⟩
  let table : IntegerTable n s := ⟨op, left, right, control, hleft, hright⟩
  let w := L + r + h + 2
  have hw : 0 < w := by dsimp [w]; omega
  have hwidth : L + h + 1 ≤ w - 1 := by dsimp [w]; omega
  have hr : r < w - 1 := by dsimp [w]; omega
  have hg : ∀ a j, v a (Fin.natAdd n j) =
      BooleanInstruction.operation (table.tag j) (v a (table.left j))
        (v a (table.right j)) (a (table.control j)) := by
    simpa only [table, BooleanInstruction.operation] using hgate
  obtain ⟨N, hN, hvalues⟩ := table.compile (by omega) v hinput hg w
  let address : Fin w → Fin (n + (n + s) * w) :=
    fun b => Fin.natAdd n (finProdFinEquiv (out, b))
  let seed : Fin (n + (n + s) * w) := Fin.castAdd ((n + s) * w) ⟨0, by omega⟩
  let B := N.retain.comp (BooleanClassifier.program hw address seed r h)
  have hB : B.size ≤ 128 * (n + s + 1) * (L + r + h + 1) := by
    apply compiler_size_budget n s L r h N.size B.size hL hN
    simp only [B, size_comp, size_retain, BooleanClassifier.size_program]
    rfl
  have houtputs : ∀ (a : Fin n → Bool) (b : Bool),
      (if (2 : ℤ) ^ r ≤ (2 : ℤ) ^ h * v a out then some true
      else if (2 : ℤ) ^ (h + 1) * |v a out| ≤ (2 : ℤ) ^ r then some false else none) = some b ↔
      B.eval a 0 = true ∧ B.eval a 1 = b := by
    intro a b
    have ha : Fin.append a (N.eval a) ∘ address = bits (v a out : BitVec w) := by
      ext bit
      simpa only [Function.comp_apply, address, Fin.append_right] using hvalues a out bit
    rw [← BooleanRecovery.promise_eq_integer hw hwidth hr (v a out) (hbound a out)]
    simpa only [B, eval_comp, eval_retain] using
      BooleanClassifier.verifies_promise hw address seed r h (Fin.append a (N.eval a))
        (v a out : BitVec w) ha b
  refine ⟨B.size, (fun j => (B.circuit.instruction j).1),
    (fun j => (B.circuit.instruction j).2.1), (fun j => (B.circuit.instruction j).2.2),
    B.output 0, B.output 1, B.circuit.values, hB, ?_, ?_⟩
  · exact ⟨fun j => (Circuit.instruction_before B.circuit j).1,
      fun j => (Circuit.instruction_before B.circuit j).2,
      fun a i => Submission.Lib.BooleanCircuit.Circuit.values_input B.circuit a i,
      fun a j => Circuit.values_instruction B.circuit a j⟩
  · intro a b
    exact houtputs a b

end Submission.Obl.Quartic__forrelation_easy
