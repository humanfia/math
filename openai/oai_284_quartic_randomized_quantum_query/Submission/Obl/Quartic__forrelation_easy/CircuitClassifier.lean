import Submission.Obl.Quartic__forrelation_easy.CircuitInteger

set_option autoImplicit false

namespace Submission.Obl.Quartic__forrelation_easy
namespace BooleanClassifier

open Submission.Lib.BooleanCircuit
open Submission.Lib.BooleanCircuit.Network
open Submission.Obl.Quartic__forrelation_easy.Network
open BooleanWords

variable {n w : ℕ}

/-- A fixed left shift just rewires bits, using a shared zero wire. -/
def shiftWires (a : Fin w → Fin n) (zero : Fin n) (h : ℕ) : Fin w → Fin n :=
  fun i => if _hi : h ≤ i.val then a ⟨i.val - h, (Nat.sub_le _ _).trans_lt i.isLt⟩ else zero

theorem eval_shiftWires (a : Fin w → Fin n) (zero : Fin n) (h : ℕ)
    (x : Fin n → Bool) (A : BitVec w) (ha : x ∘ a = bits A) (hz : x zero = false) :
    x ∘ shiftWires a zero h = bits (A <<< h) := by
  ext i
  by_cases hi : h ≤ i.val
  · have hlt : ¬ i.val < h := Nat.not_lt.mpr hi
    simp only [shiftWires, hi, dif_pos, Function.comp_apply, bits,
      BitVec.getLsbD_shiftLeft, i.isLt, decide_true, Bool.true_and, hlt, decide_false,
      Bool.not_false]
    exact congrFun ha ⟨i.val - h, (Nat.sub_le _ _).trans_lt i.isLt⟩
  · have hlt : i.val < h := Nat.lt_of_not_ge hi
    simp [shiftWires, hi, bits, hlt, hz]

/-- The signed absolute value interpreted as a modular word. -/
def absWord (A : BitVec w) : BitVec w := if A.msb then -A else A

def high (r h : ℕ) (A : BitVec w) : Bool := !((A <<< h).slt (BitVec.twoPow w r))
def low (r h : ℕ) (A : BitVec w) : Bool :=
  !((BitVec.twoPow w r).slt (absWord A <<< (h + 1)))

def promise (r h : ℕ) (A : BitVec w) : Option Bool :=
  if high r h A then some true else if low r h A then some false else none

/-- Turn the two failure-comparison bits into domain and answer bits. -/
def finish : Network 2 2 :=
  (binary (fun a b => !(a && b)) (Fin.castAdd 1 (0 : Fin 1)) (Fin.natAdd 1 (0 : Fin 1))).pair
    (binary (fun a _ => !a) (Fin.castAdd 1 (0 : Fin 1)) (Fin.castAdd 1 (0 : Fin 1)))

@[simp] theorem size_finish : finish.size = 2 := by simp [finish]

theorem eval_finish (a b : Bool) :
    finish.eval (Fin.append (fun _ : Fin 1 => a) (fun _ : Fin 1 => b)) =
      Fin.append (fun _ : Fin 1 => !(a && b)) (fun _ : Fin 1 => !a) := by
  ext i
  refine Fin.addCases (m := 1) (n := 1) ?_ ?_ i
  · intro j
    simp only [finish, eval_pair, Fin.append_left, Fin.append_right, eval_binary]
  · intro j
    simp only [finish, eval_pair, Fin.append_left, Fin.append_right, eval_binary]

/-- A word classifier uses its sign, constant threshold and two signed comparisons. -/
def program (hw : 0 < w) (a : Fin w → Fin n) (seed : Fin n) (r h : ℕ) : Network n 2 :=
  let top : Fin w := ⟨w - 1, Nat.sub_lt hw (by decide)⟩
  let absolute := conditionalNeg a (a top) seed
  let constants' := constants (Fin.castAdd w seed) (Fin.cons false (bits (BitVec.twoPow w r)))
  let base := absolute.retain.comp constants'.retain
  let original : Fin w → Fin (n + w + (w + 1)) :=
    fun i => Fin.castAdd (w + 1) (Fin.castAdd w (a i))
  let absolute' : Fin w → Fin (n + w + (w + 1)) :=
    fun i => Fin.castAdd (w + 1) (Fin.natAdd n i)
  let zero := Fin.natAdd (n + w) (0 : Fin (w + 1))
  let threshold : Fin w → Fin (n + w + (w + 1)) := fun i => Fin.natAdd (n + w) i.succ
  let seed' := Fin.castAdd (w + 1) (Fin.castAdd w seed)
  let comparisons := (less hw (shiftWires original zero h) threshold seed').pair
    (less hw threshold (shiftWires absolute' zero (h + 1)) seed')
  base.comp (comparisons.comp finish)

@[simp] theorem size_program (hw : 0 < w) (a : Fin w → Fin n) (seed : Fin n) (r h : ℕ) :
    (program hw a seed r h).size = 35 * w + 19 := by
  simp only [program, size_comp, size_retain, size_conditionalNeg, size_constants,
    size_pair, size_less, size_finish]
  omega

/-- The classifier is correct on every encoded modular word. -/
theorem eval_program (hw : 0 < w) (a : Fin w → Fin n) (seed : Fin n) (r h : ℕ)
    (x : Fin n → Bool) (A : BitVec w) (ha : x ∘ a = bits A) :
    (program hw a seed r h).eval x =
      Fin.append (fun _ : Fin 1 => high r h A || low r h A)
        (fun _ : Fin 1 => high r h A) := by
  let top : Fin w := ⟨w - 1, Nat.sub_lt hw (by decide)⟩
  have hatop : x (a top) = A.msb := by
    exact (congrFun ha top).trans (BitVec.msb_eq_getLsbD_last A).symm
  let z := Fin.append (Fin.append x (bits (absWord A)))
    (Fin.cons false (bits (BitVec.twoPow w r)))
  let original : Fin w → Fin (n + w + (w + 1)) :=
    fun i => Fin.castAdd (w + 1) (Fin.castAdd w (a i))
  let absolute' : Fin w → Fin (n + w + (w + 1)) :=
    fun i => Fin.castAdd (w + 1) (Fin.natAdd n i)
  let zero := Fin.natAdd (n + w) (0 : Fin (w + 1))
  let threshold : Fin w → Fin (n + w + (w + 1)) := fun i => Fin.natAdd (n + w) i.succ
  let seed' := Fin.castAdd (w + 1) (Fin.castAdd w seed)
  have horiginal : z ∘ original = bits A := by
    ext i
    simpa only [z, original, Function.comp_apply, Fin.append_left] using congrFun ha i
  have habsolute : z ∘ absolute' = bits (absWord A) := by
    ext i
    simp [z, absolute']
  have hzero : z zero = false := by simp [z, zero]
  have hthreshold : z ∘ threshold = bits (BitVec.twoPow w r) := by
    ext i
    simp [z, threshold]
  have hshift := eval_shiftWires original zero h z A horiginal hzero
  have habshift := eval_shiftWires absolute' zero (h + 1) z (absWord A) habsolute hzero
  have hl1' : (less hw (shiftWires original zero h) threshold seed').eval z =
      fun _ : Fin 1 => (A <<< h).slt (BitVec.twoPow w r) := by
    ext i
    exact eval_less hw _ _ _ _ _ _ hshift hthreshold i
  have hl2' : (less hw threshold (shiftWires absolute' zero (h + 1)) seed').eval z =
      fun _ : Fin 1 => (BitVec.twoPow w r).slt (absWord A <<< (h + 1)) := by
    ext i
    exact eval_less hw _ _ _ _ _ _ hthreshold habshift i
  have hneg (c : Fin n) : (conditionalNeg a c seed).eval x = bits (if x c then -A else A) :=
    eval_conditionalNeg a c seed x A ha
  simp only [program, eval_comp, eval_retain, eval_constants, eval_pair, hneg]
  rw [show x (a ⟨w - 1, Nat.sub_lt hw (by decide)⟩) = A.msb from hatop]
  change finish.eval (Fin.append
    ((less hw (shiftWires original zero h) threshold seed').eval z)
    ((less hw threshold (shiftWires absolute' zero (h + 1)) seed').eval z)) = _
  rw [hl1', hl2', eval_finish]
  simp only [high, low]
  cases (A <<< h).slt (BitVec.twoPow w r) <;>
    cases (BitVec.twoPow w r).slt (absWord A <<< (h + 1)) <;> rfl

theorem verifies_promise (hw : 0 < w) (a : Fin w → Fin n) (seed : Fin n) (r h : ℕ)
    (x : Fin n → Bool) (A : BitVec w) (ha : x ∘ a = bits A) (b : Bool) :
    promise r h A = some b ↔
      (program hw a seed r h).eval x 0 = true ∧ (program hw a seed r h).eval x 1 = b := by
  rw [eval_program hw a seed r h x A ha]
  cases hh : high r h A <;> cases hl : low r h A <;> cases b <;>
    simp [promise, hh, hl, Fin.append, Fin.addCases]

end BooleanClassifier
end Submission.Obl.Quartic__forrelation_easy
