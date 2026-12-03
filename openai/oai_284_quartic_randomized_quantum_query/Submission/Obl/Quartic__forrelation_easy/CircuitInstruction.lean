import Submission.Obl.Quartic__forrelation_easy.CircuitStorage

set_option autoImplicit false

namespace Submission.Obl.Quartic__forrelation_easy
namespace BooleanInstruction

open Submission.Lib.BooleanCircuit
open Submission.Lib.BooleanCircuit.Network
open Submission.Obl.Quartic__forrelation_easy.Network
open BooleanWords

variable {n w : ℕ}

/-- The four integer instructions, interpreted in any ring. -/
def operation {R : Type*} [Add R] [Sub R] [Neg R] [OfNat R 1]
    (tag : Fin 4) (left right : R) (control : Bool) : R :=
  if tag = 0 then left + right else if tag = 1 then left - right
  else if tag = 2 then (if control then -left else left) else 1

/-- The opcode is fixed data, so only its selected word circuit is instantiated. -/
def program (tag : Fin 4) (left right : Fin w → Fin n) (control seed : Fin n) : Network n w :=
  if tag = 0 then BooleanWords.add left right seed
  else if tag = 1 then BooleanWords.sub left right seed
  else if tag = 2 then BooleanWords.conditionalNeg left control seed
  else constants seed (bits (1 : BitVec w))

theorem size_program (tag : Fin 4) (left right : Fin w → Fin n) (control seed : Fin n) :
    (program tag left right control seed).size ≤ 15 * w + 3 := by
  by_cases h0 : tag = 0
  · simp [program, h0]
    omega
  · by_cases h1 : tag = 1
    · simp [program, h1]
      omega
    · by_cases h2 : tag = 2
      · simp [program, h2]
        omega
      · simp [program, h0, h1, h2]

theorem eval_program (tag : Fin 4) (left right : Fin w → Fin n) (control seed : Fin n)
    (x : Fin n → Bool) (A B : BitVec w) (ha : x ∘ left = bits A) (hb : x ∘ right = bits B) :
    (program tag left right control seed).eval x = bits (operation tag A B (x control)) := by
  by_cases h0 : tag = 0
  · simp only [program, operation, h0, if_true]
    exact BooleanWords.eval_add left right seed x A B ha hb
  · by_cases h1 : tag = 1
    · simp only [program, operation, h1, if_true]
      exact BooleanWords.eval_sub left right seed x A B ha hb
    · by_cases h2 : tag = 2
      · simp only [program, operation, h2, if_true]
        exact BooleanWords.eval_conditionalNeg left control seed x A ha
      · simp only [program, operation, h0, h1, h2, if_false, eval_constants]

/-- The modular interpretation of an integer operation is its ring image. -/
theorem operation_intCast (tag : Fin 4) (a b : ℤ) (c : Bool) :
    operation tag (a : BitVec w) (b : BitVec w) c = (operation tag a b c : ℤ) := by
  by_cases h0 : tag = 0
  · simp [operation, h0]
  · by_cases h1 : tag = 1
    · simp [operation, h1]
    · by_cases h2 : tag = 2
      · cases c <;> simp [operation, h2]
      · simp [operation, h0, h1, h2]

end BooleanInstruction
end Submission.Obl.Quartic__forrelation_easy
