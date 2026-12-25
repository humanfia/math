import Submission.Lib.QuarticCertificate
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Semiring

set_option autoImplicit false
noncomputable section

namespace Submission.Obl.Quartic__quantum_totalization

open Submission.Lib.QuarticCertificate

abbrev Layout (t N S : ℕ) :=
  (Fin (4 ^ t) × Fin (4 ^ t)) ⊕
    ((Fin (4 ^ t) × Fin (40 * (t + 1)) × Fin N) ⊕
      (Fin (4 ^ t) × (Fin (40 * (t + 1)) → Bool) ×
        ((Fin (4 ^ t) × Fin (2 * t)) ⊕ (Fin (40 * (t + 1)) × Fin S))))

abbrev inputSize (t N S : ℕ) := Fintype.card (Layout t N S)

def readBit (t N S : ℕ) (x : Fin (inputSize t N S) → Bool) (j : Layout t N S) : Bool :=
  x (Fintype.equivFin (Layout t N S) j)

def Wins (t N S : ℕ) (P : (Fin N → Bool) → Option Bool)
    (E : (Fin N → Bool) → Fin S → Bool)
    (decode : (Fin (2 * t) → Bool) ≃ Fin (4 ^ t))
    (x : Fin (inputSize t N S) → Bool) (i : Fin (4 ^ t)) : Prop :=
  ∃ s : Fin (40 * (t + 1)) → Bool,
    (∀ j, readBit t N S x (Sum.inl (i, j)) = true) ∧
    (∀ h, P (fun j => readBit t N S x (Sum.inr (Sum.inl (i, h, j)))) = some (s h) ∧
      (fun g => readBit t N S x (Sum.inr (Sum.inr (i, s, Sum.inr (h, g))))) =
        E (fun j => readBit t N S x (Sum.inr (Sum.inl (i, h, j))))) ∧
    (∀ j, j ≠ i → readBit t N S x (Sum.inl (j, decode (fun b =>
      readBit t N S x (Sum.inr (Sum.inr (i, s, Sum.inl (j, b))))))) = false)

def targetFunction (t N S : ℕ) (P : (Fin N → Bool) → Option Bool)
    (E : (Fin N → Bool) → Fin S → Bool)
    (decode : (Fin (2 * t) → Bool) ≃ Fin (4 ^ t)) :
    QueryComplexity.BoolFun (inputSize t N S) :=
  fun x => @decide (∃ i, Wins t N S P E decode x i) (Classical.propDecidable _)

def rounds (t : ℕ) : ℕ :=
  Nat.ceil (Real.log (1000 * ((4 ^ t : ℕ) : ℝ)) / Real.log 2)

def FastDecoder (c N : ℕ) (P : (Fin N → Bool) → Option Bool) : Prop :=
  ∀ d : ℕ, ∃ (w q : ℕ) (A : QueryComplexity.QuantumAlgorithm N w q),
    q ≤ c * (d + 1) ∧ ∀ (a : Fin N → Bool) (b : Bool), P a = some b →
      (if b then 1 - A.acceptProb a else A.acceptProb a) ≤ (1 / 4 : ℝ) ^ d

lemma wins_iff_localTests (t N S : ℕ) (P : (Fin N → Bool) → Option Bool)
    (E : (Fin N → Bool) → Fin S → Bool)
    (V : Fin (S + 2) → QueryComplexity.DecisionTree (N + S + 1))
    (hV : ∀ (a : Fin N → Bool) (y : Fin S → Bool) (b : Bool),
      (P a = some b ∧ y = E a) ↔ ∀ j,
        (V j).eval (Fin.append (Fin.append a y) (fun _ : Fin 1 => b)) = true)
    (decode : (Fin (2 * t) → Bool) ≃ Fin (4 ^ t))
    (x : Fin (inputSize t N S) → Bool) (i : Fin (4 ^ t)) :
    Wins t N S P E decode x i ↔
      ∃ s, ∀ j, (localTest V decode i s j).eval x = true := by
  exact exists_congr (fun s => winsAt_iff_localTests P E V hV decode x i s)

end Submission.Obl.Quartic__quantum_totalization
