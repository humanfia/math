/-
Adapted from: here:o002
General binary circuits, exact semantics, and local transcript verification.
These proofs were written in this workspace for obligation o002.
-/

import Mathlib.Data.Fin.Tuple.Basic
import ChallengeDeps

set_option autoImplicit false

namespace Submission.Lib.BooleanCircuit

/-- A straight-line Boolean circuit. A new gate may read either an input or a
previous gate, and has an arbitrary Boolean operation of two arguments. -/
inductive Circuit (n : ℕ) : ℕ → Type
  | nil : Circuit n 0
  | snoc {s : ℕ} (prev : Circuit n s) (op : Bool → Bool → Bool)
      (left right : Fin (n + s)) : Circuit n (s + 1)

namespace Circuit

variable {n s : ℕ}

/-- All input and gate values, in their topological order. -/
def values : {s : ℕ} → Circuit n s → (Fin n → Bool) → (Fin (n + s) → Bool)
  | 0, .nil, x => x
  | _ + 1, .snoc C op i j, x =>
      Fin.snoc (C.values x) (op (C.values x i) (C.values x j))

@[simp] theorem values_nil (x : Fin n → Bool) :
    (Circuit.nil : Circuit n 0).values x = x := rfl

@[simp] theorem values_snoc_castSucc (C : Circuit n s) (op : Bool → Bool → Bool)
    (i j : Fin (n + s)) (x : Fin n → Bool) (h : Fin (n + s)) :
    (C.snoc op i j).values x h.castSucc = C.values x h := by
  simp [values]

@[simp] theorem values_snoc_last (C : Circuit n s) (op : Bool → Bool → Bool)
    (i j : Fin (n + s)) (x : Fin n → Bool) :
    (C.snoc op i j).values x (Fin.last (n + s)) = op (C.values x i) (C.values x j) := by
  simp [values]

@[simp] theorem values_input (C : Circuit n s) (x : Fin n → Bool) (i : Fin n) :
    C.values x (Fin.castAdd s i) = x i := by
  induction C with
  | nil => rfl
  | @snoc s C op a b ih =>
      simpa only [values, Fin.snoc_castAdd] using ih

/-- The uniquely determined transcript, including every internal gate. -/
def transcript (C : Circuit n s) (x : Fin n → Bool) : Fin s → Bool :=
  fun i => C.values x (Fin.natAdd n i)

@[simp] theorem append_transcript (C : Circuit n s) (x : Fin n → Bool) :
    Fin.append x (C.transcript x) = C.values x := by
  ext i
  refine Fin.addCases ?_ ?_ i
  · intro j
    simp
  · intro j
    simp [transcript]

/-- Gate instructions with their input wires embedded in the complete wire set. -/
def instruction : {s : ℕ} → Circuit n s → Fin s →
    (Bool → Bool → Bool) × Fin (n + s) × Fin (n + s)
  | 0, .nil, i => Fin.elim0 i
  | _ + 1, .snoc C op a b, i =>
      Fin.lastCases (op, a.castSucc, b.castSucc)
        (fun j => ((C.instruction j).1, (C.instruction j).2.1.castSucc,
          (C.instruction j).2.2.castSucc)) i

/-- Every local gate equation holds exactly for the true transcript. -/
theorem equations_iff (C : Circuit n s) (x : Fin n → Bool) (y : Fin s → Bool) :
    (∀ i : Fin s, y i = (C.instruction i).1
      (Fin.append x y (C.instruction i).2.1)
      (Fin.append x y (C.instruction i).2.2)) ↔ y = C.transcript x := by
  induction C with
  | nil => simp [funext_iff, IsEmpty.forall_iff]
  | @snoc s C op a b ih =>
      let y' : Fin s → Bool := fun i => y i.castSucc
      have happend (i : Fin (n + s)) :
          Fin.append x y i.castSucc = Fin.append x y' i := by
        refine Fin.addCases ?_ ?_ i
        · intro j
          change Fin.append x y (Fin.castAdd (s + 1) j) = _
          simp [y']
        · intro j
          simp [y']
      constructor
      · intro h
        have hprev : y' = C.transcript x := by
          apply (ih y').mp
          intro i
          simpa [instruction, y', happend] using h i.castSucc
        have hlast : y (Fin.last s) = op (C.values x a) (C.values x b) := by
          simpa [instruction, happend, hprev] using h (Fin.last s)
        ext i
        refine Fin.lastCases ?_ ?_ i
        · simpa [transcript, values] using hlast
        · intro j
          have hj := congrFun hprev j
          simpa only [y', transcript, values, Fin.natAdd_castSucc, Fin.snoc_castSucc] using hj
      · rintro rfl i
        refine Fin.lastCases ?_ ?_ i
        · simp [instruction, transcript]
        · intro j
          have hprev := (ih (C.transcript x)).mpr rfl j
          simpa only [instruction, Fin.lastCases_castSucc, transcript, values, Fin.natAdd_castSucc,
            Fin.snoc_castSucc, append_transcript] using hprev

end Circuit
end Submission.Lib.BooleanCircuit
