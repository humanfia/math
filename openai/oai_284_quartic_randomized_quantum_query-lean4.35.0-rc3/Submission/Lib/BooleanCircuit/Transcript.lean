/-
Adapted from: here:o002
General binary circuits, exact semantics, and local transcript verification.
These proofs were written in this workspace for obligation o002.
-/

import Submission.Lib.BooleanCircuit.Basic

set_option autoImplicit false

namespace Submission.Lib.BooleanCircuit

namespace LocalTest

open QueryComplexity.DecisionTree

variable {n : ℕ}

def one (i : Fin n) (f : Bool → Bool) : QueryComplexity.DecisionTree n :=
  node i (leaf (f false)) (leaf (f true))

def two (i j : Fin n) (f : Bool → Bool → Bool) : QueryComplexity.DecisionTree n :=
  node i (one j (f false)) (one j (f true))

def three (i j k : Fin n) (f : Bool → Bool → Bool → Bool) :
    QueryComplexity.DecisionTree n :=
  node i (two j k (f false)) (two j k (f true))

@[simp] theorem eval_one (i : Fin n) (f : Bool → Bool) (x : Fin n → Bool) :
    (one i f).eval x = f (x i) := by
  cases hi : x i <;> simp [one, eval, hi]

@[simp] theorem eval_two (i j : Fin n) (f : Bool → Bool → Bool) (x : Fin n → Bool) :
    (two i j f).eval x = f (x i) (x j) := by
  cases hi : x i <;> simp [two, eval, hi]

@[simp] theorem eval_three (i j k : Fin n) (f : Bool → Bool → Bool → Bool)
    (x : Fin n → Bool) : (three i j k f).eval x = f (x i) (x j) (x k) := by
  cases hi : x i <;> simp [three, eval, hi]

@[simp] theorem depth_one (i : Fin n) (f : Bool → Bool) : (one i f).depth = 1 := rfl
@[simp] theorem depth_two (i j : Fin n) (f : Bool → Bool → Bool) :
    (two i j f).depth = 2 := rfl
@[simp] theorem depth_three (i j k : Fin n) (f : Bool → Bool → Bool → Bool) :
    (three i j k f).depth = 3 := rfl

end LocalTest

private theorem append_castSucc {α : Type*} {n : ℕ} (x : Fin n → α) (y : Fin 1 → α)
    (i : Fin n) : Fin.append x y i.castSucc = x i := Fin.append_left x y i

private theorem append_last {α : Type*} {n : ℕ} (x : Fin n → α) (y : Fin 1 → α) :
    Fin.append x y (Fin.last n) = y 0 := Fin.append_right x y 0

namespace Circuit

variable {n s : ℕ}

/-- One three-query test for each gate, followed by the domain and answer tests. -/
def checks (C : Circuit n s) (domain answer : Fin (n + s)) :
    Fin (s + 2) → QueryComplexity.DecisionTree (n + s + 1) :=
  Fin.addCases
    (fun i => LocalTest.three (C.instruction i).2.1.castSucc
      (C.instruction i).2.2.castSucc (Fin.natAdd n i).castSucc
      (fun a b c => decide (c = (C.instruction i).1 a b)))
    (fun j => if j = 0 then LocalTest.one domain.castSucc id
      else LocalTest.two answer.castSucc (Fin.last (n + s))
        (fun a b => decide (a = b)))

theorem checks_depth (C : Circuit n s) (domain answer : Fin (n + s)) (j : Fin (s + 2)) :
    (C.checks domain answer j).depth ≤ 3 := by
  refine Fin.addCases ?_ ?_ j
  · intro i
    simp [checks]
  · intro i
    by_cases h : i = 0 <;> simp [checks, h]

/-- Gate equations force the unique circuit evaluation; the remaining two
checks certify that the input is promised and that its proposed answer is right. -/
theorem checks_iff (C : Circuit n s) (domain answer : Fin (n + s))
    (x : Fin n → Bool) (y : Fin s → Bool) (b : Bool) :
    (∀ j, (C.checks domain answer j).eval
      (Fin.append (Fin.append x y) (fun _ : Fin 1 => b)) = true) ↔
    y = C.transcript x ∧ C.values x domain = true ∧ C.values x answer = b := by
  rw [Fin.forall_fin_add]
  simp only [checks, Fin.addCases_left, Fin.addCases_right, LocalTest.eval_three,
    Fin.forall_fin_two]
  simp only [show (1 : Fin 2) ≠ 0 by decide, if_false,
    LocalTest.eval_two, append_castSucc,
    append_last, Fin.append_right, decide_eq_true_eq]
  constructor
  · rintro ⟨hgate, hdomain, hanswer⟩
    have hy := (C.equations_iff x y).mp hgate
    exact ⟨hy, by simpa [hy, append_castSucc] using hdomain, by simpa [hy] using hanswer⟩
  · rintro ⟨rfl, hd, ha⟩
    exact ⟨(C.equations_iff x (C.transcript x)).mpr rfl,
      by simpa [append_castSucc] using hd, by simpa using ha⟩

/-- Exact circuit semantics yields an exact, locally verified transcript for a
partial Boolean function. -/
theorem verifies_partial (C : Circuit n s) (domain answer : Fin (n + s))
    (P : (Fin n → Bool) → Option Bool)
    (h : ∀ x b, P x = some b ↔ C.values x domain = true ∧ C.values x answer = b) :
    ∃ (E : (Fin n → Bool) → Fin s → Bool)
      (V : Fin (s + 2) → QueryComplexity.DecisionTree (n + s + 1)),
      (∀ j, (V j).depth ≤ 3) ∧
      ∀ x y b, (P x = some b ∧ y = E x) ↔
        ∀ j, (V j).eval (Fin.append (Fin.append x y) (fun _ : Fin 1 => b)) = true := by
  refine ⟨C.transcript, C.checks domain answer, C.checks_depth domain answer, ?_⟩
  intro x y b
  rw [C.checks_iff, h]
  tauto

end Circuit
end Submission.Lib.BooleanCircuit
