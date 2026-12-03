import Submission.Obl.Quartic__forrelation_easy.QuantumModel

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace Submission.Obl.Quartic__forrelation_easy

open scoped BigOperators Matrix

noncomputable section

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- A normal form for a standard oracle circuit: one initial unitary and one
unitary after each oracle call. -/
structure OracleProgram (B : Type*) [Fintype B] [DecidableEq B] where
  first : Matrix.unitaryGroup B ℂ
  rest : List (Matrix.unitaryGroup B ℂ)

namespace OracleProgram

variable {B : Type*} [Fintype B] [DecidableEq B]

def run (C : OracleProgram B) (O : Matrix B B ℂ) (v : B → ℂ) : B → ℂ :=
  C.rest.foldl (fun w (U : Matrix.unitaryGroup B ℂ) => Matrix.mulVec (U : Matrix B B ℂ) (Matrix.mulVec O w))
    (Matrix.mulVec (C.first : Matrix B B ℂ) v)

def prependGate (C : OracleProgram B) (U : Matrix.unitaryGroup B ℂ) : OracleProgram B :=
  ⟨C.first * U, C.rest⟩

def prependQuery (C : OracleProgram B) : OracleProgram B :=
  ⟨1, C.first :: C.rest⟩

@[simp] theorem run_prependGate (C : OracleProgram B) (U : Matrix.unitaryGroup B ℂ)
    (O : Matrix B B ℂ) (v : B → ℂ) :
    (C.prependGate U).run O v = C.run O (Matrix.mulVec (U : Matrix B B ℂ) v) := by
  simp [run, prependGate, Matrix.mulVec_mulVec]

@[simp] theorem run_prependQuery (C : OracleProgram B)
    (O : Matrix B B ℂ) (v : B → ℂ) :
    C.prependQuery.run O v = C.run O (Matrix.mulVec O v) := by
  simp [run, prependQuery]

variable {n w : ℕ}

def toAlgorithm (C : OracleProgram (QueryComplexity.QBasis n w))
    (init : QueryComplexity.QBasis n w) (accept : QueryComplexity.QBasis n w → Bool) :
    QueryComplexity.QuantumAlgorithm n w C.rest.length where
  U t := match t with | 0 => C.first | t + 1 => C.rest.getD t 1
  init := init
  accept := accept

theorem stateAfter_toAlgorithm (C : OracleProgram (QueryComplexity.QBasis n w))
    (init : QueryComplexity.QBasis n w) (accept : QueryComplexity.QBasis n w → Bool)
    (x : Fin n → Bool) (t : ℕ) (ht : t ≤ C.rest.length) :
    (C.toAlgorithm init accept).stateAfter x t =
      (C.rest.take t).foldl
        (fun v (U : Matrix.unitaryGroup (QueryComplexity.QBasis n w) ℂ) =>
          Matrix.mulVec (U : Matrix (QueryComplexity.QBasis n w)
          (QueryComplexity.QBasis n w) ℂ) (Matrix.mulVec (QueryComplexity.oracle x) v))
        (Matrix.mulVec (C.first : Matrix (QueryComplexity.QBasis n w)
          (QueryComplexity.QBasis n w) ℂ) (Pi.single init 1)) := by
  induction t with
  | zero => simp [QueryComplexity.QuantumAlgorithm.stateAfter, toAlgorithm]
  | succ t ih =>
    have hlt : t < C.rest.length := by omega
    rw [QueryComplexity.QuantumAlgorithm.stateAfter, ih (by omega)]
    rw [List.take_succ_eq_append_getElem hlt]
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, toAlgorithm]
    rw [← List.getElem_eq_getD (h := hlt) 1]

@[simp] theorem finalState_toAlgorithm (C : OracleProgram (QueryComplexity.QBasis n w))
    (init : QueryComplexity.QBasis n w) (accept : QueryComplexity.QBasis n w → Bool)
    (x : Fin n → Bool) :
    (C.toAlgorithm init accept).finalState x =
      C.run (QueryComplexity.oracle x) (Pi.single init 1) := by
  simpa [QueryComplexity.QuantumAlgorithm.finalState, run] using
    C.stateAfter_toAlgorithm init accept x C.rest.length le_rfl

end OracleProgram

/-- A finite coherent circuit with workspace-addressed phase queries. -/
inductive PhaseProgram (n : ℕ) (I : Type*) [Fintype I] [DecidableEq I] where
  | nil : PhaseProgram n I
  | gate : Matrix.unitaryGroup I ℂ → PhaseProgram n I → PhaseProgram n I
  | query : (I → Bool) → (I → Fin n) → PhaseProgram n I → PhaseProgram n I

namespace PhaseProgram

variable {n : ℕ}

def cost : PhaseProgram n I → ℕ
  | .nil => 0
  | .gate _ p => p.cost
  | .query _ _ p => p.cost + 1

def run : PhaseProgram n I → (Fin n → Bool) → (I → ℂ) → (I → ℂ)
  | .nil, _, v => v
  | .gate U p, x, v => p.run x (Matrix.mulVec (U : Matrix I I ℂ) v)
  | .query active addr p, x, v => p.run x (fun i => bitSign (active i && x (addr i)) * v i)

def append : PhaseProgram n I → PhaseProgram n I → PhaseProgram n I
  | .nil, q => q
  | .gate U p, q => .gate U (p.append q)
  | .query active addr p, q => .query active addr (p.append q)

@[simp] theorem cost_append (p q : PhaseProgram n I) :
    (p.append q).cost = p.cost + q.cost := by
  induction p <;> simp_all [append, cost, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

@[simp] theorem run_append (p q : PhaseProgram n I) (x : Fin n → Bool) (v : I → ℂ) :
    (p.append q).run x v = q.run x (p.run x v) := by
  induction p generalizing v <;> simp_all [append, run]

/-- Change the labels of all workspace basis states. -/
def relabel (e : I ≃ J) : PhaseProgram n I → PhaseProgram n J
  | .nil => .nil
  | .gate U p => .gate (relabelUnitary e U) (p.relabel e)
  | .query active addr p => .query (active ∘ e.symm) (addr ∘ e.symm) (p.relabel e)

@[simp] theorem cost_relabel (p : PhaseProgram n I) (e : I ≃ J) :
    (p.relabel e).cost = p.cost := by
  induction p <;> simp_all [relabel, cost]

@[simp] theorem run_relabel (p : PhaseProgram n I) (e : I ≃ J)
    (x : Fin n → Bool) (v : I → ℂ) :
    (p.relabel e).run x (v ∘ e.symm) = (p.run x v) ∘ e.symm := by
  induction p generalizing v with
  | nil => rfl
  | gate U p ih => simpa [relabel, run] using ih (Matrix.mulVec (U : Matrix I I ℂ) v)
  | query active addr p ih =>
    simpa [relabel, run, Function.comp_def] using
      ih (fun i => bitSign (active i && x (addr i)) * v i)

/-- Run a program on the first register, leaving the second register intact. -/
def onFirst : PhaseProgram n I → PhaseProgram n (I × J)
  | .nil => .nil
  | .gate U p => .gate (tensorUnitary U 1) p.onFirst
  | .query active addr p => .query (active ∘ Prod.fst) (addr ∘ Prod.fst) p.onFirst

/-- Run a program on the second register. -/
def onSecond : PhaseProgram n J → PhaseProgram n (I × J)
  | .nil => .nil
  | .gate U p => .gate (tensorUnitary 1 U) p.onSecond
  | .query active addr p => .query (active ∘ Prod.snd) (addr ∘ Prod.snd) p.onSecond

@[simp] theorem cost_onFirst (p : PhaseProgram n I) : (p.onFirst (J := J)).cost = p.cost := by
  induction p <;> simp_all [onFirst, cost]

@[simp] theorem cost_onSecond (p : PhaseProgram n J) : (p.onSecond (I := I)).cost = p.cost := by
  induction p <;> simp_all [onSecond, cost]

@[simp] theorem run_onFirst (p : PhaseProgram n I) (x : Fin n → Bool)
    (v : I → ℂ) (w : J → ℂ) :
    (p.onFirst (J := J)).run x (tensorState v w) = tensorState (p.run x v) w := by
  induction p generalizing v with
  | nil => rfl
  | gate U p ih => simpa [onFirst, run] using ih (Matrix.mulVec (U : Matrix I I ℂ) v)
  | query active addr p ih =>
    simp only [onFirst, run]
    rw [← ih]
    congr 1
    ext ⟨i, j⟩
    simp [tensorState, Function.comp_def, mul_assoc]

@[simp] theorem run_onSecond (p : PhaseProgram n J) (x : Fin n → Bool)
    (v : I → ℂ) (w : J → ℂ) :
    (p.onSecond (I := I)).run x (tensorState v w) = tensorState v (p.run x w) := by
  induction p generalizing w with
  | nil => rfl
  | gate U p ih => simpa [onSecond, run] using ih (Matrix.mulVec (U : Matrix J J ℂ) w)
  | query active addr p ih =>
    simp only [onSecond, run]
    rw [← ih]
    congr 1
    ext ⟨i, j⟩
    simp [tensorState, Function.comp_def, mul_comm, mul_left_comm, mul_assoc]

/-- Independent computations with all their output registers retained. -/
def tensor (p : PhaseProgram n I) (q : PhaseProgram n J) : PhaseProgram n (I × J) :=
  p.onFirst.append q.onSecond

@[simp] theorem cost_tensor (p : PhaseProgram n I) (q : PhaseProgram n J) :
    (p.tensor q).cost = p.cost + q.cost := by simp [tensor]

@[simp] theorem run_tensor (p : PhaseProgram n I) (q : PhaseProgram n J)
    (x : Fin n → Bool) (v : I → ℂ) (w : J → ℂ) :
    (p.tensor q).run x (tensorState v w) = tensorState (p.run x v) (q.run x w) := by
  simp [tensor]

end PhaseProgram

end

end Submission.Obl.Quartic__forrelation_easy
