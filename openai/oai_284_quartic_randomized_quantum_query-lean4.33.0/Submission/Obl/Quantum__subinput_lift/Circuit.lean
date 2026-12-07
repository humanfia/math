/- Original workspace helpers from o004, by x0013 and x0024. -/

import Submission.Obl.Quantum__subinput_lift.Workspace

set_option autoImplicit false

noncomputable section

namespace Submission.Obl.Quantum__subinput_lift

open Matrix

variable {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]

/-- A finite sequence of input-independent gates and standard bit queries.
`none` denotes a query and `some U` denotes a gate. -/
abbrev RegisterCircuit (n : ℕ) (α : Type*) [Fintype α] [DecidableEq α] :=
  List (Option (Matrix.unitaryGroup (RegisterBasis n α) ℂ))

namespace RegisterCircuit

/-- Number of bit queries in the circuit. -/
def cost : RegisterCircuit n α → ℕ
  | [] => 0
  | none :: P => cost P + 1
  | some _ :: P => cost P

/-- Apply the circuit to an arbitrary initial amplitude vector. -/
def eval : RegisterCircuit n α → (Fin n → Bool) →
    (RegisterBasis n α → ℂ) → (RegisterBasis n α → ℂ)
  | [], _, v => v
  | none :: P, x, v => eval P x (v ∘ registerOraclePerm x)
  | some U :: P, x, v => eval P x ((U : Matrix _ _ ℂ) *ᵥ v)

/-- Combine the consecutive gates between adjacent queries. -/
def gates : RegisterCircuit n α → ℕ → Matrix.unitaryGroup (RegisterBasis n α) ℂ
  | [], _ => 1
  | none :: _, 0 => 1
  | none :: P, t + 1 => gates P t
  | some U :: P, 0 => gates P 0 * U
  | some _ :: P, t + 1 => gates P (t + 1)

/-- Evolution with an arbitrary initial vector, including the first gate. -/
def evolve (U : ℕ → Matrix.unitaryGroup (RegisterBasis n α) ℂ)
    (x : Fin n → Bool) (v : RegisterBasis n α → ℂ) : ℕ → (RegisterBasis n α → ℂ)
  | 0 => (U 0 : Matrix _ _ ℂ) *ᵥ v
  | t + 1 => (U (t + 1) : Matrix _ _ ℂ) *ᵥ (evolve U x v t ∘ registerOraclePerm x)

theorem evolve_cons_gate (P : RegisterCircuit n α)
    (U : Matrix.unitaryGroup (RegisterBasis n α) ℂ) (x : Fin n → Bool)
    (v : RegisterBasis n α → ℂ) (t : ℕ) :
    evolve (gates (some U :: P)) x v t =
      evolve (gates P) x ((U : Matrix _ _ ℂ) *ᵥ v) t := by
  induction t with
  | zero => simp [evolve, gates, Matrix.mulVec_mulVec]
  | succ t ih => simp only [evolve, gates, ih]

theorem evolve_cons_query (P : RegisterCircuit n α) (x : Fin n → Bool)
    (v : RegisterBasis n α → ℂ) (t : ℕ) :
    evolve (gates (none :: P)) x v (t + 1) =
      evolve (gates P) x (v ∘ registerOraclePerm x) t := by
  induction t with
  | zero => simp [evolve, gates]
  | succ t ih =>
    conv_lhs => rw [evolve, gates]
    conv_rhs => rw [evolve]
    rw [ih]

theorem evolve_eq_eval (P : RegisterCircuit n α) (x : Fin n → Bool)
    (v : RegisterBasis n α → ℂ) :
    evolve (gates P) x v P.cost = P.eval x v := by
  induction P generalizing v with
  | nil => simp [cost, evolve, gates, eval]
  | cons op P ih =>
    cases op with
    | none => rw [cost, evolve_cons_query, eval, ih]
    | some U => rw [cost, evolve_cons_gate, eval, ih]

/-- The circuit as an ordinary algorithm on the same finite workspace. -/
def algorithm (P : RegisterCircuit n α) (init : RegisterBasis n α)
    (accept : RegisterBasis n α → Bool) : RegisterAlgorithm n α P.cost where
  U := P.gates
  init := init
  accept := accept

theorem algorithm_stateAfter (P : RegisterCircuit n α) (init : RegisterBasis n α)
    (accept : RegisterBasis n α → Bool) (x : Fin n → Bool) (t : ℕ) :
    (P.algorithm init accept).stateAfter x t =
      evolve P.gates x (Pi.single init 1) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [RegisterAlgorithm.stateAfter, evolve, ih]; rfl

theorem algorithm_finalState (P : RegisterCircuit n α) (init : RegisterBasis n α)
    (accept : RegisterBasis n α → Bool) (x : Fin n → Bool) :
    (P.algorithm init accept).stateAfter x P.cost = P.eval x (Pi.single init 1) := by
  rw [algorithm_stateAfter, evolve_eq_eval]

theorem cost_append (P Q : RegisterCircuit n α) : (P ++ Q).cost = P.cost + Q.cost := by
  induction P with
  | nil => simp [cost]
  | cons op P ih =>
    cases op <;> simp only [List.cons_append, cost, ih]; omega

theorem eval_append (P Q : RegisterCircuit n α) (x : Fin n → Bool)
    (v : RegisterBasis n α → ℂ) :
    (P ++ Q).eval x v = Q.eval x (P.eval x v) := by
  induction P generalizing v with
  | nil => rfl
  | cons op P ih => cases op <;> simp only [List.cons_append, eval, ih]

end RegisterCircuit

end Submission.Obl.Quantum__subinput_lift
