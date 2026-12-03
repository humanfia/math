/- Original workspace helpers from o004, by x0013 and x0024. -/

import Submission.Obl.Quantum__subinput_lift.QuantumEvents
import Submission.Obl.Quantum__subinput_lift.Circuit

set_option autoImplicit false
noncomputable section

namespace Submission.Obl.Quantum__subinput_lift

open Matrix

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

def cleanEmbed (fallback : Fin n) (v : ι → ℂ) : RegisterBasis n ι → ℂ :=
  fun s => (Pi.single fallback 1 : Fin n → ℂ) s.1 *
    ((Pi.single false 1 : Bool → ℂ) s.2.1 * v s.2.2)

def logicalUnitary (U : Matrix.unitaryGroup ι ℂ) :
    Matrix.unitaryGroup (RegisterBasis n ι) ℂ :=
  tensorUnitary (1 : Matrix.unitaryGroup (Fin n) ℂ)
    (tensorUnitary (1 : Matrix.unitaryGroup Bool ℂ) U)

theorem logicalUnitary_cleanEmbed (fallback : Fin n) (U : Matrix.unitaryGroup ι ℂ)
    (v : ι → ℂ) :
    (logicalUnitary (n := n) U : Matrix (RegisterBasis n ι) (RegisterBasis n ι) ℂ) *ᵥ
      cleanEmbed fallback v = cleanEmbed fallback ((U : Matrix ι ι ℂ) *ᵥ v) := by
  funext ⟨i, b, s⟩
  change ((tensorUnitary (1 : Matrix.unitaryGroup (Fin n) ℂ)
    (tensorUnitary (1 : Matrix.unitaryGroup Bool ℂ) U) :
      Matrix (RegisterBasis n ι) (RegisterBasis n ι) ℂ) *ᵥ
    (fun t => (Pi.single fallback 1 : Fin n → ℂ) t.1 *
      ((Pi.single false 1 : Bool → ℂ) t.2.1 * v t.2.2))) (i, b, s) = _
  rw [tensorUnitary_mulVec (1 : Matrix.unitaryGroup (Fin n) ℂ)
    (tensorUnitary (1 : Matrix.unitaryGroup Bool ℂ) U)
    (Pi.single fallback 1 : Fin n → ℂ)
    (fun t : Bool × ι => (Pi.single false 1 : Bool → ℂ) t.1 * v t.2) i (b, s)]
  rw [tensorUnitary_mulVec (1 : Matrix.unitaryGroup Bool ℂ) U
    (Pi.single false 1 : Bool → ℂ) v b s]
  simp [cleanEmbed, Pi.single_apply, Matrix.one_apply]

omit [Fintype ι] in
theorem cleanEmbed_single (fallback : Fin n) (init : ι) :
    cleanEmbed fallback (Pi.single init 1) = Pi.single (fallback, false, init) 1 := by
  funext ⟨i, b, s⟩
  by_cases hi : i = fallback <;> cases b <;> by_cases hs : s = init <;>
    simp [cleanEmbed, hi, hs, Prod.mk.injEq]

omit [DecidableEq ι] in
theorem cleanEmbed_event (fallback : Fin n) (v : ι → ℂ) (event : ι → Bool) :
    (∑ s : RegisterBasis n ι, if event s.2.2 then
      Complex.normSq (cleanEmbed fallback v s) else 0) =
      ∑ i, if event i then Complex.normSq (v i) else 0 := by
  simp [cleanEmbed, Pi.single_apply, Fintype.sum_prod_type, apply_ite, ite_mul]
  rw [Finset.sum_comm]
  simp

def phaseAddressPerm (fallback : Fin n) (addr : ι → Fin n) :
    Equiv.Perm (RegisterBasis n ι) where
  toFun s := ((Equiv.swap fallback (addr s.2.2)) s.1, s.2.1, s.2.2)
  invFun s := ((Equiv.swap fallback (addr s.2.2)) s.1, s.2.1, s.2.2)
  left_inv s := by rcases s with ⟨i, b, z⟩; simp
  right_inv s := by rcases s with ⟨i, b, z⟩; simp

def phaseBlock (fallback : Fin n) (active : ι → Bool) (addr : ι → Fin n) :
    RegisterCircuit n ι :=
  [some (permUnitary (phaseAddressPerm fallback addr)), none,
    some (signUnitary (fun s : RegisterBasis n ι => s.2.1 && active s.2.2)), none,
    some (permUnitary (phaseAddressPerm fallback addr))]

theorem phaseBlock_cost (fallback : Fin n) (active : ι → Bool) (addr : ι → Fin n) :
    (phaseBlock fallback active addr).cost = 2 := rfl

theorem phaseBlock_eval (fallback : Fin n) (active : ι → Bool) (addr : ι → Fin n)
    (x : Fin n → Bool) (v : ι → ℂ) :
    (phaseBlock fallback active addr).eval x (cleanEmbed fallback v) =
      cleanEmbed fallback (Matrix.mulVec
        (Matrix.diagonal (fun i => if active i && x (addr i) then -1 else 1)) v) := by
  simp only [phaseBlock, RegisterCircuit.eval, permUnitary_mulVec]
  funext ⟨i, b, s⟩
  simp only [Function.comp_apply, phaseAddressPerm, registerOraclePerm,
    signUnitary, Matrix.mulVec_diagonal]
  dsimp
  simp only [Equiv.swap_apply_self, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  by_cases hi : i = fallback
  · subst i
    cases b <;> simp [cleanEmbed, Bool.and_comm, Matrix.mulVec_diagonal]
  · simp [cleanEmbed, Pi.single_apply, hi]

namespace MaskedCircuit

def toRegister (fallback : Fin n) : MaskedCircuit n ι → RegisterCircuit n ι
  | .done => []
  | .gate U p => some (logicalUnitary U) :: p.toRegister fallback
  | .query active addr p => phaseBlock fallback active addr ++ p.toRegister fallback

theorem toRegister_cost (fallback : Fin n) (p : MaskedCircuit n ι) :
    (p.toRegister fallback).cost = 2 * p.cost := by
  induction p with
  | done => rfl
  | gate U p ih => exact ih
  | query active addr p ih =>
    rw [toRegister, RegisterCircuit.cost_append, phaseBlock_cost, ih, cost]
    omega

theorem toRegister_eval (fallback : Fin n) (p : MaskedCircuit n ι)
    (x : Fin n → Bool) (v : ι → ℂ) :
    (p.toRegister fallback).eval x (cleanEmbed fallback v) =
      cleanEmbed fallback (p.run x v) := by
  induction p generalizing v with
  | done => rfl
  | gate U p ih =>
    simp only [toRegister, RegisterCircuit.eval, logicalUnitary_cleanEmbed, ih, run]
  | query active addr p ih =>
    rw [toRegister, RegisterCircuit.eval_append, phaseBlock_eval, ih]
    rfl

def retagAlgorithm {m w q r : ℕ} (h : q = r)
    (A : QueryComplexity.QuantumAlgorithm m w q) : QueryComplexity.QuantumAlgorithm m w r :=
  h ▸ A

theorem retagAlgorithm_finalState {m w q r : ℕ} (h : q = r)
    (A : QueryComplexity.QuantumAlgorithm m w q) (x : Fin m → Bool) :
    (retagAlgorithm h A).finalState x = A.finalState x := by
  subst r
  rfl

theorem retagAlgorithm_acceptProb {m w q r : ℕ} (h : q = r)
    (A : QueryComplexity.QuantumAlgorithm m w q) (x : Fin m → Bool) :
    (retagAlgorithm h A).acceptProb x = A.acceptProb x := by
  subst r
  rfl

/-- Every masked phase costs exactly two ordinary bit queries. -/
def compile (fallback : Fin n) (p : MaskedCircuit n ι) (init : ι) (accept : ι → Bool) :
    QueryComplexity.QuantumAlgorithm n (Fintype.card ι) (2 * p.cost) :=
  retagAlgorithm (toRegister_cost fallback p)
    (((p.toRegister fallback).algorithm (fallback, false, init) (fun s => accept s.2.2)).compile)

theorem compile_finalState (fallback : Fin n) (p : MaskedCircuit n ι) (init : ι)
    (accept : ι → Bool) (x : Fin n → Bool) :
    (p.compile fallback init accept).finalState x =
      cleanEmbed fallback (p.run x (Pi.single init 1)) ∘
        (RegisterAlgorithm.basisEquiv (n := n) (α := ι)).symm := by
  rw [compile, retagAlgorithm_finalState, RegisterAlgorithm.compile_finalState,
    RegisterCircuit.algorithm_finalState, ← cleanEmbed_single, toRegister_eval]

theorem compile_acceptProb (fallback : Fin n) (p : MaskedCircuit n ι) (init : ι)
    (accept : ι → Bool) (x : Fin n → Bool) :
    (p.compile fallback init accept).acceptProb x =
      ∑ i, if accept i then Complex.normSq (p.run x (Pi.single init 1) i) else 0 := by
  rw [compile, retagAlgorithm_acceptProb, RegisterAlgorithm.compile_acceptProb,
    RegisterCircuit.algorithm_finalState, ← cleanEmbed_single, toRegister_eval]
  exact cleanEmbed_event fallback _ accept

theorem exists_algorithm (fallback : Fin n) (p : MaskedCircuit n ι)
    (init : ι) (accept : ι → Bool) :
    ∃ (w : ℕ) (A : QueryComplexity.QuantumAlgorithm n w (2 * p.cost)),
      ∀ x, A.acceptProb x =
        ∑ i, if accept i then Complex.normSq (p.run x (Pi.single init 1) i) else 0 :=
  ⟨_, p.compile fallback init accept, compile_acceptProb fallback p init accept⟩

end MaskedCircuit

end Submission.Obl.Quantum__subinput_lift
