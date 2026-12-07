/- Original workspace helpers from o004, by x0013 and x0024. -/

import Submission.Obl.Quantum__subinput_lift.PhaseCompiler

set_option autoImplicit false
noncomputable section

namespace Submission.Obl.Quantum__subinput_lift

open Matrix

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

def physicalHadamard : Matrix.unitaryGroup (RegisterBasis n ι) ℂ :=
  tensorUnitary (1 : Matrix.unitaryGroup (Fin n) ℂ)
    (tensorUnitary bitHadamard (1 : Matrix.unitaryGroup ι ℂ))

theorem physicalHadamard_mulVec (v : RegisterBasis n ι → ℂ)
    (i : Fin n) (b : Bool) (z : ι) :
    ((physicalHadamard (n := n) (ι := ι) :
      Matrix (RegisterBasis n ι) (RegisterBasis n ι) ℂ) *ᵥ v) (i, b, z) =
      ∑ c : Bool, bitHadamardMatrix b c * v (i, c, z) := by
  simp [physicalHadamard, tensorUnitary, bitHadamard, Matrix.mulVec, dotProduct,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, ite_mul, mul_ite]

def kickbackBlock (active : ι → Bool) : RegisterCircuit n ι :=
  [some physicalHadamard,
    some (signUnitary (fun s : RegisterBasis n ι => s.2.1 && active s.2.2)), none,
    some (signUnitary (fun s : RegisterBasis n ι => s.2.1 && active s.2.2)),
    some physicalHadamard]

theorem kickbackBlock_eval (active : ι → Bool) (x : Fin n → Bool)
    (v : RegisterBasis n ι → ℂ) :
    (kickbackBlock active).eval x v = fun s =>
      (if xor s.2.1 (active s.2.2) && x s.1 then -1 else 1) * v s := by
  funext ⟨i, b, z⟩
  simp only [kickbackBlock, RegisterCircuit.eval]
  rw [physicalHadamard_mulVec]
  simp only [Fintype.sum_bool]
  simp only [signUnitary, Matrix.mulVec_diagonal, registerOraclePerm, Function.comp_apply]
  dsimp
  simp_rw [physicalHadamard_mulVec]
  cases b <;> by_cases hx : x i = true <;> by_cases ha : active z = true <;>
    simp [bitHadamardMatrix, hx, ha]
  all_goals
    have h := bitHadamard_scale
    simp only [one_div, Real.sqrt_inv, Complex.ofReal_inv] at h
    first
    | linear_combination 2 * v (i, false, z) * h
    | linear_combination -2 * v (i, false, z) * h
    | linear_combination 2 * v (i, true, z) * h
    | linear_combination -2 * v (i, true, z) * h

def phaseBlockOne (fallback : Fin n) (active : ι → Bool) (addr : ι → Fin n) :
    RegisterCircuit n ι :=
  [some (permUnitary (phaseAddressPerm fallback addr))] ++ kickbackBlock active ++
    [some (permUnitary (phaseAddressPerm fallback addr))]

theorem phaseBlockOne_cost (fallback : Fin n) (active : ι → Bool) (addr : ι → Fin n) :
    (phaseBlockOne fallback active addr).cost = 1 := rfl

theorem phaseBlockOne_eval (fallback : Fin n) (active : ι → Bool) (addr : ι → Fin n)
    (x : Fin n → Bool) (v : ι → ℂ) :
    (phaseBlockOne fallback active addr).eval x (cleanEmbed fallback v) =
      cleanEmbed fallback (Matrix.mulVec
        (Matrix.diagonal (fun i => if active i && x (addr i) then -1 else 1)) v) := by
  simp only [phaseBlockOne, RegisterCircuit.eval_append, RegisterCircuit.eval,
    permUnitary_mulVec, kickbackBlock_eval]
  funext ⟨i, b, s⟩
  simp only [Function.comp_apply, phaseAddressPerm]
  dsimp
  simp only [Equiv.swap_apply_self]
  by_cases hi : i = fallback
  · subst i
    cases b <;> simp [cleanEmbed, Matrix.mulVec_diagonal]
  · simp [cleanEmbed, Pi.single_apply, hi]

namespace MaskedCircuit

def toRegisterOne (fallback : Fin n) : MaskedCircuit n ι → RegisterCircuit n ι
  | .done => []
  | .gate U p => some (logicalUnitary U) :: p.toRegisterOne fallback
  | .query active addr p => phaseBlockOne fallback active addr ++ p.toRegisterOne fallback

theorem toRegisterOne_cost (fallback : Fin n) (p : MaskedCircuit n ι) :
    (p.toRegisterOne fallback).cost = p.cost := by
  induction p with
  | done => rfl
  | gate U p ih => exact ih
  | query active addr p ih =>
    rw [toRegisterOne, RegisterCircuit.cost_append, phaseBlockOne_cost, ih, cost]
    omega

theorem toRegisterOne_eval (fallback : Fin n) (p : MaskedCircuit n ι)
    (x : Fin n → Bool) (v : ι → ℂ) :
    (p.toRegisterOne fallback).eval x (cleanEmbed fallback v) =
      cleanEmbed fallback (p.run x v) := by
  induction p generalizing v with
  | done => rfl
  | gate U p ih =>
    simp only [toRegisterOne, RegisterCircuit.eval, logicalUnitary_cleanEmbed, ih, run]
  | query active addr p ih =>
    rw [toRegisterOne, RegisterCircuit.eval_append, phaseBlockOne_eval, ih]
    rfl

def compileOne (fallback : Fin n) (p : MaskedCircuit n ι) (init : ι) (accept : ι → Bool) :
    QueryComplexity.QuantumAlgorithm n (Fintype.card ι) p.cost :=
  retagAlgorithm (toRegisterOne_cost fallback p)
    (((p.toRegisterOne fallback).algorithm (fallback, false, init) (fun s => accept s.2.2)).compile)

theorem compileOne_finalState (fallback : Fin n) (p : MaskedCircuit n ι) (init : ι)
    (accept : ι → Bool) (x : Fin n → Bool) :
    (p.compileOne fallback init accept).finalState x =
      cleanEmbed fallback (p.run x (Pi.single init 1)) ∘
        (RegisterAlgorithm.basisEquiv (n := n) (α := ι)).symm := by
  rw [compileOne, retagAlgorithm_finalState, RegisterAlgorithm.compile_finalState,
    RegisterCircuit.algorithm_finalState, ← cleanEmbed_single, toRegisterOne_eval]

theorem compileOne_acceptProb (fallback : Fin n) (p : MaskedCircuit n ι) (init : ι)
    (accept : ι → Bool) (x : Fin n → Bool) :
    (p.compileOne fallback init accept).acceptProb x =
      ∑ i, if accept i then Complex.normSq (p.run x (Pi.single init 1) i) else 0 := by
  rw [compileOne, retagAlgorithm_acceptProb, RegisterAlgorithm.compile_acceptProb,
    RegisterCircuit.algorithm_finalState, ← cleanEmbed_single, toRegisterOne_eval]
  exact cleanEmbed_event fallback _ accept

end MaskedCircuit

end Submission.Obl.Quantum__subinput_lift
