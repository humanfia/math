/- Original workspace helpers from o004, by x0013 and x0024. -/

import ChallengeDeps
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
noncomputable section

namespace Submission.Obl.Quantum__subinput_lift

def bitHadamardMatrix : Matrix Bool Bool ℂ :=
  fun a b => if a && b then -((Real.sqrt (1 / 2 : ℝ) : ℝ) : ℂ)
    else ((Real.sqrt (1 / 2 : ℝ) : ℝ) : ℂ)

theorem bitHadamard_scale :
    (((Real.sqrt (1 / 2 : ℝ) : ℝ) : ℂ)) ^ 2 = 1 / 2 := by
  norm_cast
  norm_num [Real.sq_sqrt]

theorem bitHadamard_unitary :
    bitHadamardMatrix ∈ Matrix.unitaryGroup Bool ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  ext a b
  cases a <;> cases b <;>
    simp [Matrix.mul_apply, bitHadamardMatrix,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
  all_goals
    have h := bitHadamard_scale
    simp only [one_div, Real.sqrt_inv, Complex.ofReal_inv] at h
    linear_combination 2 * h

def bitHadamard : Matrix.unitaryGroup Bool ℂ :=
  ⟨bitHadamardMatrix, bitHadamard_unitary⟩

def phaseBit (x : Bool) : Matrix Bool Bool ℂ :=
  Matrix.diagonal (fun b => if b && x then -1 else 1)

def flipBit (x : Bool) : Matrix Bool Bool ℂ :=
  fun b' b => if b' = xor b x then 1 else 0

theorem bitHadamard_phase (x : Bool) :
    bitHadamardMatrix * phaseBit x * bitHadamardMatrix = flipBit x := by
  ext a b
  cases x <;> cases a <;> cases b <;>
    simp [Matrix.mul_apply, bitHadamardMatrix, phaseBit,
      flipBit, Matrix.diagonal_apply]
  all_goals
    have h := bitHadamard_scale
    simp only [one_div, Real.sqrt_inv, Complex.ofReal_inv] at h
    linear_combination 2 * h

open scoped Kronecker

def queryHadamard (n w : ℕ) : Matrix.unitaryGroup (QueryComplexity.QBasis n w) ℂ :=
  ⟨(1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ
      (bitHadamardMatrix ⊗ₖ (1 : Matrix (Fin w) (Fin w) ℂ)),
    Matrix.kronecker_mem_unitary (1 : Matrix.unitaryGroup (Fin n) ℂ).property
      (Matrix.kronecker_mem_unitary bitHadamard_unitary
        (1 : Matrix.unitaryGroup (Fin w) ℂ).property)⟩

def oraclePhase {n w : ℕ} (x : Fin n → Bool) :
    Matrix (QueryComplexity.QBasis n w) (QueryComplexity.QBasis n w) ℂ :=
  Matrix.diagonal (fun s => if s.2.1 && x s.1 then -1 else 1)

theorem queryHadamard_mulVec {n w : ℕ} (v : QueryComplexity.QBasis n w → ℂ)
    (i : Fin n) (b : Bool) (z : Fin w) :
    Matrix.mulVec (queryHadamard n w : Matrix _ _ ℂ) v (i, b, z) =
      ∑ c : Bool, bitHadamardMatrix b c * v (i, c, z) := by
  classical
  simp [Matrix.mulVec, dotProduct, queryHadamard, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, ite_mul, mul_ite]

theorem oraclePhase_mulVec {n w : ℕ} (x : Fin n → Bool)
    (v : QueryComplexity.QBasis n w → ℂ) (s : QueryComplexity.QBasis n w) :
    Matrix.mulVec (oraclePhase x) v s = (if s.2.1 && x s.1 then -1 else 1) * v s := by
  simp [oraclePhase, Matrix.mulVec_diagonal]

theorem standardOracle_mulVec {n w : ℕ} (x : Fin n → Bool)
    (v : QueryComplexity.QBasis n w → ℂ) (i : Fin n) (b : Bool) (z : Fin w) :
    Matrix.mulVec (QueryComplexity.oracle x) v (i, b, z) = v (i, xor b (x i), z) := by
  classical
  let flip : QueryComplexity.QBasis n w → QueryComplexity.QBasis n w :=
    fun s => (s.1, xor s.2.1 (x s.1), s.2.2)
  have hflip : Function.Involutive flip := by
    rintro ⟨j, c, v⟩
    dsimp [flip]
    cases c <;> cases x j <;> rfl
  have heq : ∀ s, (i, b, z) = flip s ↔ s = flip (i, b, z) := by
    intro s
    constructor
    · intro hs
      have ht := congrArg flip hs
      exact (hflip s).symm.trans ht.symm
    · intro hs
      rw [hs, hflip]
  change (∑ s, (if (i, b, z) = flip s then (1 : ℂ) else 0) * v s) =
    v (flip (i, b, z))
  simp_rw [heq, ite_mul, one_mul, zero_mul]
  simp

theorem queryHadamard_phase_mulVec {n w : ℕ} (x : Fin n → Bool)
    (v : QueryComplexity.QBasis n w → ℂ) :
    Matrix.mulVec
      (queryHadamard n w : Matrix (QueryComplexity.QBasis n w) (QueryComplexity.QBasis n w) ℂ)
      (Matrix.mulVec (oraclePhase (w := w) x)
        (Matrix.mulVec
          (queryHadamard n w : Matrix (QueryComplexity.QBasis n w) (QueryComplexity.QBasis n w) ℂ) v)) =
      Matrix.mulVec (QueryComplexity.oracle x) v := by
  funext ⟨i, b, z⟩
  rw [queryHadamard_mulVec, standardOracle_mulVec]
  simp_rw [oraclePhase_mulVec, queryHadamard_mulVec]
  cases b <;> by_cases hx : x i = true <;> simp [bitHadamardMatrix, hx]
  all_goals
    have h := bitHadamard_scale
    simp only [one_div, Real.sqrt_inv, Complex.ofReal_inv] at h
    first
    | linear_combination 2 * v (i, false, z) * h
    | linear_combination 2 * v (i, true, z) * h

theorem queryHadamard_oraclePhase {n w : ℕ} (x : Fin n → Bool) :
    (queryHadamard n w : Matrix (QueryComplexity.QBasis n w) (QueryComplexity.QBasis n w) ℂ) *
      oraclePhase x *
      (queryHadamard n w : Matrix (QueryComplexity.QBasis n w) (QueryComplexity.QBasis n w) ℂ) =
      QueryComplexity.oracle x := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  exact queryHadamard_phase_mulVec x v

end Submission.Obl.Quantum__subinput_lift
