import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ext
import ChallengeDeps

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace Submission.Obl.Quartic__forrelation_easy

open scoped BigOperators Matrix Kronecker

section Matrices

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- A permutation, acting on coordinate vectors by precomposition. -/
def permutationUnitary (e : Equiv.Perm I) : Matrix.unitaryGroup I ℂ :=
  ⟨Matrix.of (fun i j => if e i = j then 1 else 0), by
    apply Matrix.mem_unitaryGroup_iff.mpr
    ext i j
    simp [Matrix.mul_apply, Matrix.of_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, Matrix.one_apply, e.injective.eq_iff, eq_comm]⟩

@[simp] theorem permutationUnitary_mulVec (e : Equiv.Perm I) (v : I → ℂ) :
    Matrix.mulVec (permutationUnitary e : Matrix I I ℂ) v = v ∘ e := by
  ext i
  simp [permutationUnitary, Matrix.of_apply, Matrix.mulVec, dotProduct]

/-- Relabeling the coordinates of a unitary. -/
def relabelUnitary (e : I ≃ J) (U : Matrix.unitaryGroup I ℂ) :
    Matrix.unitaryGroup J ℂ :=
  ⟨Matrix.reindex e e (U : Matrix I I ℂ), by
    apply Matrix.mem_unitaryGroup_iff.mpr
    have h := congrArg (Matrix.reindex e e) U.property.2
    simpa [Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
      Matrix.star_eq_conjTranspose] using h⟩

@[simp] theorem relabelUnitary_apply (e : I ≃ J) (U : Matrix.unitaryGroup I ℂ)
    (i j : J) : relabelUnitary e U i j = U (e.symm i) (e.symm j) := rfl

@[simp] theorem relabelUnitary_mulVec (e : I ≃ J) (U : Matrix.unitaryGroup I ℂ)
    (v : I → ℂ) :
    Matrix.mulVec (relabelUnitary e U : Matrix J J ℂ) (v ∘ e.symm) =
      (Matrix.mulVec (U : Matrix I I ℂ) v) ∘ e.symm := by
  ext j
  simpa [Matrix.mulVec, dotProduct] using
    (e.symm.sum_comp (fun i => U (e.symm j) i * v i))

/-- The tensor product of two finite unitary matrices. -/
def tensorUnitary (U : Matrix.unitaryGroup I ℂ) (V : Matrix.unitaryGroup J ℂ) :
    Matrix.unitaryGroup (I × J) ℂ :=
  ⟨(U : Matrix I I ℂ) ⊗ₖ (V : Matrix J J ℂ),
    Matrix.kronecker_mem_unitary U.property V.property⟩

@[simp] theorem tensorUnitary_apply (U : Matrix.unitaryGroup I ℂ)
    (V : Matrix.unitaryGroup J ℂ) (i i' : I) (j j' : J) :
    tensorUnitary U V (i, j) (i', j') = U i i' * V j j' := rfl

/-- A product state on two registers. -/
def tensorState (v : I → ℂ) (w : J → ℂ) : I × J → ℂ :=
  fun s => v s.1 * w s.2

@[simp] theorem tensorUnitary_mulVec (U : Matrix.unitaryGroup I ℂ)
    (V : Matrix.unitaryGroup J ℂ) (v : I → ℂ) (w : J → ℂ) :
    Matrix.mulVec (tensorUnitary U V : Matrix (I × J) (I × J) ℂ) (tensorState v w) =
      tensorState (Matrix.mulVec (U : Matrix I I ℂ) v)
        (Matrix.mulVec (V : Matrix J J ℂ) w) := by
  ext ⟨i, j⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    tensorState, tensorUnitary_apply]
  simp_rw [mul_mul_mul_comm, ← Finset.mul_sum, ← Finset.sum_mul]

/-- Squared norm in coordinate form. -/
noncomputable def mass (v : I → ℂ) : ℝ := ∑ i, Complex.normSq (v i)

@[simp] theorem mass_tensorState (v : I → ℂ) (w : J → ℂ) :
    mass (tensorState v w) = mass v * mass w := by
  simp only [mass, tensorState, Fintype.sum_prod_type, Complex.normSq_mul,
    ← Finset.mul_sum, ← Finset.sum_mul]

end Matrices

/-- The sign associated with a Boolean input bit. -/
def bitSign (b : Bool) : ℂ := if b then -1 else 1

@[simp] theorem bitSign_false : bitSign false = 1 := rfl
@[simp] theorem bitSign_true : bitSign true = -1 := rfl
@[simp] theorem bitSign_xor (a b : Bool) : bitSign (xor a b) = bitSign a * bitSign b := by
  cases a <;> cases b <;> norm_num [bitSign]
@[simp] theorem bitSign_sq (b : Bool) : bitSign b * bitSign b = 1 := by
  cases b <;> norm_num [bitSign]
@[simp] theorem normSq_bitSign (b : Bool) : Complex.normSq (bitSign b) = 1 := by
  cases b <;> norm_num [bitSign]

/-- The uniform phase-kickback ancilla. -/
noncomputable def minusState (b : Bool) : ℂ := (Real.sqrt 2 : ℂ)⁻¹ * bitSign b

@[simp] theorem minusState_xor (a b : Bool) :
    minusState (xor a b) = bitSign b * minusState a := by
  simp [minusState, mul_comm, mul_left_comm, mul_assoc]

@[simp] theorem mass_minusState : mass minusState = 1 := by
  have hs : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hn : Complex.normSq (Real.sqrt 2 : ℂ) = 2 := by
    simp only [Complex.normSq_ofReal]
    nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  simp [mass, minusState, Complex.normSq_mul, Complex.normSq_inv, hn,
    Fintype.sum_bool]

/-- The one-qubit Walsh gate. -/
noncomputable def bitHadamard : Matrix.unitaryGroup Bool ℂ :=
  ⟨Matrix.of (fun i j => (Real.sqrt 2 : ℂ)⁻¹ * bitSign (i && j)), by
    apply Matrix.mem_unitaryGroup_iff.mpr
    have hs : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hn : (Real.sqrt 2 : ℂ) ≠ 0 := by
      exact_mod_cast (ne_of_gt (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)))
    ext i j
    cases i <;> cases j <;>
      simp [Matrix.mul_apply, Matrix.of_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        Fintype.sum_bool, bitSign, Matrix.one_apply, map_inv₀] <;>
      field_simp <;> linear_combination -hs⟩

@[simp] theorem bitHadamard_single_true :
    Matrix.mulVec (bitHadamard : Matrix Bool Bool ℂ) (Pi.single true 1) = minusState := by
  ext b
  cases b <;> simp [bitHadamard, Matrix.mulVec, dotProduct, Fintype.sum_bool,
    Pi.single_apply, minusState, bitSign]

end Submission.Obl.Quartic__forrelation_easy
