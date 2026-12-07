import Mathlib
import ChallengeDeps

set_option autoImplicit false

namespace Submission.Obl.Quartic__quantum_list_verification

open Matrix QueryComplexity

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- A change of computational basis. -/
def relabel (e : α ≃ β) (U : Matrix.unitaryGroup α ℂ) : Matrix.unitaryGroup β ℂ :=
  ⟨(U : Matrix α α ℂ).submatrix e.symm e.symm, by
    apply Matrix.mem_unitaryGroup_iff.mpr
    change U.val.submatrix e.symm e.symm * (U.val.submatrix e.symm e.symm)ᴴ = 1
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]
    rw [show (U : Matrix α α ℂ) * (U : Matrix α α ℂ)ᴴ = 1 from U.property.2]
    simp⟩

theorem relabel_mulVec (e : α ≃ β) (U : Matrix.unitaryGroup α ℂ) (f : α → ℂ)
    (b : β) :
    Matrix.mulVec (relabel e U : Matrix β β ℂ) (f ∘ e.symm) b =
      Matrix.mulVec (U : Matrix α α ℂ) f (e.symm b) := by
  change (U.val.submatrix e.symm e.symm *ᵥ (f ∘ e.symm)) b = _
  rw [Matrix.submatrix_mulVec_equiv]
  simp [Function.comp_def]

/-- Permutation gates send the amplitude at `a` to the basis state `e a`. -/
def permute (e : Equiv.Perm α) : Matrix.unitaryGroup α ℂ :=
  ⟨(e⁻¹).permMatrix ℂ, by
    apply Matrix.mem_unitaryGroup_iff.mpr
    change (e⁻¹).permMatrix ℂ * ((e⁻¹).permMatrix ℂ)ᴴ = 1
    rw [Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul]
    simp⟩

theorem permute_mulVec (e : Equiv.Perm α) (f : α → ℂ) :
    Matrix.mulVec (permute e : Matrix α α ℂ) f = f ∘ e.symm := by
  exact Matrix.permMatrix_mulVec (e⁻¹)

/-- A unitary controlled by an unchanged classical register. -/
def controlled (U : β → Matrix.unitaryGroup α ℂ) : Matrix.unitaryGroup (α × β) ℂ :=
  ⟨Matrix.blockDiagonal (fun b => (U b : Matrix α α ℂ)), by
    apply Matrix.mem_unitaryGroup_iff.mpr
    change Matrix.blockDiagonal _ * (Matrix.blockDiagonal _)ᴴ = 1
    rw [Matrix.blockDiagonal_conjTranspose, ← Matrix.blockDiagonal_mul]
    convert Matrix.blockDiagonal_one (m := α) (o := β) (α := ℂ) using 1
    congr 1
    funext b
    exact (U b).property.2⟩

theorem controlled_mulVec (U : β → Matrix.unitaryGroup α ℂ) (f : α × β → ℂ)
    (a : α) (b : β) :
    Matrix.mulVec (controlled U : Matrix (α × β) (α × β) ℂ) f (a, b) =
      Matrix.mulVec (U b : Matrix α α ℂ) (fun a' => f (a', b)) a := by
  simp [controlled, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Matrix.blockDiagonal, ite_mul]

/-- The action of the bit oracle on a basis label. -/
def flip {n w : ℕ} (x : Fin n → Bool) (s : QBasis n w) : QBasis n w :=
  (s.1, xor s.2.1 (x s.1), s.2.2)

theorem flip_flip {n w : ℕ} (x : Fin n → Bool) (s : QBasis n w) :
    flip x (flip x s) = s := by
  rcases s with ⟨i, b, z⟩
  cases b <;> cases h : x i <;> simp [flip, h]

def flipEquiv {n w : ℕ} (x : Fin n → Bool) : Equiv.Perm (QBasis n w) :=
  ⟨flip x, flip x, flip_flip x, flip_flip x⟩

theorem oracle_mulVec {n w : ℕ} (x : Fin n → Bool) (f : QBasis n w → ℂ)
    (s : QBasis n w) : (oracle x *ᵥ f) s = f (flip x s) := by
  have h (t : QBasis n w) : s = flip x t ↔ t = flip x s := by
    constructor
    · intro ht
      rw [ht, flip_flip]
    · intro ht
      rw [ht, flip_flip]
  change (∑ t, (if s = flip x t then (1 : ℂ) else 0) * f t) = _
  simp [h, ite_mul]

theorem unitary_normSq (U : Matrix.unitaryGroup α ℂ) (f : α → ℂ) :
    (∑ a, Complex.normSq (((U : Matrix α α ℂ) *ᵥ f) a)) =
      ∑ a, Complex.normSq (f a) := by
  have h : star ((U : Matrix α α ℂ) *ᵥ f) ⬝ᵥ ((U : Matrix α α ℂ) *ᵥ f) =
      star f ⬝ᵥ f := by
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      show (U : Matrix α α ℂ)ᴴ * U.val = 1 from U.property.1]
    simp
  have hr := congrArg Complex.re h
  simpa [dotProduct, Complex.normSq_apply, Complex.mul_re, Complex.star_def] using hr

theorem stateAfter_normSq {n w T : ℕ} (A : QuantumAlgorithm n w T)
    (x : Fin n → Bool) (t : ℕ) :
    (∑ s, Complex.normSq (A.stateAfter x t s)) = 1 := by
  induction t with
  | zero =>
    rw [QuantumAlgorithm.stateAfter, unitary_normSq]
    simp [Pi.single_apply]
  | succ t ih =>
    rw [QuantumAlgorithm.stateAfter, unitary_normSq]
    simp_rw [oracle_mulVec]
    calc
      _ = ∑ s, Complex.normSq (A.stateAfter x t s) :=
        Fintype.sum_equiv (flipEquiv x) _ _ (fun _ => rfl)
      _ = 1 := ih

theorem finalState_normSq {n w T : ℕ} (A : QuantumAlgorithm n w T)
    (x : Fin n → Bool) : (∑ s, Complex.normSq (A.finalState x s)) = 1 :=
  stateAfter_normSq A x T

end Submission.Obl.Quartic__quantum_list_verification
