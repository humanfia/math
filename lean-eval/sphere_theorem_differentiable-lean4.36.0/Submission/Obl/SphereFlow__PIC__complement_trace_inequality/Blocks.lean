import Submission.Obl.SphereFlow__PIC__complement_trace_inequality.Trace

namespace Submission.Obl.SphereFlow__PIC__complement_trace_inequality

open Matrix
open scoped BigOperators

variable {ι : Type*}

/-- The matrix representing the complement second variation. -/
def blockMatrix (A B C D E F : Matrix ι ι ℝ) : Matrix (ι × Fin 4) (ι × Fin 4) ℝ :=
  fun i j =>
    !![B i.1 j.1, -F i.1 j.1, -C i.1 j.1, -D i.1 j.1;
       F i.1 j.1, B i.1 j.1, D i.1 j.1, -C i.1 j.1;
       -C j.1 i.1, D j.1 i.1, A i.1 j.1, -E i.1 j.1;
       -D j.1 i.1, -C j.1 i.1, E i.1 j.1, A i.1 j.1] i.2 j.2

def quadraticSummand (A B C D E F : Matrix ι ι ℝ)
    (x : ι × Fin 4 → ℝ) (p q : ι) : ℝ :=
  B p q * (x (p, 0) * x (q, 0) + x (p, 1) * x (q, 1)) +
  A p q * (x (p, 2) * x (q, 2) + x (p, 3) * x (q, 3)) -
  2 * C p q * (x (p, 0) * x (q, 2) + x (p, 1) * x (q, 3)) -
  2 * D p q * (x (p, 0) * x (q, 3) - x (p, 1) * x (q, 2)) -
  2 * F p q * x (p, 0) * x (q, 1) -
  2 * E p q * x (p, 2) * x (q, 3)

def residualSummand (A B C D E F : Matrix ι ι ℝ) (p q : ι) : ℝ :=
  A p q * B p q - E p q * F p q - C q p * C p q - D q p * D p q

variable [Fintype ι]

lemma double_sum_blocks (f : (ι × Fin 4) → (ι × Fin 4) → ℝ) :
    (∑ i, ∑ j, f i j) = ∑ p, ∑ q, ∑ a : Fin 4, ∑ b : Fin 4, f (p, a) (q, b) := by
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_comm]

lemma double_sum_symmetrize (f : ι → ι → ℝ) :
    (∑ p, ∑ q, (f p q + f q p) / 2) = ∑ p, ∑ q, f p q := by
  simp only [← Finset.sum_div, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun p q => f q p)]
  ring

variable (A B C D E F : Matrix ι ι ℝ)
variable (hA : ∀ p q, A q p = A p q) (hB : ∀ p q, B q p = B p q)
variable (hE : ∀ p q, E q p = -E p q) (hF : ∀ p q, F q p = -F p q)

omit [Fintype ι] in
include hA hB hE hF in
lemma blockMatrix_isHermitian : (blockMatrix A B C D E F).IsHermitian := by
  ext ⟨p, a⟩ ⟨q, b⟩
  fin_cases a <;> fin_cases b <;>
    simp [blockMatrix, Matrix.conjTranspose_apply, hA p q, hB p q, hE p q, hF p q]

include hA hB hE hF in
lemma blockMatrix_quadratic (x : ι × Fin 4 → ℝ) :
    star x ⬝ᵥ ((blockMatrix A B C D E F) *ᵥ x) =
      ∑ p, ∑ q, quadraticSummand A B C D E F x p q := by
  simp only [dotProduct, mulVec, Pi.star_apply, star_trivial, Finset.mul_sum]
  rw [double_sum_blocks]
  calc
    _ = ∑ p, ∑ q, (quadraticSummand A B C D E F x p q +
        quadraticSummand A B C D E F x q p) / 2 := by
      apply Finset.sum_congr rfl
      intro p _
      apply Finset.sum_congr rfl
      intro q _
      simp [Fin.sum_univ_succ, blockMatrix, quadraticSummand,
        hA p q, hB p q, hE p q, hF p q]
      ring
    _ = _ := double_sum_symmetrize _

/-- The signed reindexing used to compare the two pairs of frame vectors. -/
def blockSwap : Fin 4 → Fin 4 := ![2, 3, 0, 1]

def blockSign : Fin 4 → ℝ := ![1, -1, -1, 1]

def signedSubmatrix {κ : Type*} (M : Matrix ι ι ℝ) (f : κ → ι) (s : κ → ℝ) :
    Matrix κ κ ℝ := fun i j => s i * s j * M (f i) (f j)

omit [Fintype ι] in
lemma signed_submatrix_posSemidef {κ : Type*} [Fintype κ]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (f : κ → ι) (s : κ → ℝ) :
    (signedSubmatrix M f s).PosSemidef := by
  classical
  have h := (hM.submatrix f).mul_mul_conjTranspose_same (Matrix.diagonal s)
  have heq : signedSubmatrix M f s =
      Matrix.diagonal s * M.submatrix f f * (Matrix.diagonal s).conjTranspose := by
    ext i j
    simp [signedSubmatrix, Matrix.diagonal_mul, Matrix.mul_diagonal]
    ring
  rw [heq]
  exact h

include hA hB hE hF in
lemma blockMatrix_trace :
    ((blockMatrix A B C D E F) *
      (signedSubmatrix (blockMatrix A B C D E F)
        (fun i : ι × Fin 4 => (i.1, blockSwap i.2)) (fun i => blockSign i.2))).trace =
      4 * ∑ p, ∑ q, residualSummand A B C D E F p q := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [double_sum_blocks]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  simp [Fin.sum_univ_succ, blockMatrix, signedSubmatrix, blockSign, blockSwap, residualSummand,
    hA p q, hB p q, hE p q, hF p q]
  ring

include hA hB hE hF in
/-- The four-block trace argument, for an arbitrary finite complement index set. -/
theorem block_trace_nonneg
    (hQ : ∀ x : ι × Fin 4 → ℝ,
      0 ≤ ∑ p, ∑ q, quadraticSummand A B C D E F x p q) :
    0 ≤ ∑ p, ∑ q, residualSummand A B C D E F p q := by
  have hL : (blockMatrix A B C D E F).PosSemidef := by
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (blockMatrix_isHermitian A B C D E F hA hB hE hF)
    intro x
    rw [blockMatrix_quadratic A B C D E F hA hB hE hF]
    exact hQ x
  have hN := signed_submatrix_posSemidef hL
    (fun i : ι × Fin 4 => (i.1, blockSwap i.2)) (fun i => blockSign i.2)
  have ht := trace_mul_nonneg hL hN
  rw [blockMatrix_trace A B C D E F hA hB hE hF] at ht
  linarith

end Submission.Obl.SphereFlow__PIC__complement_trace_inequality
