import Submission.PfaffianGaussian
import Submission.PfaffianRecurrence

namespace Submission.PfaffianBlockDet

open Submission.PfaffianBlock Submission.PfaffianRecurrence

def headTailEquiv (m : ℕ) : Fin 2 ⊕ Fin m ≃ Fin (m + 2) where
  toFun
    | Sum.inl i => headIndex m i
    | Sum.inr i => tailIndex m i
  invFun x := if h : x.val < 2 then
      Sum.inl ⟨x.val, h⟩
    else
      Sum.inr ⟨x.val - 2, by omega⟩
  left_inv x := by
    cases x with
    | inl i =>
        have hi : (headIndex m i).val < 2 := i.isLt
        dsimp only
        rw [dif_pos hi]
        apply congrArg Sum.inl
        apply Fin.ext
        rfl
    | inr i =>
        have hi : ¬(tailIndex m i).val < 2 := by
          simp [tailIndex]
        dsimp only
        rw [dif_neg hi]
        apply congrArg Sum.inr
        apply Fin.ext
        simp [tailIndex]
  right_inv x := by
    by_cases h : x.val < 2
    · dsimp only
      rw [dif_pos h]
      apply Fin.ext
      rfl
    · dsimp only
      rw [dif_neg h]
      apply Fin.ext
      change (x.val - 2) + 2 = x.val
      omega

noncomputable def headMatrix {m : ℕ}
    (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => A (headIndex m i) (headIndex m j)

theorem submatrix_headTailEquiv_eq_fromBlocks {m : ℕ}
    (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)
    (hskew : ∀ r c, A c r = -A r c)
    (hzero : ∀ i : Fin m,
      A 0 (tailIndex m i) = 0 ∧ A 1 (tailIndex m i) = 0) :
    A.submatrix (headTailEquiv m) (headTailEquiv m) =
      Matrix.fromBlocks (headMatrix A) 0 0 (tailMatrix A) := by
  ext r c
  cases r with
  | inl r =>
      cases c with
      | inl c => rfl
      | inr c =>
          fin_cases r
          · exact (hzero c).1
          · exact (hzero c).2
  | inr r =>
      cases c with
      | inl c =>
          fin_cases c
          · change A (tailIndex m r) 0 = 0
            rw [hskew 0 (tailIndex m r), (hzero r).1, neg_zero]
          · change A (tailIndex m r) 1 = 0
            rw [hskew 1 (tailIndex m r), (hzero r).2, neg_zero]
      | inr c => rfl

theorem det_headMatrix {m : ℕ}
    (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)
    (hskew : ∀ r c, A c r = -A r c) :
    (headMatrix A).det = A 0 1 ^ 2 := by
  have h00 : A 0 0 = 0 := by
    have h := hskew 0 0
    linarith
  have h11 : A 1 1 = 0 := by
    have h := hskew 1 1
    linarith
  rw [Matrix.det_fin_two]
  change A 0 0 * A 1 1 - A 0 1 * A 1 0 = A 0 1 ^ 2
  rw [h00, h11, hskew 0 1]
  ring

theorem det_eq_head_sq_mul_tail {m : ℕ}
    (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)
    (hskew : ∀ r c, A c r = -A r c)
    (hzero : ∀ i : Fin m,
      A 0 (tailIndex m i) = 0 ∧ A 1 (tailIndex m i) = 0) :
    A.det = A 0 1 ^ 2 * (tailMatrix A).det := by
  calc
    A.det = (A.submatrix (headTailEquiv m) (headTailEquiv m)).det := by
      rw [Matrix.det_submatrix_equiv_self]
    _ = (Matrix.fromBlocks (headMatrix A) 0 0 (tailMatrix A)).det := by
      rw [submatrix_headTailEquiv_eq_fromBlocks A hskew hzero]
    _ = (headMatrix A).det * (tailMatrix A).det := by
      rw [Matrix.det_fromBlocks_zero₂₁]
    _ = A 0 1 ^ 2 * (tailMatrix A).det := by
      rw [det_headMatrix A hskew]

end Submission.PfaffianBlockDet
