import Submission.PfaffianBlockDet
import Submission.PfaffianPower

namespace Submission.PfaffianSquare

open Submission.ExteriorPfaffian Submission.PfaffianBlock
open Submission.PfaffianBlockDet Submission.PfaffianGaussian
open Submission.PfaffianDet Submission.PfaffianPower
open Submission.PfaffianRecurrence

theorem finSkewPfaffian_block (n : ℕ)
    (A : Matrix (Fin (2 * n + 2)) (Fin (2 * n + 2)) ℝ)
    (hskew : ∀ r c, A c r = -A r c)
    (hzero : ∀ i : Fin (2 * n),
      A 0 (PfaffianBlock.tailIndex (2 * n) i) = 0 ∧
        A 1 (PfaffianBlock.tailIndex (2 * n) i) = 0) :
    finSkewPfaffian (n + 1) A =
      A 0 1 * finSkewPfaffian n (PfaffianRecurrence.tailMatrix A) := by
  rw [finSkewPfaffian, finSkewPfaffian, skewPfaffian, skewPfaffian,
    topExteriorCoefficient_eq_topCoefficient,
    topExteriorCoefficient_eq_topCoefficient]
  change
    topCoefficient (skewTwoForm A ^ (n + 1)) / ((n + 1).factorial : ℝ) =
      A 0 1 *
        (topCoefficient
          (skewTwoForm (PfaffianRecurrence.tailMatrix A) ^ n) /
            (n.factorial : ℝ))
  rw [skewTwoForm_eq_head_add_tail A hskew hzero,
    head_add_tail_pow]
  have hmap :
      ExteriorAlgebra.map (tailCoordinate (2 * n))
          (skewTwoForm (PfaffianRecurrence.tailMatrix A)) ^ n =
        topCoefficient
            (skewTwoForm (PfaffianRecurrence.tailMatrix A) ^ n) •
          ExteriorAlgebra.map (tailCoordinate (2 * n))
            (wedgeBasis (α := Fin (2 * n)) Finset.univ) := by
    have htail := skewTwoForm_top_expansion n
      (PfaffianRecurrence.tailMatrix A)
    calc
      ExteriorAlgebra.map (tailCoordinate (2 * n))
          (skewTwoForm (PfaffianRecurrence.tailMatrix A)) ^ n =
          ExteriorAlgebra.map (tailCoordinate (2 * n))
            (skewTwoForm (PfaffianRecurrence.tailMatrix A) ^ n) := by
        rw [map_pow]
      _ =
          ExteriorAlgebra.map (tailCoordinate (2 * n))
            (topCoefficient
                (skewTwoForm (PfaffianRecurrence.tailMatrix A) ^ n) •
              wedgeBasis (α := Fin (2 * n)) Finset.univ) :=
        congrArg (ExteriorAlgebra.map (tailCoordinate (2 * n))) htail
      _ = _ := by rw [map_smul]
  rw [hmap]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [topCoefficient_smul, head_mul_tail_basis,
    topCoefficient_wedgeBasis_univ]
  have hfac : ((n + 1).factorial : ℝ) = (n + 1) * (n.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ n
  rw [hfac]
  field_simp

theorem finSkewPfaffian_sq_eq_det_of_pivot (n : ℕ)
    (A : Matrix (Fin (2 * n + 2)) (Fin (2 * n + 2)) ℝ)
    (hskew : ∀ r c, A c r = -A r c) (hpivot : A 0 1 ≠ 0)
    (ih : ∀ B : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ,
      (∀ r c, B c r = -B r c) → finSkewPfaffian n B ^ 2 = B.det) :
    finSkewPfaffian (n + 1) A ^ 2 = A.det := by
  let E := eliminatedMatrix A
  have hEskew : ∀ r c, E c r = -E r c := by
    intro r c
    exact eliminatedMatrix_swap A hskew r c
  have hEzero : ∀ i : Fin (2 * n),
      E 0 (PfaffianBlock.tailIndex (2 * n) i) = 0 ∧
        E 1 (PfaffianBlock.tailIndex (2 * n) i) = 0 := by
    intro i
    constructor
    · change eliminatedMatrix A 0
          (PfaffianGaussian.tailIndex (2 * n) i) = 0
      exact eliminatedMatrix_zero_tail A hskew hpivot i
    · change eliminatedMatrix A 1
          (PfaffianGaussian.tailIndex (2 * n) i) = 0
      exact eliminatedMatrix_one_tail A hskew hpivot i
  have hpfCongr : finSkewPfaffian (n + 1) E =
      finSkewPfaffian (n + 1) A := by
    simpa only [finSkewPfaffian, E, eliminatedMatrix,
      det_eliminationMatrix, one_mul] using
      (skewPfaffian_congr (n + 1) (by
        simp only [Fintype.card_fin]
        omega)
        (eliminationMatrix A) A)
  have hEhead : E 0 1 = A 0 1 := by
    simpa [E, PfaffianGaussian.headIndex] using
      (eliminatedMatrix_head A (0 : Fin 2) (1 : Fin 2))
  have htailSkew : ∀ r c,
      (PfaffianRecurrence.tailMatrix E) c r =
        -(PfaffianRecurrence.tailMatrix E) r c := by
    intro r c
    exact hEskew _ _
  have htail := ih (PfaffianRecurrence.tailMatrix E) htailSkew
  have hpfBlock := finSkewPfaffian_block n E hEskew hEzero
  have hdetBlock := det_eq_head_sq_mul_tail E hEskew hEzero
  calc
    finSkewPfaffian (n + 1) A ^ 2 =
        finSkewPfaffian (n + 1) E ^ 2 := by rw [hpfCongr]
    _ = (E 0 1 *
        finSkewPfaffian n (PfaffianRecurrence.tailMatrix E)) ^ 2 := by
      rw [hpfBlock]
    _ = E 0 1 ^ 2 * (PfaffianRecurrence.tailMatrix E).det := by
      rw [mul_pow, htail]
    _ = E.det := hdetBlock.symm
    _ = A.det := det_eliminatedMatrix A

theorem finSkewPfaffian_sq_eq_det : ∀ (n : ℕ)
    (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ),
    (∀ r c, A c r = -A r c) → finSkewPfaffian n A ^ 2 = A.det := by
  intro n
  induction n with
  | zero =>
      intro A _
      rw [finSkewPfaffian_zero]
      simp
  | succ n ih =>
      intro A hskew
      by_cases hA : A = 0
      · subst A
        rw [finSkewPfaffian, skewPfaffian,
          topExteriorCoefficient_eq_topCoefficient]
        change
          (topCoefficient
            (skewTwoForm
              (0 : Matrix (Fin (2 * (n + 1))) (Fin (2 * (n + 1))) ℝ) ^
                (n + 1)) /
              ((n + 1).factorial : ℝ)) ^ 2 =
            Matrix.det (0 : Matrix (Fin (2 * (n + 1)))
              (Fin (2 * (n + 1))) ℝ)
        rw [Matrix.det_zero]
        simp [skewTwoForm]
      · obtain ⟨r, c, hrc⟩ : ∃ r c, A r c ≠ 0 := by
          by_contra h
          push Not at h
          apply hA
          ext x y
          exact h x y
        have hrcNe : r ≠ c := by
          intro h
          subst c
          have hdiag := hskew r r
          apply hrc
          linarith
        let τ : Equiv.Perm (Fin (2 * (n + 1))) := Equiv.swap r 0
        let d : Fin (2 * (n + 1)) := τ c
        have hd0 : d ≠ 0 := by
          intro hd
          apply hrcNe
          apply τ.injective
          change τ r = τ c
          rw [show τ r = 0 by simp [τ], show τ c = d by rfl, hd]
        let υ : Equiv.Perm (Fin (2 * (n + 1))) := Equiv.swap d 1
        let σ : Equiv.Perm (Fin (2 * (n + 1))) := τ.trans υ
        have hσ0 : σ r = 0 := by
          change υ (τ r) = 0
          rw [show τ r = 0 by simp [τ]]
          exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hd0) (by simp)
        have hσ1 : σ c = 1 := by
          change υ (τ c) = 1
          change υ d = 1
          simp [υ]
        have hσsymm0 : σ.symm 0 = r := by
          apply σ.injective
          rw [σ.apply_symm_apply, hσ0]
        have hσsymm1 : σ.symm 1 = c := by
          apply σ.injective
          rw [σ.apply_symm_apply, hσ1]
        let B := Matrix.reindex σ σ A
        have hBskew : ∀ x y, B y x = -B x y := by
          intro x y
          change A (σ.symm y) (σ.symm x) = -A (σ.symm x) (σ.symm y)
          exact hskew _ _
        have hBpivot : B 0 1 ≠ 0 := by
          change A (σ.symm 0) (σ.symm 1) ≠ 0
          simpa [hσsymm0, hσsymm1] using hrc
        have hB := finSkewPfaffian_sq_eq_det_of_pivot n B hBskew
          hBpivot ih
        have hpfReindex : finSkewPfaffian (n + 1) B ^ 2 =
            finSkewPfaffian (n + 1) A ^ 2 := by
          simpa only [finSkewPfaffian, B] using
            (skewPfaffian_reindex_sq (n + 1) (by simp) σ A)
        calc
          finSkewPfaffian (n + 1) A ^ 2 =
              finSkewPfaffian (n + 1) B ^ 2 := hpfReindex.symm
          _ = B.det := hB
          _ = A.det := Matrix.det_reindex_self σ A

end Submission.PfaffianSquare
