-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/Fourier.lean.
import Submission.Obl.Piccirillo__leeBoundariesAreCycles.ColorCube
import Mathlib.LinearAlgebra.Matrix.Kronecker

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes

open Submission.Obl.Piccirillo__leeBoundariesAreCycles
open Matrix
open scoped Classical Kronecker
noncomputable section

namespace Fourier

abbrev Labels (I : Type*) := I → Bool

/-- Columns of the Lee character basis, indexed by the circle colors. -/
def basis (I : Type*) [Fintype I] : Matrix (Labels I) (Labels I) ℂ :=
  fun x c => tensorCoeff c x

/-- The inverse transform, with standard circle labels on its columns. -/
def dual (I : Type*) [Fintype I] : Matrix (Labels I) (Labels I) ℂ :=
  fun c x => dualTensorCoeff c x

theorem basis_dual (I : Type*) [Fintype I] : basis I * dual I = 1 := by
  ext x y
  exact (tensorCoeff_complete x y).trans Matrix.one_apply.symm

theorem dual_basis (I : Type*) [Fintype I] : dual I * basis I = 1 :=
  mul_eq_one_comm.mp (basis_dual I)

variable {I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

theorem basis_chart {A : Type*} [Fintype A] (e : I ⊕ J ≃ A) :
    (basis A).submatrix (chartLabels e).symm (chartLabels e).symm = basis I ⊗ₖ basis J := by
  ext ⟨x,y⟩ ⟨c,d⟩
  simpa [basis, Matrix.kronecker_apply] using
    tensorCoeff_chart e ((chartLabels e).symm (c,d)) ((chartLabels e).symm (x,y))

/-- When some circles become internal, their colored indices become ordinary
unit/X labels. The other colors remain as external indices. -/
def expose (C : Matrix (Labels K × Labels L) (Labels I × Labels J) ℂ) :
    Matrix (Labels K × Labels L) (Labels I × Labels J) ℂ :=
  (basis K ⊗ₖ (1 : Matrix (Labels L) (Labels L) ℂ)) * C *
    (dual I ⊗ₖ (1 : Matrix (Labels J) (Labels J) ℂ))

theorem expose_apply (C : Matrix (Labels K × Labels L) (Labels I × Labels J) ℂ)
    (y : Labels K) (v : Labels L) (x : Labels I) (u : Labels J) :
    expose C (y,v) (x,u) = ∑ a, ∑ b, tensorCoeff a y * C (a,v) (b,u) * dualTensorCoeff b x := by
  simp only [expose, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply,
    Matrix.one_apply, basis, dual, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_mul]
  calc
    _ = ∑ b, ∑ a, tensorCoeff a y * C (a,v) (b,u) * dualTensorCoeff b x := by
      apply Finset.sum_congr rfl
      intro b _
      rw [Fintype.sum_eq_single u (fun d hd => Finset.sum_eq_zero
        (fun a _ => ite_eq_right hd))]
      simp
    _ = _ := Finset.sum_comm


/-- A total matrix, known in the full character basis, in the new mixed
basis with the internal circles retained as ordinary labels. -/
theorem expose_intertwines (D C : Matrix (Labels K × Labels L) (Labels I × Labels J) ℂ)
    (h : D * (basis I ⊗ₖ basis J) = (basis K ⊗ₖ basis L) * C) :
    D * ((1 : Matrix (Labels I) (Labels I) ℂ) ⊗ₖ basis J) =
      ((1 : Matrix (Labels K) (Labels K) ℂ) ⊗ₖ basis L) * expose C := by
  have hin : (basis I ⊗ₖ basis J) * (dual I ⊗ₖ (1 : Matrix (Labels J) (Labels J) ℂ)) =
      (1 : Matrix (Labels I) (Labels I) ℂ) ⊗ₖ basis J := by
    rw [← Matrix.mul_kronecker_mul,basis_dual,Matrix.mul_one]
  have hout : ((1 : Matrix (Labels K) (Labels K) ℂ) ⊗ₖ basis L) *
      (basis K ⊗ₖ (1 : Matrix (Labels L) (Labels L) ℂ)) = basis K ⊗ₖ basis L := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul,Matrix.mul_one]
  rw [← hin, ← Matrix.mul_assoc, h, expose, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hout]

/-- Change the grouping of circle labels simultaneously in the standard
matrix and in its colored representation. -/
theorem expose_chart {A B : Type*} [Fintype A] [Fintype B]
    (i : I ⊕ J ≃ A) (k : K ⊕ L ≃ B) (D C : Matrix (Labels B) (Labels A) ℂ)
    (intertwines : D * basis A = basis B * C) :
    (D.submatrix (chartLabels k).symm (chartLabels i).symm) *
        ((1 : Matrix (Labels I) (Labels I) ℂ) ⊗ₖ basis J) =
      ((1 : Matrix (Labels K) (Labels K) ℂ) ⊗ₖ basis L) *
        expose (C.submatrix (chartLabels k).symm (chartLabels i).symm) := by
  apply expose_intertwines
  rw [← basis_chart i, ← basis_chart k, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
    intertwines]

end Fourier
end
end Submission.Obl.Piccirillo__shearedUpperUnitVanishes
