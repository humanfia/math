/- Adapted from: here:o267
   Session x1028, commit 44cb49b0, Submission/Obl/k4_original_potential_reference_completion/ConicIrreducibility.lean.
   General conic-factor library export; the proofs are our own. -/
import Submission.Lib.K4CubicTests.ConicMatrix
import Submission.Lib.K4PotentialPlaneMenus.TopDegreeJets

/-! An actual nonsingular ternary conic is an irreducible polynomial,
so it is eligible for the degree-sized global factor palette. -/

namespace Submission.Lib.K4ConicFactorNets.ConicFactors

open MvPolynomial
open Submission.Lib.K4CubicTests
open Submission.Lib.K4PotentialPlaneMenus

noncomputable section

def hessian (P : MvPolynomial (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ := fun i j => eval x (pderiv i (pderiv j P))

lemma second_partial_zero_of_degree_le_one (P : MvPolynomial (Fin 3) ℝ)
    (hP : P.totalDegree ≤ 1) (i j : Fin 3) : pderiv i (pderiv j P) = 0 := by
  have hd := TopDegreeJets.pderiv_degree_drop P (d := 0) hP j
  have hc := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hd)
  rw [hc, pderiv_C]

lemma hessian_eq_zero_of_degree_le_one (P : MvPolynomial (Fin 3) ℝ)
    (hP : P.totalDegree ≤ 1) (x : Fin 3 → ℝ) : hessian P x = 0 := by
  ext i j
  simp only [hessian, second_partial_zero_of_degree_le_one P hP, map_zero,
    Matrix.zero_apply]

lemma degree_pos_of_nonunit (P : MvPolynomial (Fin 3) ℝ)
    (hP : P ≠ 0) (hu : ¬IsUnit P) : 1 ≤ P.totalDegree := by
  by_contra hn
  have hd : P.totalDegree = 0 := by omega
  have hc := totalDegree_eq_zero_iff_eq_C.mp hd
  have hnz : P.coeff 0 ≠ 0 := by intro hz; apply hP; rw [hc, hz, map_zero]
  exact hu (isUnit_iff_totalDegree_of_isReduced.mpr ⟨isUnit_iff_ne_zero.mpr hnz, hd⟩)

lemma det_hessian_linear_product (A B : MvPolynomial (Fin 3) ℝ)
    (hA : A.totalDegree ≤ 1) (hB : B.totalDegree ≤ 1) (x : Fin 3 → ℝ) :
    (hessian (A * B) x).det = 0 := by
  let u := fun i => eval x (pderiv i A)
  let v := fun i => eval x (pderiv i B)
  have he : hessian (A * B) x = Matrix.of (fun i j => u i * v j + v i * u j) := by
    ext i j
    simp only [hessian, pderiv_mul, map_add, map_mul,
      second_partial_zero_of_degree_le_one A hA,
      second_partial_zero_of_degree_le_one B hB, zero_mul, mul_zero,
      zero_add, add_zero, Matrix.of_apply, u, v]
    ring
  rw [he, Matrix.det_fin_three]
  simp only [Matrix.of_apply]
  ring

/-- A quadratic with a nonsingular Hessian in three variables cannot be a
product of two affine factors. This also permits a constant/linear part. -/
theorem irreducible_of_nonsingular_hessian (P : MvPolynomial (Fin 3) ℝ)
    (hP : P.totalDegree ≤ 2) (x : Fin 3 → ℝ) (hdet : (hessian P x).det ≠ 0) :
    Irreducible P := by
  have hnonlinear : ¬P.totalDegree ≤ 1 := by
    intro hd
    rw [hessian_eq_zero_of_degree_le_one P hd x] at hdet
    simp at hdet
  have hPnz : P ≠ 0 := by intro hz; apply hnonlinear; simp [hz]
  rw [irreducible_iff]
  refine ⟨?_, ?_⟩
  · intro hu
    exact hnonlinear (by rw [(isUnit_iff_totalDegree_of_isReduced.mp hu).2]; omega)
  · intro A B he
    by_contra hn
    push Not at hn
    have hAnz : A ≠ 0 := by intro hz; apply hPnz; rw [he, hz, zero_mul]
    have hBnz : B ≠ 0 := by intro hz; apply hPnz; rw [he, hz, mul_zero]
    have hdeg : A.totalDegree + B.totalDegree ≤ 2 := by
      rw [← totalDegree_mul_of_isDomain hAnz hBnz, ← he]
      exact hP
    have hApos := degree_pos_of_nonunit A hAnz hn.1
    have hBpos := degree_pos_of_nonunit B hBnz hn.2
    apply hdet
    rw [he]
    exact det_hessian_linear_product A B (by omega) (by omega) x

lemma hessian_matrixQuadratic (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q.IsSymm)
    (x : Fin 3 → ℝ) : hessian (matrixQuadratic Q) x = (2 : ℝ) • Q := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hessian, matrixQuadratic, Fin.sum_univ_succ, hQ.apply] <;> ring

/-- Nonsingular symmetric ternary conics belong to the irreducible-factor
palette of any nonzero polynomial they divide. -/
theorem matrixQuadratic_irreducible (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (hQ : Q.IsSymm) (hdet : Q.det ≠ 0) : Irreducible (matrixQuadratic Q) := by
  apply irreducible_of_nonsingular_hessian (matrixQuadratic Q)
    (matrixQuadratic_isHomogeneous Q).totalDegree_le (0 : Fin 3 → ℝ)
  rw [hessian_matrixQuadratic Q hQ, Matrix.det_smul]
  exact mul_ne_zero (by norm_num) hdet

end

end Submission.Lib.K4ConicFactorNets.ConicFactors
