import Submission.Obl.k4_profile_adapted_quadratic_completion.QuadraticRuling.Representation

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.QuadraticRuling
open Matrix MvPolynomial
open Submission.Lib.K4CubicTests
noncomputable section

/-- A homogeneous direction has zero homogenizing coordinate. -/
def homogeneousDirection (v : Fin 4 → ℝ) : Fin 5 → ℝ := Fin.snoc v 0

theorem affinePoint_line (x v : Fin 4 → ℝ) (t : ℝ) :
    affinePoint (fun i => x i+t*v i) = affinePoint x+t • homogeneousDirection v := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · change (1:ℝ) = 1+t*homogeneousDirection v (Fin.last 4)
    simp only [homogeneousDirection,Fin.snoc_last,mul_zero,add_zero]
  · simp [homogeneousDirection]

theorem homogeneous_tangent (P : MvPolynomial (Fin 4) ℝ) (hP : P.totalDegree ≤ 2)
    (x v : Fin 4 → ℝ) :
    2*(homogeneousMatrix P).toBilin' (affinePoint x) (homogeneousDirection v) =
      ∑ i, eval x (pderiv i P)*v i := by
  let A := homogeneousMatrix P
  let a := affinePoint x
  let d := homogeneousDirection v
  have hsym := (Matrix.isSymm_toBilin'_iff_isSymm.mpr (homogeneousMatrix_symm P)).eq
  have heq (t : ℝ) : eval (fun i => x i+t*v i) P =
      A.toBilin' a a + 2*t*A.toBilin' a d + t^2*A.toBilin' d d := by
    rw [← homogeneousMatrix_eval P hP,affinePoint_line]
    exact bilinear_row_identity A.toBilin' hsym a d t
  have hd₁ := hasDerivAt_eval_polynomial_line P x v (0:ℝ)
  simp only [zero_mul,add_zero] at hd₁
  simp only [polynomialDirectionalDerivative,map_sum,map_mul,eval_C] at hd₁
  have hd₂ : HasDerivAt (fun t : ℝ => A.toBilin' a a +
      2*t*A.toBilin' a d+t^2*A.toBilin' d d) (2*A.toBilin' a d) 0 := by
    convert ((hasDerivAt_const (0:ℝ) (A.toBilin' a a)).add
      (((hasDerivAt_id (0:ℝ)).const_mul 2).mul_const (A.toBilin' a d))).add
      (((hasDerivAt_id (0:ℝ)).pow 2).mul_const (A.toBilin' d d)) using 1 <;>
      first | rfl | norm_num
  simpa only [mul_comm] using hd₂.unique
    (hd₁.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun t => (heq t).symm)))

@[simp] theorem homogeneousDirection_last (v : Fin 4 → ℝ) :
    homogeneousDirection v (4 : Fin 5) = 0 := by
  change (Fin.snoc v (0:ℝ) : Fin 5 → ℝ) (Fin.last 4) = 0
  rw [Fin.snoc_last]

def tangentCoefficient (P : MvPolynomial (Fin 4) ℝ) (x : Fin 4 → ℝ) (i : Fin 4) : ℝ :=
  (homogeneousMatrix P).toBilin' (affinePoint x) (homogeneousDirection (Pi.single i 1))

/-- The hidden coordinate of the homogeneous tangent is HALF the actual
native hidden derivative. The lower bound is therefore inherited exactly. -/
theorem two_tangentCoefficient (P : MvPolynomial (Fin 4) ℝ) (hP : P.totalDegree ≤ 2)
    (x : Fin 4 → ℝ) (i : Fin 4) :
    2*tangentCoefficient P x i = eval x (pderiv i P) := by
  have h := homogeneous_tangent P hP x (Pi.single i 1)
  simpa [Pi.single_apply, tangentCoefficient] using h

theorem tangent_hidden_floor (P : MvPolynomial (Fin 4) ℝ) (hP : P.totalDegree ≤ 2)
    (x : Fin 4 → ℝ) {B kappa : ℝ} (hk : 0 < kappa)
    (hfloor : B/kappa ≤ |eval x (pderiv (3 : Fin 4) P)|) :
    B/(2*kappa) ≤ |tangentCoefficient P x 3| := by
  rw [← two_tangentCoefficient P hP x 3, abs_mul] at hfloor
  norm_num only [abs_of_pos (by norm_num : (0:ℝ) < 2)] at hfloor
  apply (div_le_iff₀ (by positivity : 0 < 2*kappa)).mpr
  have h := (div_le_iff₀ hk).mp hfloor
  nlinarith

/-- Every component of the tangent is read from the actual polynomial,
so a later strip normal never supplies an independent tangent oracle. -/
theorem tangent_evaluation (P : MvPolynomial (Fin 4) ℝ) (hP : P.totalDegree ≤ 2)
    (x v : Fin 4 → ℝ) :
    (homogeneousMatrix P).toBilin' (affinePoint x) (homogeneousDirection v) =
      ∑ i, tangentCoefficient P x i*v i := by
  have h := homogeneous_tangent P hP x v
  have hs : (∑ i, eval x (pderiv i P)*v i) =
      2*∑ i, tangentCoefficient P x i*v i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← two_tangentCoefficient P hP x i]
    ring
  rw [hs] at h
  linarith

/-- Nearconstant row values manufacture the actual tangent constraint,
including its small error. -/
theorem tangent_bound_of_row_values (P : MvPolynomial (Fin 4) ℝ)
    (hP : P.totalDegree ≤ 2) (x v : Fin 4 → ℝ) (c E : ℝ)
    (h0 : |eval x P-c| ≤ E)
    (hp : |eval (fun i => x i+v i) P-c| ≤ E)
    (hm : |eval (fun i => x i-v i) P-c| ≤ E) :
    |∑ i, tangentCoefficient P x i*v i| ≤ E := by
  let A := levelMatrix (homogeneousMatrix P) c
  have hsym := (Matrix.isSymm_toBilin'_iff_isSymm.mpr
    (levelMatrix_symm _ (homogeneousMatrix_symm P) c)).eq
  have h0' : |A.toBilin' (affinePoint x) (affinePoint x)| ≤ E := by
    rw [homogeneousMatrix_level_eval P hP]
    exact h0
  have hp' : |A.toBilin' (affinePoint x+homogeneousDirection v)
      (affinePoint x+homogeneousDirection v)| ≤ E := by
    have hx := affinePoint_line x v (1:ℝ)
    simp only [one_mul,one_smul] at hx
    rw [← hx,homogeneousMatrix_level_eval P hP]
    exact hp
  have hm' : |A.toBilin' (affinePoint x-homogeneousDirection v)
      (affinePoint x-homogeneousDirection v)| ≤ E := by
    have hx := affinePoint_line x v (-1:ℝ)
    simp only [neg_one_mul,neg_one_smul,← sub_eq_add_neg] at hx
    rw [← hx,homogeneousMatrix_level_eval P hP]
    exact hm
  have h := (bilinear_row_bounds A.toBilin' hsym (affinePoint x)
    (homogeneousDirection v) h0' hp' hm').1
  change |(levelMatrix (homogeneousMatrix P) c).toBilin'
    (affinePoint x) (homogeneousDirection v)| ≤ E at h
  rw [bilinear_levelMatrix,homogeneousDirection_last,mul_zero,sub_zero,
    tangent_evaluation P hP] at h
  exact h

end
end Submission.Obl.k4_profile_adapted_quadratic_completion.QuadraticRuling
