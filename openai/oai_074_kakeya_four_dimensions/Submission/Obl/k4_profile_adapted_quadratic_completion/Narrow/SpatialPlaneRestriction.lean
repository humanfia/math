import Submission.Lib.K4ChartLifting.PolyAlgebra
import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.GraphHeightDerivatives

/-!
Affine visible/hidden plane restrictions of the SAME original four-variable
polynomial. Accepted affine substitution algebra supplies degree and partial
derivative identities without any coefficient estimates.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow

open MvPolynomial

noncomputable section

def spatialPlaneSubst (a v : Fin 4 → ℝ) (i : Fin 4) : MvPolynomial (Fin 3) ℝ :=
  C (a i) + X 0 * C (v i) + if i = 3 then X 1 else 0

def spatialPlanePoint (a v : Fin 4 → ℝ) (x w : ℝ) (i : Fin 4) : ℝ :=
  a i + x * v i + if i = 3 then w else 0

def spatialPlaneRestriction (a v : Fin 4 → ℝ) (P : MvPolynomial (Fin 4) ℝ) :
    MvPolynomial (Fin 3) ℝ := bind₁ (spatialPlaneSubst a v) P

theorem spatialPlaneSubst_degree (a v : Fin 4 → ℝ) (i : Fin 4) :
    (spatialPlaneSubst a v i).totalDegree ≤ 1 := by
  apply (totalDegree_add _ _).trans
  apply max_le
  · exact (totalDegree_add _ _).trans (max_le (by simp)
      ((totalDegree_mul _ _).trans (by simp)))
  · split_ifs <;> simp

theorem spatialPlaneRestriction_degree (a v : Fin 4 → ℝ) (P : MvPolynomial (Fin 4) ℝ) :
    (spatialPlaneRestriction a v P).totalDegree ≤ P.totalDegree :=
  Submission.Lib.K4ChartLifting.totalDegree_bind₁_le_of_le_one _
    (spatialPlaneSubst_degree a v) P

theorem eval_spatialPlaneRestriction (a v : Fin 4 → ℝ) (P : MvPolynomial (Fin 4) ℝ)
    (x w : ℝ) :
    eval ![x, w, 0] (spatialPlaneRestriction a v P) = eval (spatialPlanePoint a v x w) P := by
  change eval₂Hom (RingHom.id ℝ) ![x, w, 0] (bind₁ (spatialPlaneSubst a v) P) = _
  rw [eval₂Hom_bind₁]
  apply congrArg (fun z : Fin 4 → ℝ => eval z P)
  funext i
  by_cases hi : i = 3 <;> simp [spatialPlaneSubst, spatialPlanePoint, hi]

theorem pderiv_hidden_spatialPlaneSubst (a v : Fin 4 → ℝ) (i : Fin 4) :
    pderiv 1 (spatialPlaneSubst a v i) = if i = 3 then 1 else 0 := by
  by_cases hi : i = 3 <;> simp [spatialPlaneSubst, hi]

theorem pderiv_visible_spatialPlaneSubst (a v : Fin 4 → ℝ) (i : Fin 4) :
    pderiv 0 (spatialPlaneSubst a v i) = C (v i) := by
  by_cases hi : i = 3 <;> simp [spatialPlaneSubst, hi]

theorem pderiv_hidden_spatialPlaneRestriction (a v : Fin 4 → ℝ)
    (P : MvPolynomial (Fin 4) ℝ) :
    pderiv 1 (spatialPlaneRestriction a v P) = spatialPlaneRestriction a v (pderiv 3 P) := by
  rw [spatialPlaneRestriction, Submission.Lib.K4ChartLifting.pderiv_bind₁]
  simp only [pderiv_hidden_spatialPlaneSubst]
  simp [spatialPlaneRestriction]
  
theorem pderiv_visible_spatialPlaneRestriction (a v : Fin 4 → ℝ)
    (P : MvPolynomial (Fin 4) ℝ) :
    pderiv 0 (spatialPlaneRestriction a v P) =
      ∑ i, spatialPlaneRestriction a v (pderiv i P) * C (v i) := by
  rw [spatialPlaneRestriction, Submission.Lib.K4ChartLifting.pderiv_bind₁]
  simp only [pderiv_visible_spatialPlaneSubst, spatialPlaneRestriction]

theorem eval_hidden_spatialPlaneRestriction (a v : Fin 4 → ℝ)
    (P : MvPolynomial (Fin 4) ℝ) (x w : ℝ) :
    eval ![x, w, 0] (pderiv 1 (spatialPlaneRestriction a v P)) =
      eval (spatialPlanePoint a v x w) (pderiv 3 P) := by
  rw [pderiv_hidden_spatialPlaneRestriction, eval_spatialPlaneRestriction]

theorem eval_visible_spatialPlaneRestriction (a v : Fin 4 → ℝ)
    (P : MvPolynomial (Fin 4) ℝ) (x w : ℝ) :
    eval ![x, w, 0] (pderiv 0 (spatialPlaneRestriction a v P)) =
      ∑ i, eval (spatialPlanePoint a v x w) (pderiv i P) * v i := by
  rw [pderiv_visible_spatialPlaneRestriction]
  simp only [eval_sum, eval_mul, eval_C, eval_spatialPlaneRestriction]

theorem eval_relativePlaneJacobian_spatialPlaneRestriction
    (a v : Fin 4 → ℝ) (Q R : MvPolynomial (Fin 4) ℝ) (x w : ℝ) :
    eval ![x, w, 0] (relativePlaneJacobian
      (spatialPlaneRestriction a v Q) (spatialPlaneRestriction a v R)) =
      eval (spatialPlanePoint a v x w) (pderiv 3 Q) *
        (∑ i, eval (spatialPlanePoint a v x w) (pderiv i R) * v i) -
      eval (spatialPlanePoint a v x w) (pderiv 3 R) *
        (∑ i, eval (spatialPlanePoint a v x w) (pderiv i Q) * v i) := by
  simp only [relativePlaneJacobian, eval_sub, eval_mul,
    eval_hidden_spatialPlaneRestriction, eval_visible_spatialPlaneRestriction]

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
