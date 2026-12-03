import Submission.Obl.Root.WeakMidpointDensity
import Mathlib.Analysis.InnerProductSpace.Positive

open Set
open scoped Matrix MatrixOrder

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.Root.WeakMidpointDensity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Orthonormal coordinates for the weak Hessian, preserving determinant and positivity. -/
noncomputable def hessianMatrix (A : E →L[ℝ] E) :
    Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
  LinearMap.toMatrix (stdOrthonormalBasis ℝ E).toBasis (stdOrthonormalBasis ℝ E).toBasis A.toLinearMap

@[simp] theorem hessianMatrix_det (A : E →L[ℝ] E) : (hessianMatrix A).det = A.det :=
  LinearMap.det_toMatrix _ _

@[simp] theorem hessianMatrix_add (A B : E →L[ℝ] E) :
    hessianMatrix (A + B) = hessianMatrix A + hessianMatrix B := by
  change (LinearMap.toMatrix _ _) (A.toLinearMap + B.toLinearMap) = _
  exact map_add _ _ _

@[simp] theorem hessianMatrix_smul (a : ℝ) (A : E →L[ℝ] E) :
    hessianMatrix (a • A) = a • hessianMatrix A := by
  change (LinearMap.toMatrix _ _) (a • A.toLinearMap) = _
  exact map_smul _ _ _

theorem hessianMatrix_posDef {A : E →L[ℝ] E} (hA : A.IsPositive) (hd : A.det ≠ 0) :
    (hessianMatrix A).PosDef := by
  have hs : (hessianMatrix A).PosSemidef :=
    (LinearMap.posSemidef_toMatrix_iff (stdOrthonormalBasis ℝ E)).mpr hA.toLinearMap
  exact hs.posDef_iff_det_ne_zero.mpr (by simpa only [hessianMatrix_det] using hd)

theorem det_pos_of_positive_nonsingular {A : E →L[ℝ] E}
    (hA : A.IsPositive) (hd : A.det ≠ 0) : 0 < A.det := by
  simpa only [hessianMatrix_det] using (hessianMatrix_posDef hA hd).det_pos

/-- The midpoint density gain in the continuous-linear-map form produced by
almost-everywhere convex transport Hessians. -/
theorem midpoint_density_linear {P Q : E →L[ℝ] E}
    (hP : P.IsPositive) (hQ : Q.IsPositive) (hdP : P.det ≠ 0) (hdQ : Q.det ≠ 0)
    {V : E → ℝ} (hV : ContDiff ℝ 2 V) {b uplus uminus : ℝ}
    (hbound : ∀ x v, b * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ V) x v v)
    (p q : E) (hp : Real.log |P.det| = V p - uplus)
    (hq : Real.log |Q.det| = V q - uminus) :
    Real.exp (-(uplus + uminus) / 2 + b * ‖p - q‖ ^ 2 / 8) ≤
      |((1 / 2 : ℝ) • (P + Q)).det| * Real.exp (-V ((1 / 2 : ℝ) • (p + q))) := by
  have hP' := hessianMatrix_posDef hP hdP
  have hQ' := hessianMatrix_posDef hQ hdQ
  have hp' : Real.log (hessianMatrix P).det = V p - uplus := by
    simpa only [hessianMatrix_det, abs_of_pos (det_pos_of_positive_nonsingular hP hdP)] using hp
  have hq' : Real.log (hessianMatrix Q).det = V q - uminus := by
    simpa only [hessianMatrix_det, abs_of_pos (det_pos_of_positive_nonsingular hQ hdQ)] using hq
  have hm : 0 < ((1 / 2 : ℝ) • (P + Q)).det := by
    have hh := (hP'.add hQ').smul (show (0 : ℝ) < 1 / 2 by norm_num) |>.det_pos
    simpa only [← hessianMatrix_add, ← hessianMatrix_smul, hessianMatrix_det] using hh
  have hh := midpoint_density hP' hQ' hV hbound p q hp' hq'
  simpa only [← hessianMatrix_add, ← hessianMatrix_smul, hessianMatrix_det, abs_of_pos hm] using hh

/-- The strict-factor version in weak-Hessian coordinates. -/
theorem midpoint_density_factor_linear {P Q : E →L[ℝ] E}
    (hP : P.IsPositive) (hQ : Q.IsPositive) (hdP : P.det ≠ 0) (hdQ : Q.det ≠ 0)
    {V : E → ℝ} (hV : ContDiff ℝ 2 V) {b a H δ uplus uminus u : ℝ}
    (hb : 0 < b) (hH : 0 < H) (ha : H ^ 2 / Real.sqrt b < a)
    (hbound : ∀ x v, b * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ V) x v v)
    (p q : E) (hp : Real.log |P.det| = V p - uplus)
    (hq : Real.log |Q.det| = V q - uminus)
    (hsource : (uplus + uminus) / 2 ≤ u + H ^ 2 / 2)
    (hδ : 2 * a < δ) (hinc : δ ≤ ‖p - q‖ * H) :
    factor b a H * Real.exp (-u) ≤
      |((1 / 2 : ℝ) • (P + Q)).det| * Real.exp (-V ((1 / 2 : ℝ) • (p + q))) := by
  have hP' := hessianMatrix_posDef hP hdP
  have hQ' := hessianMatrix_posDef hQ hdQ
  have hp' : Real.log (hessianMatrix P).det = V p - uplus := by
    simpa only [hessianMatrix_det, abs_of_pos (det_pos_of_positive_nonsingular hP hdP)] using hp
  have hq' : Real.log (hessianMatrix Q).det = V q - uminus := by
    simpa only [hessianMatrix_det, abs_of_pos (det_pos_of_positive_nonsingular hQ hdQ)] using hq
  have hm : 0 < ((1 / 2 : ℝ) • (P + Q)).det := by
    have hh := (hP'.add hQ').smul (show (0 : ℝ) < 1 / 2 by norm_num) |>.det_pos
    simpa only [← hessianMatrix_add, ← hessianMatrix_smul, hessianMatrix_det] using hh
  have hh := midpoint_density_factor hP' hQ' hV hb hH ha hbound p q hp' hq' hsource hδ hinc
  simpa only [← hessianMatrix_add, ← hessianMatrix_smul, hessianMatrix_det, abs_of_pos hm] using hh

end Submission.Obl.Root.WeakMidpointDensity
