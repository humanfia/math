import Submission.P2M.Context_2a05e41f2ec04218ba4500fab4b52552
import Submission.Theorems.Thm_Geometry_Equichordal_complexEndpointFlip_hasStrictFDerivAt
import Submission.Theorems.Thm_Geometry_Equichordal_complexEndpointFlipDerivative_eigenvalues
import Submission.Theorems.Thm_Geometry_Equichordal_complexEndpointFlip_real_compatibility
import Submission.Definitions.Def_Geometry_Equichordal_AxialDynamics
import Mathlib.Tactic
                                                                              
                                                                                  
                                                                               
                                                         
                     

open LeanEval.Geometry.Equichordal Geometry.Equichordal
open Metric Set
open scoped ComplexOrder

private theorem squaredRadius_axis (o x : ℝ) :
    complexSquaredRadius (axisPoint o) (complexifyPoint (axisPoint x)) =
      (‖axisPoint x - axisPoint o‖ : ℂ) ^ 2 := by
  have hn : ‖axisPoint x - axisPoint o‖ = |x - o| := by
    have he : axisPoint x - axisPoint o = axisPoint (x - o) := by
      ext i
      fin_cases i <;> simp [axisPoint]
    rw [he]
    simp [axisPoint, EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
  rw [hn]
  simp [complexSquaredRadius, complexifyPoint, axisPoint]
  norm_cast
  exact (sq_abs (x - o)).symm

private theorem sqrtRadius_axis (o x : ℝ) :
    Complex.sqrt (complexSquaredRadius (axisPoint o) (complexifyPoint (axisPoint x))) =
      (‖axisPoint x - axisPoint o‖ : ℂ) := by
  rw [squaredRadius_axis]
  rw [← Complex.ofReal_pow, Complex.sqrt_of_nonneg (by exact_mod_cast sq_nonneg ‖axisPoint x - axisPoint o‖)]
  simp only [Complex.ofReal_re, Real.sqrt_sq (norm_nonneg _)]

 theorem _root_.P2M_Sol_b36816fbaf6b41d793b10ee3b4f7f633.solution (o x : ℝ) (hp : axisPoint x ∈ flipDomain (axisPoint o))
    (v : AffinePoint) :
    fderiv ℂ (complexEndpointFlip (axisPoint o))
      (complexifyPoint (axisPoint x)) v =
      (v.1, ((-(1 - ‖axisPoint x - axisPoint o‖) /
        ‖axisPoint x - axisPoint o‖ : ℝ) : ℂ) * v.2) := by
  have hmem := (complexEndpointFlip_real_compatibility hp).1
  have hd := complexEndpointFlip_hasStrictFDerivAt hmem.1
  rw [hd.hasFDerivAt.fderiv]
  have hq : complexSquaredRadius (axisPoint o) (complexifyPoint (axisPoint x)) ≠ 0 :=
    Complex.slitPlane_ne_zero hmem.1
  have he := complexEndpointFlipDerivative_eigenvalues hq
  let L := complexEndpointFlipDerivative (axisPoint o) (complexifyPoint (axisPoint x))
  have hx : x - o ≠ 0 := by
    intro h
    have hxo : x = o := sub_eq_zero.mp h
    subst x
    simpa [flipDomain] using hp
  have hxC : (x - o : ℂ) ≠ 0 := by exact_mod_cast hx
  have hr : L (1, 0) = (1, 0) := by
    have ha : complexifyPoint (axisPoint x) - complexifyPoint (axisPoint o) =
        (x - o : ℂ) • ((1 : ℂ), (0 : ℂ)) := by
      ext <;> simp [complexifyPoint, axisPoint]
    have heq := he.1
    rw [ha, map_smul] at heq
    exact (smul_right_injective _ hxC) heq
  have ht : L (0, 1) =
      ((-(1 - ‖axisPoint x - axisPoint o‖) /
        ‖axisPoint x - axisPoint o‖ : ℝ) : ℂ) • ((0 : ℂ), (1 : ℂ)) := by
    have ht := he.2 ((0 : ℂ), (1 : ℂ)) (by
      simp [complexRadialLinearForm, complexifyPoint, axisPoint])
    rw [sqrtRadius_axis] at ht
    simpa using ht
  have hv : v = v.1 • ((1 : ℂ), (0 : ℂ)) + v.2 • ((0 : ℂ), (1 : ℂ)) := by
    ext <;> simp
  change L v = _
  conv_lhs => rw [hv, map_add, map_smul, map_smul, hr, ht]
  ext <;> simp [mul_comm]

