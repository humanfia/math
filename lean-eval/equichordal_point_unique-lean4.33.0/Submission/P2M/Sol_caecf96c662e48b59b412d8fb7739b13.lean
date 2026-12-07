import Submission.P2M.Context_4fd9c70a406b49ff953a085d68f913af
import Submission.Definitions.Def_Geometry_Equichordal_CenteredEndpointMap
import Submission.Definitions.Def_Geometry_Equichordal_AxialDynamics
import Submission.Definitions.Def_Geometry_Equichordal_CartesianAffine
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
                                                               
                                                         
                                                           
                          
                              
                              

open Geometry.Equichordal LeanEval.Geometry.Equichordal

theorem _root_.P2M_Sol_caecf96c662e48b59b412d8fb7739b13.solution (b : ℝ) (p q : Plane)
    (hq : ‖q + axisPoint b‖ < 1)
    (hrel : CartesianAffineRelation (b : ℂ) (complexifyPoint p) (complexifyPoint q)) :
    q = centeredEndpointMap (axisPoint b) p := by
  have hunit : (p 0 + q 0)^2 + (p 1 + q 1)^2 = 1 := by
    have h := congrArg Complex.re hrel.1
    simpa [complexifyPoint, ← Complex.ofReal_add, ← Complex.ofReal_pow] using h
  have hcross : (p 0 - b) * (p 1 + q 1) - p 1 * (p 0 + q 0) = 0 := by
    have h := congrArg Complex.re hrel.2
    simp only [complexifyPoint, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
      ← Complex.ofReal_add, Complex.ofReal_re] at h
    nlinarith
  let d : Plane := p + q
  let r : ℝ := (p 0 - b) * (p 0 + q 0) + p 1 * (p 1 + q 1)
  have hd : ‖d‖ = 1 := by
    simp [d, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs,
      sq_abs, hunit]
  have hp : p - axisPoint b = r • d := by
    ext i
    fin_cases i
    · change p 0 - b = r * (p 0 + q 0)
      dsimp [r]
      nlinarith [congrArg (fun t : ℝ => (p 0 - b) * t) hunit,
        congrArg (fun t : ℝ => (p 1 + q 1) * t) hcross]
    · change p 1 - 0 = r * (p 1 + q 1)
      dsimp [r]
      nlinarith [congrArg (fun t : ℝ => p 1 * t) hunit,
        congrArg (fun t : ℝ => (p 0 + q 0) * t) hcross]
  have hqeq : q + axisPoint b = (1-r) • d := by
    rw [sub_smul, one_smul, ← hp]
    dsimp [d]
    abel
  have hr : 0 < r := by
    rw [hqeq, norm_smul, Real.norm_eq_abs, hd, mul_one] at hq
    have := (abs_lt.mp hq).2
    linarith
  have hnorm : ‖p - axisPoint b‖ = r := by
    rw [hp, norm_smul, Real.norm_eq_abs, abs_of_pos hr, hd, mul_one]
  rw [centeredEndpointMap, endpointFlip, hnorm, hp, smul_smul,
    inv_mul_cancel₀ hr.ne', one_smul]
  dsimp [d]
  abel

