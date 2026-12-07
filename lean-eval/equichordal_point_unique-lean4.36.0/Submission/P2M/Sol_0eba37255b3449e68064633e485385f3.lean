import Submission.P2M.Context_c08cadedbdea4a8fbbdf3b4dd4315d83
import Submission.Definitions.Def_Geometry_Equichordal_VerticalReflection
import Submission.Theorems.Thm_Geometry_Equichordal_endpointFlip_isometry_equivariance
                                                              
                                                                           

open LeanEval.Geometry.Equichordal Geometry.Equichordal
open Metric Set

theorem _root_.P2M_Sol_0eba37255b3449e68064633e485385f3.solution (b : ℝ) (X : Plane) :
    tdynFormula b (reflectVertical X) = reflectVertical (tdynFormula (-b) X) ∧
    (reflectVertical X ∈ dynDomain b ↔ X ∈ dynDomain (-b)) := by
  have haxis (a : ℝ) : verticalReflection (axisPoint a) = axisPoint (-a) := by
    ext i
    fin_cases i <;>
      simp [verticalReflection, axisPoint, LinearIsometryEquiv.piLpCongrRight_apply]
  have hflip (a : ℝ) (p : Plane) :
      endpointFlip (axisPoint a) (reflectVertical p) =
        reflectVertical (endpointFlip (axisPoint (-a)) p) := by
    have h := (endpointFlip_isometry_equivariance
      verticalReflection.toLinearIsometry (axisPoint (-a)) p).2
    change endpointFlip (verticalReflection (axisPoint (-a))) (reflectVertical p) =
      reflectVertical (endpointFlip (axisPoint (-a)) p) at h
    simpa only [haxis, neg_neg] using h
  have hdomain (a : ℝ) (p : Plane) :
      reflectVertical p ∈ flipDomain (axisPoint a) ↔
        p ∈ flipDomain (axisPoint (-a)) := by
    have h := (endpointFlip_isometry_equivariance
      verticalReflection.toLinearIsometry (axisPoint (-a)) p).1
    change reflectVertical p ∈ flipDomain (verticalReflection (axisPoint (-a))) ↔
      p ∈ flipDomain (axisPoint (-a)) at h
    simpa only [haxis, neg_neg] using h
  constructor
  · simp only [tdynFormula, hflip, neg_neg]
  · change (_ ∧ _) ↔ (_ ∧ _)
    rw [hdomain, hflip, hdomain]

