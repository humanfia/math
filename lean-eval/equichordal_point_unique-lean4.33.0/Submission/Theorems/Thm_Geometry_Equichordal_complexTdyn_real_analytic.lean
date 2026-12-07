import Submission.P2M.Sol_c16fa97b29d7482297d555042f2a707f
import Submission.Definitions.Def_Geometry_Equichordal_ComplexAxialDynamics

open LeanEval.Geometry.Equichordal Geometry.Equichordal
open Metric Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.complexTdyn_real_analytic (b : ℝ) (p : Plane) (hp : p ∈ dynDomain b) :
    complexTdyn b (complexifyPoint p) = complexifyPoint (tdynFormula b p) ∧
      AnalyticAt ℂ (complexTdyn b) (complexifyPoint p) := by
  first
    | (revert b p hp; exact @_root_.P2M_Sol_c16fa97b29d7482297d555042f2a707f.solution)
    | (revert b p hp; exact no_implicit_lambda% _root_.P2M_Sol_c16fa97b29d7482297d555042f2a707f.solution)
    | (revert b p hp; exact _root_.P2M_Sol_c16fa97b29d7482297d555042f2a707f.solution)
    | (apply _root_.P2M_Sol_c16fa97b29d7482297d555042f2a707f.solution <;> assumption)
    | exact _root_.P2M_Sol_c16fa97b29d7482297d555042f2a707f.solution
    | (intros; apply _root_.P2M_Sol_c16fa97b29d7482297d555042f2a707f.solution <;> assumption)
