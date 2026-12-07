import Submission.P2M.Sol_c7b3cb3c54a14c1497354cf620de933f
import Submission.Definitions.Def_Geometry_Equichordal_BoundaryGerms

open LeanEval.Geometry.Equichordal Geometry.Equichordal Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.real_complex_coordinates_analytic :
    (∀ p : Plane, realifyPoint (complexifyPoint p) = p) ∧
    Function.Injective complexifyPoint ∧
    AnalyticOnNhd ℝ complexifyPoint Set.univ ∧
    AnalyticOnNhd ℝ realifyPoint Set.univ := by
  first
    | (exact @_root_.P2M_Sol_c7b3cb3c54a14c1497354cf620de933f.solution)
    | (exact no_implicit_lambda% _root_.P2M_Sol_c7b3cb3c54a14c1497354cf620de933f.solution)
    | (exact _root_.P2M_Sol_c7b3cb3c54a14c1497354cf620de933f.solution)
    | (apply _root_.P2M_Sol_c7b3cb3c54a14c1497354cf620de933f.solution <;> assumption)
    | exact _root_.P2M_Sol_c7b3cb3c54a14c1497354cf620de933f.solution
    | (intros; apply _root_.P2M_Sol_c7b3cb3c54a14c1497354cf620de933f.solution <;> assumption)
