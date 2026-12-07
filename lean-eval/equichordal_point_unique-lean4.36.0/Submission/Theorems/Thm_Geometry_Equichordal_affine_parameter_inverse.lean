import Submission.P2M.Sol_260dd94f7d7649cfbf741e31a710ef4e
import Submission.Definitions.Def_Geometry_Equichordal_AffineAnalyticCoordinates

open Geometry.Equichordal
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.affine_parameter_inverse (b : ℂ) :
    (∀ z ∈ affineParameterDomain,
      affineParameterMap b z ∈ affineCartesianSet b ∧
      affineParameterInverse b (affineParameterMap b z) = z) ∧
    (∀ w ∈ affineCartesianSet b,
      affineParameterInverse b w ∈ affineParameterDomain ∧
      affineParameterMap b (affineParameterInverse b w) = w) := by
  first
    | (revert b; exact @_root_.P2M_Sol_260dd94f7d7649cfbf741e31a710ef4e.solution)
    | (revert b; exact no_implicit_lambda% _root_.P2M_Sol_260dd94f7d7649cfbf741e31a710ef4e.solution)
    | (revert b; exact _root_.P2M_Sol_260dd94f7d7649cfbf741e31a710ef4e.solution)
    | (apply _root_.P2M_Sol_260dd94f7d7649cfbf741e31a710ef4e.solution <;> assumption)
    | exact _root_.P2M_Sol_260dd94f7d7649cfbf741e31a710ef4e.solution
    | (intros; apply _root_.P2M_Sol_260dd94f7d7649cfbf741e31a710ef4e.solution <;> assumption)
