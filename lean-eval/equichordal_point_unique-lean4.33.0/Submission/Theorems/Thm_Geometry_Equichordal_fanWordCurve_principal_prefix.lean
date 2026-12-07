import Submission.P2M.Sol_7ad9ea06d3504150a860af952d3c03b4
import Submission.Definitions.Def_Geometry_Equichordal_FanWords
import Mathlib.Logic.Function.Iterate

open Geometry.Equichordal
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.fanWordCurve_principal_prefix (b : ℂ) (μ : ℝ) (φ : ℂ → ℂ × ℂ) (w : List Bool) (n : ℕ) :
    (∀ z : ℂ, fanWordCurve b μ φ (List.replicate n false ++ w) z =
      (fanPredecessor b false)^[n] (fanWordCurve b μ φ w ((μ : ℂ) ^ n * z))) ∧
    (fanWordIndex 0 w = 0 → fanWordIndex 0 (List.replicate n false ++ w) = 0) := by
  first
    | (revert b μ φ w n; exact @_root_.P2M_Sol_7ad9ea06d3504150a860af952d3c03b4.solution)
    | (revert b μ φ w n; exact no_implicit_lambda% _root_.P2M_Sol_7ad9ea06d3504150a860af952d3c03b4.solution)
    | (revert b μ φ w n; exact _root_.P2M_Sol_7ad9ea06d3504150a860af952d3c03b4.solution)
    | (apply _root_.P2M_Sol_7ad9ea06d3504150a860af952d3c03b4.solution <;> assumption)
    | exact _root_.P2M_Sol_7ad9ea06d3504150a860af952d3c03b4.solution
    | (intros; apply _root_.P2M_Sol_7ad9ea06d3504150a860af952d3c03b4.solution <;> assumption)
