import Submission.P2M.Sol_42fcfc8edbde4d04b66e6c079508dcad
import Submission.Definitions.Def_Geometry_Equichordal_BoundaryGerms

open LeanEval.Geometry.Equichordal
open Geometry.Equichordal
open Topology Filter Metric Set

set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.exists_symmetric_fixed_line_fibre (D : FixedLineHornData) (R : HornRetraction D)
    (x : ℂ) (hxreal : x.im = 0) (hxinner : x.re ∈ D.inner) :
    ∃ A : FixedLineFibreData D R x,
      ∀ᶠ t : ℝ in 𝓝 0, A.Γ ((-t : ℝ) : ℂ) =
        affineReflectHorizontal (A.Γ (t : ℂ)) := by
  first
    | (revert D R x hxreal hxinner; exact @_root_.P2M_Sol_42fcfc8edbde4d04b66e6c079508dcad.solution)
    | (revert D R x hxreal hxinner; exact no_implicit_lambda% _root_.P2M_Sol_42fcfc8edbde4d04b66e6c079508dcad.solution)
    | (revert D R x hxreal hxinner; exact _root_.P2M_Sol_42fcfc8edbde4d04b66e6c079508dcad.solution)
    | (apply _root_.P2M_Sol_42fcfc8edbde4d04b66e6c079508dcad.solution <;> assumption)
    | exact _root_.P2M_Sol_42fcfc8edbde4d04b66e6c079508dcad.solution
    | (intros; apply _root_.P2M_Sol_42fcfc8edbde4d04b66e6c079508dcad.solution <;> assumption)
