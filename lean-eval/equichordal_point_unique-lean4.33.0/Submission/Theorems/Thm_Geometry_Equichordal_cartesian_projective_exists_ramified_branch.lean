import Submission.P2M.Sol_4d4eb9da1a73415cafb983f33eb4c904
import Submission.Definitions.Def_Geometry_Equichordal_SignedCone
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Complex.Basic

open Geometry.Equichordal Filter Topology
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.cartesian_projective_exists_ramified_branch (b a : ℂ) (P : ℂ → Fin 3 → ℂ)
    (hP : AnalyticAt ℂ P a) (hP0 : P a ≠ 0) :
    ∃ Q : ℂ → Fin 3 → ℂ, AnalyticAt ℂ Q 0 ∧ Q 0 ≠ 0 ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), P (a + z ^ 2) ≠ 0 ∧ Q z ≠ 0 ∧
        CartesianHomogeneousEquationsOn b (P (a + z ^ 2)) (Q z) := by
  first
    | (revert b a P hP hP0; exact @_root_.P2M_Sol_4d4eb9da1a73415cafb983f33eb4c904.solution)
    | (revert b a P hP hP0; exact no_implicit_lambda% _root_.P2M_Sol_4d4eb9da1a73415cafb983f33eb4c904.solution)
    | (revert b a P hP hP0; exact _root_.P2M_Sol_4d4eb9da1a73415cafb983f33eb4c904.solution)
    | (apply _root_.P2M_Sol_4d4eb9da1a73415cafb983f33eb4c904.solution <;> assumption)
    | exact _root_.P2M_Sol_4d4eb9da1a73415cafb983f33eb4c904.solution
    | (intros; apply _root_.P2M_Sol_4d4eb9da1a73415cafb983f33eb4c904.solution <;> assumption)
