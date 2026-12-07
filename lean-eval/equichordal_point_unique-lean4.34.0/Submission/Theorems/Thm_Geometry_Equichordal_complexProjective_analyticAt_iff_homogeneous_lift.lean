import Submission.P2M.Sol_2148864542614427925981177f0f18e4
import Submission.Definitions.Def_Geometry_Equichordal_ComplexProjective
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

open Geometry.Equichordal Filter Topology
open scoped Manifold ContDiff

set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.complexProjective_analyticAt_iff_homogeneous_lift (n : ℕ) :
    ∃ C : ChartedSpace (Fin n → ℂ) (CP n),
      letI := C
      IsManifold (modelWithCornersSelf ℂ (Fin n → ℂ)) ω (CP n) ∧
      ∀ (q : ℂ → CP n) (a : ℂ),
        ContMDiffAt 𝓘(ℂ, ℂ) (modelWithCornersSelf ℂ (Fin n → ℂ)) ω q a ↔
        ∃ V : ℂ → Fin (n + 1) → ℂ, AnalyticAt ℂ V a ∧ V a ≠ 0 ∧
          ∀ᶠ z in 𝓝 a, ∃ hz : V z ≠ 0, q z = projectivizeVector n (V z) hz := by
  first
    | (revert n; exact @_root_.P2M_Sol_2148864542614427925981177f0f18e4.solution)
    | (revert n; exact no_implicit_lambda% _root_.P2M_Sol_2148864542614427925981177f0f18e4.solution)
    | (revert n; exact _root_.P2M_Sol_2148864542614427925981177f0f18e4.solution)
    | (apply _root_.P2M_Sol_2148864542614427925981177f0f18e4.solution <;> assumption)
    | exact _root_.P2M_Sol_2148864542614427925981177f0f18e4.solution
    | (intros; apply _root_.P2M_Sol_2148864542614427925981177f0f18e4.solution <;> assumption)
