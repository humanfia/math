import Submission.P2M.Sol_534b9b4fd2b84f26b07788f019d0d3a8
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveCoordinateRatios
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

open Filter Topology Set Geometry.Equichordal
open scoped Manifold ContDiff

set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.complexProjective_holomorphic_iff_local_lifts (n : ℕ) :
    ∃ C : ChartedSpace (Fin n → ℂ) (CP n),
      letI := C
      IsManifold (modelWithCornersSelf ℂ (Fin n → ℂ)) ω (CP n) ∧
      ∀ {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
        (p : M → CP n),
        ContMDiff 𝓘(ℂ, ℂ) (modelWithCornersSelf ℂ (Fin n → ℂ)) ω p ↔
          HasLocalHolomorphicProjectiveLifts n p := by
  first
    | (revert n; exact @_root_.P2M_Sol_534b9b4fd2b84f26b07788f019d0d3a8.solution)
    | (revert n; exact no_implicit_lambda% _root_.P2M_Sol_534b9b4fd2b84f26b07788f019d0d3a8.solution)
    | (revert n; exact _root_.P2M_Sol_534b9b4fd2b84f26b07788f019d0d3a8.solution)
    | (apply _root_.P2M_Sol_534b9b4fd2b84f26b07788f019d0d3a8.solution <;> assumption)
    | exact _root_.P2M_Sol_534b9b4fd2b84f26b07788f019d0d3a8.solution
    | (intros; apply _root_.P2M_Sol_534b9b4fd2b84f26b07788f019d0d3a8.solution <;> assumption)
