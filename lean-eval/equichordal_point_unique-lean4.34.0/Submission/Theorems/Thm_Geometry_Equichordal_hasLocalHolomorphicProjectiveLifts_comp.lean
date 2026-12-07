import Submission.P2M.Sol_d51ebc01bfb548f8b85dc6e1d061cb7d
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveCoordinateRatios
import Mathlib.Geometry.Manifold.Complex

open Geometry.Equichordal Set Filter Topology Function
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.hasLocalHolomorphicProjectiveLifts_comp {M N : Type*}
    [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) 1 M]
    [TopologicalSpace N] [ChartedSpace ℂ N] [IsManifold 𝓘(ℂ, ℂ) 1 N]
    (n : ℕ) (p : N → CP n) (hp : HasLocalHolomorphicProjectiveLifts n p)
    (f : M → N) (hf : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f) :
    HasLocalHolomorphicProjectiveLifts n (p ∘ f) := by
  first
    | (revert M N n p hp f hf; exact @_root_.P2M_Sol_d51ebc01bfb548f8b85dc6e1d061cb7d.solution)
    | (revert M N n p hp f hf; exact no_implicit_lambda% _root_.P2M_Sol_d51ebc01bfb548f8b85dc6e1d061cb7d.solution)
    | (revert M N n p hp f hf; exact _root_.P2M_Sol_d51ebc01bfb548f8b85dc6e1d061cb7d.solution)
    | (apply _root_.P2M_Sol_d51ebc01bfb548f8b85dc6e1d061cb7d.solution <;> assumption)
    | exact _root_.P2M_Sol_d51ebc01bfb548f8b85dc6e1d061cb7d.solution
    | (intros; apply _root_.P2M_Sol_d51ebc01bfb548f8b85dc6e1d061cb7d.solution <;> assumption)
