import Submission.P2M.Sol_510879f71df34f60be28f05f4e834b8b
import Submission.Definitions.Def_Geometry_Equichordal_CurveRamification
import Mathlib.Geometry.Manifold.Complex
import Mathlib.Topology.DiscreteSubset

open Geometry.Equichordal Topology Filter Set
open scoped Manifold
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.mdifferentiable_ramificationLocus_closed_discrete {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace ℂ M] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ, ℂ) 1 M] [IsManifold 𝓘(ℂ, ℂ) 1 N]
    (f : M → N) (hf : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f)
    (hnonconst : ∀ x, ¬ ∀ᶠ y in 𝓝 x, f y = f x) :
    IsClosed (ramificationLocus f) ∧ IsDiscrete (ramificationLocus f) := by
  first
    | (revert M N f hf hnonconst; exact @_root_.P2M_Sol_510879f71df34f60be28f05f4e834b8b.solution)
    | (revert M N f hf hnonconst; exact no_implicit_lambda% _root_.P2M_Sol_510879f71df34f60be28f05f4e834b8b.solution)
    | (revert M N f hf hnonconst; exact _root_.P2M_Sol_510879f71df34f60be28f05f4e834b8b.solution)
    | (apply _root_.P2M_Sol_510879f71df34f60be28f05f4e834b8b.solution <;> assumption)
    | exact _root_.P2M_Sol_510879f71df34f60be28f05f4e834b8b.solution
    | (intros; apply _root_.P2M_Sol_510879f71df34f60be28f05f4e834b8b.solution <;> assumption)
