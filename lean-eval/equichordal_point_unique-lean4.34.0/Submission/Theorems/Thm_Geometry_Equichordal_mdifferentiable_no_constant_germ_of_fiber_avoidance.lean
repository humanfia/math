import Submission.P2M.Sol_177a9ab443594383aa23bae923a500a6
import Mathlib.Geometry.Manifold.Complex

open Filter Set Topology
open scoped Manifold
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.mdifferentiable_no_constant_germ_of_fiber_avoidance {M N B : Type*}
    [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace B]
    [ChartedSpace ℂ M] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ, ℂ) 1 M] [IsManifold 𝓘(ℂ, ℂ) 1 N]
    [PreconnectedSpace B]
    (q : M → B) (hclosed : IsClosedMap q) (hopen : IsOpenMap q)
    (f : M → N) (hf : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f)
    (b : B) (c : N) (havoid : ∀ x, q x = b → f x ≠ c) :
    ∀ x : M, ¬ ∀ᶠ t in 𝓝 x, f t = c := by
  first
    | (revert M N B q hclosed hopen f hf b c havoid; exact @_root_.P2M_Sol_177a9ab443594383aa23bae923a500a6.solution)
    | (revert M N B q hclosed hopen f hf b c havoid; exact no_implicit_lambda% _root_.P2M_Sol_177a9ab443594383aa23bae923a500a6.solution)
    | (revert M N B q hclosed hopen f hf b c havoid; exact _root_.P2M_Sol_177a9ab443594383aa23bae923a500a6.solution)
    | (apply _root_.P2M_Sol_177a9ab443594383aa23bae923a500a6.solution <;> assumption)
    | exact _root_.P2M_Sol_177a9ab443594383aa23bae923a500a6.solution
    | (intros; apply _root_.P2M_Sol_177a9ab443594383aa23bae923a500a6.solution <;> assumption)
