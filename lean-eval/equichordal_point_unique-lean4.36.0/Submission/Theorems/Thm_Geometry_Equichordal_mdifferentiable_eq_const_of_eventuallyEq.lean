import Submission.P2M.Sol_e94c5e7cb56c4e5498eb5724a9dd19a8
import Mathlib.Geometry.Manifold.Complex

open Filter Set
open scoped Topology Manifold
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.mdifferentiable_eq_const_of_eventuallyEq {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace ℂ M] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ, ℂ) 1 M] [IsManifold 𝓘(ℂ, ℂ) 1 N]
    [PreconnectedSpace M] (f : M → N)
    (hf : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f)
    (a : M) (c : N) (hlocal : ∀ᶠ x in 𝓝 a, f x = c) :
    ∀ x, f x = c := by
  first
    | (revert M N f hf a c hlocal; exact @_root_.P2M_Sol_e94c5e7cb56c4e5498eb5724a9dd19a8.solution)
    | (revert M N f hf a c hlocal; exact no_implicit_lambda% _root_.P2M_Sol_e94c5e7cb56c4e5498eb5724a9dd19a8.solution)
    | (revert M N f hf a c hlocal; exact _root_.P2M_Sol_e94c5e7cb56c4e5498eb5724a9dd19a8.solution)
    | (apply _root_.P2M_Sol_e94c5e7cb56c4e5498eb5724a9dd19a8.solution <;> assumption)
    | exact _root_.P2M_Sol_e94c5e7cb56c4e5498eb5724a9dd19a8.solution
    | (intros; apply _root_.P2M_Sol_e94c5e7cb56c4e5498eb5724a9dd19a8.solution <;> assumption)
