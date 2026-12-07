import Submission.P2M.Sol_4305864f75c74c83a194c781485db430
import Mathlib.Geometry.Manifold.Complex
import Mathlib.Topology.DiscreteSubset

open Filter Set Topology
open scoped Manifold
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.mdifferentiable_fiber_closed_discrete_of_no_constant_germ {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [T1Space N] [ChartedSpace ℂ M] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ, ℂ) 1 M] [IsManifold 𝓘(ℂ, ℂ) 1 N]
    (f : M → N) (hf : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f)
    (c : N) (hlocal : ∀ x, ¬ ∀ᶠ t in 𝓝 x, f t = c) :
    IsClosed (f ⁻¹' {c}) ∧ IsDiscrete (f ⁻¹' {c}) := by
  first
    | (revert M N f hf c hlocal; exact @_root_.P2M_Sol_4305864f75c74c83a194c781485db430.solution)
    | (revert M N f hf c hlocal; exact no_implicit_lambda% _root_.P2M_Sol_4305864f75c74c83a194c781485db430.solution)
    | (revert M N f hf c hlocal; exact _root_.P2M_Sol_4305864f75c74c83a194c781485db430.solution)
    | (apply _root_.P2M_Sol_4305864f75c74c83a194c781485db430.solution <;> assumption)
    | exact _root_.P2M_Sol_4305864f75c74c83a194c781485db430.solution
    | (intros; apply _root_.P2M_Sol_4305864f75c74c83a194c781485db430.solution <;> assumption)
