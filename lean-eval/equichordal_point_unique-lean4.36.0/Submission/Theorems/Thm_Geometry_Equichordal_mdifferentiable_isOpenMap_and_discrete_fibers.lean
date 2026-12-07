import Submission.P2M.Sol_081a275dd9784c1a84cab3e57d61b90e
import Mathlib.Geometry.Manifold.Complex
import Mathlib.Topology.DiscreteSubset

open Filter Set
open scoped Topology Manifold
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.mdifferentiable_isOpenMap_and_discrete_fibers {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace ℂ M] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ, ℂ) 1 M] [IsManifold 𝓘(ℂ, ℂ) 1 N]
    (f : M → N) (hf : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f)
    (hnonconst : ∀ x, ¬ ∀ᶠ y in 𝓝 x, f y = f x) :
    IsOpenMap f ∧ ∀ y : N, IsDiscrete (f ⁻¹' {y}) := by
  first
    | (revert M N f hf hnonconst; exact @_root_.P2M_Sol_081a275dd9784c1a84cab3e57d61b90e.solution)
    | (revert M N f hf hnonconst; exact no_implicit_lambda% _root_.P2M_Sol_081a275dd9784c1a84cab3e57d61b90e.solution)
    | (revert M N f hf hnonconst; exact _root_.P2M_Sol_081a275dd9784c1a84cab3e57d61b90e.solution)
    | (apply _root_.P2M_Sol_081a275dd9784c1a84cab3e57d61b90e.solution <;> assumption)
    | exact _root_.P2M_Sol_081a275dd9784c1a84cab3e57d61b90e.solution
    | (intros; apply _root_.P2M_Sol_081a275dd9784c1a84cab3e57d61b90e.solution <;> assumption)
