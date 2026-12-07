-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/CornerCap/Auxiliary/SurfacePrimeOuterAction.lean.
import Mathlib

noncomputable section

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.SurfacePrimeOuterAction
section

open Set Topology
variable {X : Type*} [TopologicalSpace X]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_prime_outer_action.exists_log_of_simplyConnected, obligation o083, Submission/Obl/hs_surface_prime_outer_action/Patching.lean:18-26, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_surface_prime_outer_action | open Set Topology | variable {X : Type*} [TopologicalSpace X]
/-- On a simply connected, locally path-connected space every circle map has a continuous
logarithm. -/
theorem exists_log_of_simplyConnected [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (φ : C(X, Circle)) : ∃ g : C(X, ℝ), ∀ x, Circle.exp (g x) = φ x := by
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  obtain ⟨e, he⟩ := Circle.exp_surjective (φ x₀)
  obtain ⟨F, ⟨_, hF⟩, _⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts φ x₀ e he
  exact ⟨F, fun x => congr_fun hF x⟩

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.SurfacePrimeOuterAction
