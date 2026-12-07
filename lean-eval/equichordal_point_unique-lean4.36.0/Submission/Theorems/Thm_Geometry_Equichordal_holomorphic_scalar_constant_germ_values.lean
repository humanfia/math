import Submission.P2M.Sol_b487d3d68b5c472ebd3add85c385dcc4
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Bases

open Set Filter Topology IsManifold
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.holomorphic_scalar_constant_germ_values {M : Type*}
    [TopologicalSpace M] [SecondCountableTopology M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]
    (f : M → ℂ) (hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f) :
    let C : Set M := {x | ∀ᶠ y in 𝓝 x, f y = f x}
    IsClopen C ∧ (f '' C).Countable ∧
      (∀ K : Set M, IsCompact K → (f '' (K ∩ C)).Finite) ∧
      range f \ interior (range f) ⊆ f '' C := by
  first
    | (revert M f hf; exact @_root_.P2M_Sol_b487d3d68b5c472ebd3add85c385dcc4.solution)
    | (revert M f hf; exact no_implicit_lambda% _root_.P2M_Sol_b487d3d68b5c472ebd3add85c385dcc4.solution)
    | (revert M f hf; exact _root_.P2M_Sol_b487d3d68b5c472ebd3add85c385dcc4.solution)
    | (apply _root_.P2M_Sol_b487d3d68b5c472ebd3add85c385dcc4.solution <;> assumption)
    | exact _root_.P2M_Sol_b487d3d68b5c472ebd3add85c385dcc4.solution
    | (intros; apply _root_.P2M_Sol_b487d3d68b5c472ebd3add85c385dcc4.solution <;> assumption)
