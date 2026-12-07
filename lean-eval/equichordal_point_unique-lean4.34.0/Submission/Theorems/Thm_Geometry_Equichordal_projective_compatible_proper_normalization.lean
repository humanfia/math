import Submission.P2M.Sol_b479a8d666444184a965a7f623ececb4
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveCoordinateRatios
import Mathlib.Topology.DerivedSet
import Submission.Definitions.Def_Geometry_Equichordal_ParametrizedImageGerms
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Maps.Proper.Basic

open Geometry.Equichordal Set Filter Topology
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.projective_compatible_proper_normalization (n : ℕ) {M N : Type}
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]
    [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
    [ChartedSpace ℂ N] [IsManifold 𝓘(ℂ, ℂ) ω N]
    (f : M → CP n) (g : N → CP n)
    (hf : HasLocalHolomorphicProjectiveLifts n f)
    (hg : HasLocalHolomorphicProjectiveLifts n g)
    (hfn : ∀ x, ¬ ∀ᶠ z in 𝓝 x, f z = f x)
    (hgn : ∀ y, ¬ ∀ᶠ z in 𝓝 y, g z = g y) :
    let S : Set (M × N) := {p | f p.1 = g p.2 ∧
      Filter.map f (𝓝 p.1) = Filter.map g (𝓝 p.2)}
    ∃ (X : Type) (t : TopologicalSpace X), letI := t;
      T2Space X ∧ SecondCountableTopology X ∧
      ∃ c : ChartedSpace ℂ X, letI := c;
        IsManifold 𝓘(ℂ, ℂ) ω X ∧ ∃ π : X → M × N,
          ContMDiff 𝓘(ℂ, ℂ) (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) ω π ∧ range π = S ∧
          range π = derivedSet {p : M × N | f p.1 = g p.2} ∧
          HasLocalHolomorphicProjectiveLifts n (fun x => f (π x).1) ∧
          IsProperMap π ∧ (∀ p : M × N, (π ⁻¹' {p}).Finite) ∧
          (∀ x, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ InjOn π W) ∧
          Function.Injective (pointedImageGerm π) ∧
          (IsOpenMap (fun x => (π x).1) ∧
            ∀ a : M, IsDiscrete ((fun x => (π x).1) ⁻¹' {a})) ∧
          (IsOpenMap (fun x => (π x).2) ∧
            ∀ b : N, IsDiscrete ((fun x => (π x).2) ⁻¹' {b})) ∧
          ∀ x,
            (¬ ∀ᶠ z in 𝓝 x, (π z).1 = (π x).1) ∧
            (¬ ∀ᶠ z in 𝓝 x, (π z).2 = (π x).2) ∧
            (¬ ∀ᶠ z in 𝓝 x, f (π z).1 = f (π x).1) := by
  first
    | (revert n M N f g hf hg hfn hgn; exact @_root_.P2M_Sol_b479a8d666444184a965a7f623ececb4.solution)
    | (revert n M N f g hf hg hfn hgn; exact no_implicit_lambda% _root_.P2M_Sol_b479a8d666444184a965a7f623ececb4.solution)
    | (revert n M N f g hf hg hfn hgn; exact _root_.P2M_Sol_b479a8d666444184a965a7f623ececb4.solution)
    | (apply _root_.P2M_Sol_b479a8d666444184a965a7f623ececb4.solution <;> assumption)
    | exact _root_.P2M_Sol_b479a8d666444184a965a7f623ececb4.solution
    | (intros; apply _root_.P2M_Sol_b479a8d666444184a965a7f623ececb4.solution <;> assumption)
