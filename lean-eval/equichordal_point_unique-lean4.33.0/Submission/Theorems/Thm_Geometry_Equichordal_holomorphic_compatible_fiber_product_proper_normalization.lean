import Submission.P2M.Sol_f546c8b6a5094b17bd9d4d8311aca491
import Submission.Definitions.Def_Geometry_Equichordal_ParametrizedImageGerms
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Maps.Proper.Basic

open Geometry.Equichordal Set Filter Topology
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.holomorphic_compatible_fiber_product_proper_normalization {M N : Type} {E : Type*}
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]
    [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
    [ChartedSpace ℂ N] [IsManifold 𝓘(ℂ, ℂ) ω N]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (f : M → E) (g : N → E)
    (hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω f)
    (hg : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω g)
    (hfn : ∀ x, ¬ ∀ᶠ z in 𝓝 x, f z = f x)
    (hgn : ∀ y, ¬ ∀ᶠ z in 𝓝 y, g z = g y) :
    let S : Set (M × N) := {p | f p.1 = g p.2 ∧
      Filter.map f (𝓝 p.1) = Filter.map g (𝓝 p.2)}
    ∃ (X : Type) (t : TopologicalSpace X), letI := t;
      T2Space X ∧ SecondCountableTopology X ∧
      ∃ c : ChartedSpace ℂ X, letI := c;
        IsManifold 𝓘(ℂ, ℂ) ω X ∧ ∃ π : X → M × N,
          ContMDiff 𝓘(ℂ, ℂ) (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) ω π ∧ range π = S ∧
          (∀ x, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ InjOn π W) ∧
          Function.Injective (pointedImageGerm π) ∧
          (∀ p : M × N, (π ⁻¹' {p}).Finite) ∧ IsProperMap π ∧
          ∀ (q : ℂ → M × N) (a : ℂ), ContMDiffAt 𝓘(ℂ, ℂ) (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) ω q a → q a ∈ S →
            (¬ ∀ᶠ z in 𝓝 a, q z = q a) →
            (∀ᶠ z in 𝓝 a, f (q z).1 = g (q z).2) →
            ∃! x : X, pointedImageGerm π x = pointedImageGerm q a := by
  first
    | (revert M N E f g hf hg hfn hgn; exact @_root_.P2M_Sol_f546c8b6a5094b17bd9d4d8311aca491.solution)
    | (revert M N E f g hf hg hfn hgn; exact no_implicit_lambda% _root_.P2M_Sol_f546c8b6a5094b17bd9d4d8311aca491.solution)
    | (revert M N E f g hf hg hfn hgn; exact _root_.P2M_Sol_f546c8b6a5094b17bd9d4d8311aca491.solution)
    | (apply _root_.P2M_Sol_f546c8b6a5094b17bd9d4d8311aca491.solution <;> assumption)
    | exact _root_.P2M_Sol_f546c8b6a5094b17bd9d4d8311aca491.solution
    | (intros; apply _root_.P2M_Sol_f546c8b6a5094b17bd9d4d8311aca491.solution <;> assumption)
