import Submission.P2M.Sol_97e3b361c8a447e1a73f8b19f34bb259
import Submission.Definitions.Def_Geometry_Equichordal_ParametrizedImageGerms
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Analysis.Complex.Basic

open Geometry.Equichordal Set Filter Topology
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.holomorphic_scalar_fiber_product_proper_normalization {M N : Type}
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]
    [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
    [ChartedSpace ℂ N] [IsManifold 𝓘(ℂ, ℂ) ω N]
    (f : M → ℂ) (g : N → ℂ)
    (hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f)
    (hg : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω g)
    (hfn : ∀ x, ¬ ∀ᶠ z in 𝓝 x, f z = f x)
    (hgn : ∀ y, ¬ ∀ᶠ z in 𝓝 y, g z = g y) :
    let S : Set (M × N) := {p | f p.1 = g p.2}
    ∃ (X : Type) (t : TopologicalSpace X), letI := t;
      T2Space X ∧ SecondCountableTopology X ∧
      ∃ c : ChartedSpace ℂ X, letI := c;
        IsManifold 𝓘(ℂ, ℂ) ω X ∧ ∃ π : X → M × N,
          ContMDiff 𝓘(ℂ, ℂ) (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) ω π ∧ range π = S ∧
          (∀ x, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ InjOn π W) ∧
          Function.Injective (pointedImageGerm π) ∧
          (∀ p : M × N, (π ⁻¹' {p}).Finite) ∧ IsProperMap π ∧
          (∀ hmap : ∀ x, π x ∈ S,
            IsProperMap (fun x => (⟨π x, hmap x⟩ : S))) ∧
          ∀ (q : ℂ → M × N) (a : ℂ),
            ContMDiffAt 𝓘(ℂ, ℂ) (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) ω q a → q a ∈ S →
            (¬ ∀ᶠ z in 𝓝 a, q z = q a) →
            (∀ᶠ z in 𝓝 a, f (q z).1 = g (q z).2) →
            ∃! x : X, pointedImageGerm π x = pointedImageGerm q a := by
  first
    | (revert M N f g hf hg hfn hgn; exact @_root_.P2M_Sol_97e3b361c8a447e1a73f8b19f34bb259.solution)
    | (revert M N f g hf hg hfn hgn; exact no_implicit_lambda% _root_.P2M_Sol_97e3b361c8a447e1a73f8b19f34bb259.solution)
    | (revert M N f g hf hg hfn hgn; exact _root_.P2M_Sol_97e3b361c8a447e1a73f8b19f34bb259.solution)
    | (apply _root_.P2M_Sol_97e3b361c8a447e1a73f8b19f34bb259.solution <;> assumption)
    | exact _root_.P2M_Sol_97e3b361c8a447e1a73f8b19f34bb259.solution
    | (intros; apply _root_.P2M_Sol_97e3b361c8a447e1a73f8b19f34bb259.solution <;> assumption)
