import Submission.P2M.Sol_1531c1113d6d4024a0d42b6cab6eabb8
import Submission.Definitions.Def_Geometry_Equichordal_ParametrizedImageGerms
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Analysis.Complex.Basic

open Geometry.Equichordal Set Filter Topology
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.holomorphic_power_pullback_proper_normalization {M : Type}
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]
    (f : M → ℂ) (hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f)
    (hfn : ∀ x, ¬ ∀ᶠ z in 𝓝 x, f z = f x)
    (d : ℕ) (hd : 0 < d) :
    ∃ (X : Type) (t : TopologicalSpace X), letI := t;
      T2Space X ∧ SecondCountableTopology X ∧
      ∃ c : ChartedSpace ℂ X, letI := c;
        IsManifold 𝓘(ℂ, ℂ) ω X ∧ ∃ (q : X → M) (r : X → ℂ),
          ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω q ∧
          ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω r ∧
          IsProperMap q ∧ Function.Surjective q ∧ IsOpenMap q ∧
          (∀ a : M, (q ⁻¹' {a}).Finite) ∧
          (∀ x, r x ^ d = f (q x)) ∧
          (∀ a z, z ^ d = f a → ∃ x, q x = a ∧ r x = z) ∧
          IsProperMap (fun x => (q x, r x)) ∧
          (∀ x, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ InjOn (fun x => (q x, r x)) W) ∧
          Function.Injective (pointedImageGerm (fun x => (q x, r x))) ∧
          ∀ (F : ℂ → M × ℂ) (a : ℂ),
            ContMDiffAt 𝓘(ℂ, ℂ) (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) ω F a →
            (F a).2 ^ d = f (F a).1 →
            (¬ ∀ᶠ z in 𝓝 a, F z = F a) →
            (∀ᶠ z in 𝓝 a, (F z).2 ^ d = f (F z).1) →
            ∃! x, pointedImageGerm (fun x => (q x, r x)) x = pointedImageGerm F a := by
  first
    | (revert M f hf hfn d hd; exact @_root_.P2M_Sol_1531c1113d6d4024a0d42b6cab6eabb8.solution)
    | (revert M f hf hfn d hd; exact no_implicit_lambda% _root_.P2M_Sol_1531c1113d6d4024a0d42b6cab6eabb8.solution)
    | (revert M f hf hfn d hd; exact _root_.P2M_Sol_1531c1113d6d4024a0d42b6cab6eabb8.solution)
    | (apply _root_.P2M_Sol_1531c1113d6d4024a0d42b6cab6eabb8.solution <;> assumption)
    | exact _root_.P2M_Sol_1531c1113d6d4024a0d42b6cab6eabb8.solution
    | (intros; apply _root_.P2M_Sol_1531c1113d6d4024a0d42b6cab6eabb8.solution <;> assumption)
