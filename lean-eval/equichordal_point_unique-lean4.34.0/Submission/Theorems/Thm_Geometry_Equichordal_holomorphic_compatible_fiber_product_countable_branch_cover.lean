import Submission.P2M.Sol_d645a2cbbc304c078ff50e54b79e9f4e
import Submission.Definitions.Def_Geometry_Equichordal_ParametrizedImageGerms
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Set.Card

open Geometry.Equichordal Set Filter Topology
open scoped Manifold ContDiff

set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.holomorphic_compatible_fiber_product_countable_branch_cover {X Y : Type} {E : Type*}
    [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X]
    [SecondCountableTopology X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ, ℂ) ω Y]
    [SecondCountableTopology Y]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (f : X → E) (g : Y → E)
    (hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω f)
    (hg : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω g)
    (hfn : ∀ x, ¬ ∀ᶠ z in 𝓝 x, f z = f x)
    (hgn : ∀ y, ¬ ∀ᶠ z in 𝓝 y, g z = g y) :
    let S : Set (X × Y) := {p | f p.1 = g p.2 ∧
      Filter.map f (𝓝 p.1) = Filter.map g (𝓝 p.2)}
    ∃ (I : Type) (_ : Countable I) (O : I → Set ℂ) (ν : I → ℂ → X × Y),
      (∀ i, IsOpen (O i) ∧ (O i).Nonempty ∧
        ContMDiffOn 𝓘(ℂ, ℂ) (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) ω (ν i) (O i) ∧
        InjOn (ν i) (O i)) ∧
      (⋃ i, ν i '' O i) = S ∧
      ∀ p ∈ S, ∃ W : Set (X × Y), IsOpen W ∧ p ∈ W ∧
        ∃ J : Set I, J.Finite ∧
          ∀ (q : ℂ → X × Y) (a : ℂ),
            ContMDiffAt 𝓘(ℂ, ℂ) (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) ω q a → q a ∈ S ∩ W →
            (¬ ∀ᶠ z in 𝓝 a, q z = q a) →
            (∀ᶠ z in 𝓝 a, f (q z).1 = g (q z).2) →
            ∃ i ∈ J, ∃ z ∈ O i, pointedImageGerm q a = pointedImageGerm (ν i) z := by
  first
    | (revert X Y E f g hf hg hfn hgn; exact @_root_.P2M_Sol_d645a2cbbc304c078ff50e54b79e9f4e.solution)
    | (revert X Y E f g hf hg hfn hgn; exact no_implicit_lambda% _root_.P2M_Sol_d645a2cbbc304c078ff50e54b79e9f4e.solution)
    | (revert X Y E f g hf hg hfn hgn; exact _root_.P2M_Sol_d645a2cbbc304c078ff50e54b79e9f4e.solution)
    | (apply _root_.P2M_Sol_d645a2cbbc304c078ff50e54b79e9f4e.solution <;> assumption)
    | exact _root_.P2M_Sol_d645a2cbbc304c078ff50e54b79e9f4e.solution
    | (intros; apply _root_.P2M_Sol_d645a2cbbc304c078ff50e54b79e9f4e.solution <;> assumption)
