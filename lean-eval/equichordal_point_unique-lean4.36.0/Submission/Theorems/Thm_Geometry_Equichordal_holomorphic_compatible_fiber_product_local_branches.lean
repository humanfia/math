import Submission.P2M.Sol_5067516e1bc34336bf5ad5be8e5bd14e
import Submission.Definitions.Def_Geometry_Equichordal_ParametrizedImageGerms
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Set.Card

open Geometry.Equichordal Set Filter Topology
open scoped Manifold ContDiff

set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.holomorphic_compatible_fiber_product_local_branches {X Y E : Type*}
    [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ, ℂ) ω Y]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (f : X → E) (g : Y → E)
    (hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω f)
    (hg : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω g)
    (hfn : ∀ x, ¬ ∀ᶠ z in 𝓝 x, f z = f x)
    (hgn : ∀ y, ¬ ∀ᶠ z in 𝓝 y, g z = g y)
    (p : X × Y) (hp : f p.1 = g p.2 ∧ Filter.map f (𝓝 p.1) = Filter.map g (𝓝 p.2)) :
    let S : Set (X × Y) := {v | f v.1 = g v.2 ∧
      Filter.map f (𝓝 v.1) = Filter.map g (𝓝 v.2)}
    ∃ (R : Set ℂ) (W : Set (X × Y)) (O : R → Set ℂ) (ν : R → ℂ → X × Y),
      R.Finite ∧ IsOpen W ∧ p ∈ W ∧
      (∀ i, IsOpen (O i) ∧ (O i).Nonempty ∧
        ContMDiffOn 𝓘(ℂ, ℂ) (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) ω (ν i) (O i) ∧
        InjOn (ν i) (O i) ∧ MapsTo (ν i) (O i) S) ∧
      (∀ q ∈ S ∩ W, ∃ i z, z ∈ O i ∧ ν i z = q) ∧
      ∀ (q : ℂ → X × Y) (a : ℂ), ContMDiffAt 𝓘(ℂ, ℂ) (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) ω q a →
        q a ∈ S ∩ W → (¬ ∀ᶠ z in 𝓝 a, q z = q a) →
        (∀ᶠ z in 𝓝 a, f (q z).1 = g (q z).2) →
        ∃ i z, z ∈ O i ∧ pointedImageGerm q a = pointedImageGerm (ν i) z := by
  first
    | (revert X Y E f g hf hg hfn hgn p hp; exact @_root_.P2M_Sol_5067516e1bc34336bf5ad5be8e5bd14e.solution)
    | (revert X Y E f g hf hg hfn hgn p hp; exact no_implicit_lambda% _root_.P2M_Sol_5067516e1bc34336bf5ad5be8e5bd14e.solution)
    | (revert X Y E f g hf hg hfn hgn p hp; exact _root_.P2M_Sol_5067516e1bc34336bf5ad5be8e5bd14e.solution)
    | (apply _root_.P2M_Sol_5067516e1bc34336bf5ad5be8e5bd14e.solution <;> assumption)
    | exact _root_.P2M_Sol_5067516e1bc34336bf5ad5be8e5bd14e.solution
    | (intros; apply _root_.P2M_Sol_5067516e1bc34336bf5ad5be8e5bd14e.solution <;> assumption)
