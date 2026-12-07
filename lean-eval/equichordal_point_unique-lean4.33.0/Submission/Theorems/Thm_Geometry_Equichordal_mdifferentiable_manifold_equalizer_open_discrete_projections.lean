import Submission.P2M.Sol_6fa19efed292448bad27ed304dc73dcc
import Submission.Definitions.Def_Geometry_Equichordal_ParametrizedImageGerms
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Set.Card
import Mathlib.Geometry.Manifold.Complex
import Mathlib.Topology.DiscreteSubset

open Geometry.Equichordal Set Filter Topology
open scoped Manifold ContDiff

set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.mdifferentiable_manifold_equalizer_open_discrete_projections {E X Y Z : Type*}
    [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) 1 X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ, ℂ) 1 Y]
    [TopologicalSpace Z] [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ, ℂ) 1 Z]
    (f : X → E) (g : Y → E) (F : Z → X × Y)
    (hF : MDifferentiable 𝓘(ℂ, ℂ) (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) F)
    (hFn : ∀ z, ¬ ∀ᶠ w in 𝓝 z, F w = F z)
    (hfn : ∀ z, ¬ ∀ᶠ x in 𝓝 (F z).1, f x = f (F z).1)
    (hgn : ∀ z, ¬ ∀ᶠ y in 𝓝 (F z).2, g y = g (F z).2)
    (hrel : ∀ z, f (F z).1 = g (F z).2) :
    (IsOpenMap (fun z => (F z).1) ∧
      ∀ x : X, IsDiscrete ((fun z => (F z).1) ⁻¹' {x})) ∧
    (IsOpenMap (fun z => (F z).2) ∧
      ∀ y : Y, IsDiscrete ((fun z => (F z).2) ⁻¹' {y})) ∧
    ∀ z,
      (¬ ∀ᶠ w in 𝓝 z, (F w).1 = (F z).1) ∧
      (¬ ∀ᶠ w in 𝓝 z, (F w).2 = (F z).2) ∧
      (¬ ∀ᶠ w in 𝓝 z, f (F w).1 = f (F z).1) ∧
      Filter.map f (𝓝 (F z).1) = Filter.map g (𝓝 (F z).2) := by
  first
    | (revert E X Y Z f g F hF hFn hfn hgn hrel; exact @_root_.P2M_Sol_6fa19efed292448bad27ed304dc73dcc.solution)
    | (revert E X Y Z f g F hF hFn hfn hgn hrel; exact no_implicit_lambda% _root_.P2M_Sol_6fa19efed292448bad27ed304dc73dcc.solution)
    | (revert E X Y Z f g F hF hFn hfn hgn hrel; exact _root_.P2M_Sol_6fa19efed292448bad27ed304dc73dcc.solution)
    | (apply _root_.P2M_Sol_6fa19efed292448bad27ed304dc73dcc.solution <;> assumption)
    | exact _root_.P2M_Sol_6fa19efed292448bad27ed304dc73dcc.solution
    | (intros; apply _root_.P2M_Sol_6fa19efed292448bad27ed304dc73dcc.solution <;> assumption)
