import Submission.P2M.Sol_bf002720d3924c32831e6f186db127e1
import Submission.Definitions.Def_Geometry_Equichordal_ParametrizedImageGerms
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Data.Set.Card

open Geometry.Equichordal Set Filter Topology TopologicalSpace
open scoped Manifold ContDiff

set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.analytic_compatible_normalization_isProperMap {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ, ℂ) ω X]
    (f g : ℂ → E) (U V : Set ℂ) (hU : IsOpen U) (hV : IsOpen V)
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g V)
    (hfn : ∀ x ∈ U, ¬ ∀ᶠ z in 𝓝 x, f z = f x)
    (hgn : ∀ y ∈ V, ¬ ∀ᶠ z in 𝓝 y, g z = g y)
    (π : X → ℂ × ℂ) (hπ : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ × ℂ) ω π)
    (hlocal : ∀ x, ∃ O ∈ 𝓝 x, InjOn π O)
    (hsep : Function.Injective (pointedImageGerm π)) :
    let S : Set (ℂ × ℂ) := {p | p.1 ∈ U ∧ p.2 ∈ V ∧ f p.1 = g p.2 ∧
      Filter.map f (𝓝 p.1) = Filter.map g (𝓝 p.2)}
    ∀ hmap : ∀ x, π x ∈ S,
      (∀ (q : ℂ → ℂ × ℂ) (a : ℂ), AnalyticAt ℂ q a → q a ∈ S →
        (¬ ∀ᶠ z in 𝓝 a, q z = q a) →
        (∀ᶠ z in 𝓝 a, f (q z).1 = g (q z).2) →
        ∃ x, pointedImageGerm π x = pointedImageGerm q a) →
      IsProperMap (fun x : X => (⟨π x, hmap x⟩ : S)) := by
  first
    | (revert E X f g U V hU hV hf hg hfn hgn π hπ hlocal hsep; exact @_root_.P2M_Sol_bf002720d3924c32831e6f186db127e1.solution)
    | (revert E X f g U V hU hV hf hg hfn hgn π hπ hlocal hsep; exact no_implicit_lambda% _root_.P2M_Sol_bf002720d3924c32831e6f186db127e1.solution)
    | (revert E X f g U V hU hV hf hg hfn hgn π hπ hlocal hsep; exact _root_.P2M_Sol_bf002720d3924c32831e6f186db127e1.solution)
    | (apply _root_.P2M_Sol_bf002720d3924c32831e6f186db127e1.solution <;> assumption)
    | exact _root_.P2M_Sol_bf002720d3924c32831e6f186db127e1.solution
    | (intros; apply _root_.P2M_Sol_bf002720d3924c32831e6f186db127e1.solution <;> assumption)
