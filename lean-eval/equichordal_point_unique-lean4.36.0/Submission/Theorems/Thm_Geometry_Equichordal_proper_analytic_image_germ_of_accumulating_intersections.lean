import Submission.P2M.Sol_222519efae674e9d88d3ec9cabaa8135
import Submission.Definitions.Def_Geometry_Equichordal_ParametrizedImageGerms
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Maps.Proper.Basic

open Geometry.Equichordal Topology Filter Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.proper_analytic_image_germ_of_accumulating_intersections {X Y E : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : X → Y) (hproper : IsProperMap f)
    (s : X → OpenPartialHomeomorph ℂ X) (hs : ∀ x, x ∈ (s x).target)
    (c : Y → OpenPartialHomeomorph Y E) (hc : ∀ y, y ∈ (c y).source)
    (han : ∀ x, AnalyticAt ℂ ((c (f x)) ∘ f ∘ s x) ((s x).symm x))
    (hnon : ∀ x, ¬ ∀ᶠ z in 𝓝 ((s x).symm x),
      c (f x) (f (s x z)) = c (f x) (f x))
    (g : ℂ → Y) (a : ℂ) (hg : ContinuousAt g a)
    (hga : AnalyticAt ℂ ((c (g a)) ∘ g) a)
    (hgn : ¬ ∀ᶠ z in 𝓝 a, c (g a) (g z) = c (g a) (g a))
    (hmeet : ∃ᶠ z in 𝓝[≠] a, g z ∈ range f) :
    ∃ x : X, pointedImageGerm g a = pointedImageGerm f x := by
  first
    | (revert X Y E f hproper s hs c hc han hnon g a hg hga hgn hmeet; exact @_root_.P2M_Sol_222519efae674e9d88d3ec9cabaa8135.solution)
    | (revert X Y E f hproper s hs c hc han hnon g a hg hga hgn hmeet; exact no_implicit_lambda% _root_.P2M_Sol_222519efae674e9d88d3ec9cabaa8135.solution)
    | (revert X Y E f hproper s hs c hc han hnon g a hg hga hgn hmeet; exact _root_.P2M_Sol_222519efae674e9d88d3ec9cabaa8135.solution)
    | (apply _root_.P2M_Sol_222519efae674e9d88d3ec9cabaa8135.solution <;> assumption)
    | exact _root_.P2M_Sol_222519efae674e9d88d3ec9cabaa8135.solution
    | (intros; apply _root_.P2M_Sol_222519efae674e9d88d3ec9cabaa8135.solution <;> assumption)
