import Submission.P2M.Sol_620535935f2649469f73afa106da2590
import Submission.Definitions.Def_Geometry_Equichordal_ParametrizedImageGerms
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Complex.Basic

open Geometry.Equichordal Set Filter Topology TopologicalSpace
open scoped Manifold ContDiff

set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.holomorphic_primitive_curve_open_domain_lift {X E : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ, ℂ) ω X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (π : X → E) (hπ : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω π)
    (hlocal : ∀ x, ∃ V ∈ 𝓝 x, InjOn π V)
    (hsep : Function.Injective (pointedImageGerm π))
    (O : Opens ℂ) (ν : ℂ → E) (hν : AnalyticOnNhd ℂ ν O)
    (hinj : InjOn ν O)
    (hrep : ∀ z ∈ O, ∃ x, pointedImageGerm ν z = pointedImageGerm π x) :
    ∃ r : O → X,
      ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω r ∧ IsOpenEmbedding r ∧
      (∀ z, π (r z) = ν z) ∧
      (∀ z, pointedImageGerm π (r z) = pointedImageGerm ν z.val) ∧
      ∀ k : O → X,
        (∀ z, pointedImageGerm π (k z) = pointedImageGerm ν z.val) → k = r := by
  first
    | (revert X E π hπ hlocal hsep O ν hν hinj hrep; exact @_root_.P2M_Sol_620535935f2649469f73afa106da2590.solution)
    | (revert X E π hπ hlocal hsep O ν hν hinj hrep; exact no_implicit_lambda% _root_.P2M_Sol_620535935f2649469f73afa106da2590.solution)
    | (revert X E π hπ hlocal hsep O ν hν hinj hrep; exact _root_.P2M_Sol_620535935f2649469f73afa106da2590.solution)
    | (apply _root_.P2M_Sol_620535935f2649469f73afa106da2590.solution <;> assumption)
    | exact _root_.P2M_Sol_620535935f2649469f73afa106da2590.solution
    | (intros; apply _root_.P2M_Sol_620535935f2649469f73afa106da2590.solution <;> assumption)
