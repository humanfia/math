import Submission.P2M.Context_5ed1e8a319d743468af101e1800020a1
import Submission.Theorems.Thm_Geometry_Equichordal_holomorphic_primitive_curve_universal_lift
                                                                                   

open Geometry.Equichordal Set Filter Topology TopologicalSpace
open scoped Manifold ContDiff

theorem _root_.P2M_Sol_620535935f2649469f73afa106da2590.solution {X E : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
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
  let F : O → E := fun z => ν z
  have hF : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω F := by
    intro z
    apply contMDiffAt_subtype_iff.mpr
    exact contMDiffAt_iff_contDiffAt.mpr ((hν z z.property).contDiffAt)
  have hgerm (z : O) : pointedImageGerm F z = pointedImageGerm ν z.val := by
    refine Prod.ext (by rfl) ?_
    change Filter.map (ν ∘ Subtype.val) (𝓝 z) = Filter.map ν (𝓝 z.val)
    rw [← Filter.map_map]
    exact congrArg (Filter.map ν) (O.isOpenEmbedding'.map_nhds_eq z)
  obtain ⟨r, hr, hopen, heq, hrgerm, huniq, _⟩ :=
    holomorphic_primitive_curve_universal_lift F π hF hπ hlocal hsep
      (fun z => by
        obtain ⟨x, hx⟩ := hrep z z.property
        exact ⟨x, (hgerm z).trans hx⟩)
  have hinjr : Function.Injective r := by
    intro z w hzw
    apply Subtype.ext
    apply hinj z.property w.property
    change F z = F w
    rw [← congrFun heq z, ← congrFun heq w]
    exact congrArg π hzw
  refine ⟨r, hr, .of_continuous_injective_isOpenMap hr.continuous hinjr hopen, ?_, ?_, ?_⟩
  · intro z
    exact congrFun heq z
  · intro z
    exact (hrgerm z).trans (hgerm z)
  · intro k hk
    exact huniq k (fun z => (hk z).trans (hgerm z).symm)

