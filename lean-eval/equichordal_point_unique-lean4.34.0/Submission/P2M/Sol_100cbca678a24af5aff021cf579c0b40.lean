import Submission.P2M.Context_8b758eb60a6c4c2b8326131e6ebf3f69
import Submission.Theorems.Thm_Geometry_Equichordal_analyticAt_exists_primitive_image_chart
import Submission.Theorems.Thm_Geometry_Equichordal_analytic_image_germ_lift_of_locally_injective
                                                                                
                                                                                      

open Geometry.Equichordal Set Filter Topology Metric

theorem _root_.P2M_Sol_100cbca678a24af5aff021cf579c0b40.solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (f g : ℂ → E) (x y : ℂ) (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g y)
    (hfn : ¬ ∀ᶠ z in 𝓝 x, f z = f x) (hgn : ¬ ∀ᶠ z in 𝓝 y, g z = g y)
    (hxy : f x = g y) (himage : Filter.map f (𝓝 x) = Filter.map g (𝓝 y))
    (U₀ V₀ : Set ℂ) (hU₀ : U₀ ∈ 𝓝 x) (hV₀ : V₀ ∈ 𝓝 y) :
    ∃ (r : ℝ) (ψ : ℂ → E) (u v : ℂ → ℂ) (U V : Set ℂ),
      0 < r ∧ AnalyticOnNhd ℂ ψ (closedBall 0 r) ∧
      Topology.IsClosedEmbedding (fun z : closedBall (0 : ℂ) r => ψ z) ∧
      ψ 0 = f x ∧ Filter.map ψ (𝓝 0) = Filter.map f (𝓝 x) ∧
      IsOpen U ∧ x ∈ U ∧ U ⊆ U₀ ∧ IsOpen V ∧ y ∈ V ∧ V ⊆ V₀ ∧
      u x = 0 ∧ v y = 0 ∧ AnalyticOnNhd ℂ u U ∧ AnalyticOnNhd ℂ v V ∧
      MapsTo u U (ball 0 r) ∧ MapsTo v V (ball 0 r) ∧
      (∀ z ∈ U, ψ (u z) = f z) ∧ (∀ z ∈ V, ψ (v z) = g z) ∧
      (∀ z ∈ U, ∀ w ∈ V, f z = g w ↔ u z = v w) ∧
      (¬ ∀ᶠ z in 𝓝 x, u z = u x) ∧ (¬ ∀ᶠ z in 𝓝 y, v z = v y) ∧
      (∀ k : ℂ → ℂ, k x = 0 → ContinuousAt k x →
        (ψ ∘ k =ᶠ[𝓝 x] f) → k =ᶠ[𝓝 x] u) ∧
      (∀ k : ℂ → ℂ, k y = 0 → ContinuousAt k y →
        (ψ ∘ k =ᶠ[𝓝 y] g) → k =ᶠ[𝓝 y] v) := by
  obtain ⟨r, hr, ψ, hψa, hψemb, hψ0, hψimage, _⟩ :=
    analyticAt_exists_primitive_image_chart f x hf hfn
  have h0 : (0 : ℂ) ∈ closedBall 0 r := mem_closedBall_self hr.le
  have hψinj : InjOn ψ (closedBall 0 r) := by
    intro z hz w hw hzw
    have hh : (⟨z, hz⟩ : closedBall (0 : ℂ) r) = ⟨w, hw⟩ := hψemb.injective hzw
    exact congrArg Subtype.val hh
  obtain ⟨u, hu0, hua, hueq, huuniq⟩ :=
    analytic_image_germ_lift_of_locally_injective f ψ x 0 hf (hψa 0 h0)
      (closedBall 0 r) (closedBall_mem_nhds _ hr) hψinj hψ0.symm hψimage.symm.le
  obtain ⟨v, hv0, hva, hveq, hvuniq⟩ :=
    analytic_image_germ_lift_of_locally_injective g ψ y 0 hg (hψa 0 h0)
      (closedBall 0 r) (closedBall_mem_nhds _ hr) hψinj (hxy.symm.trans hψ0.symm)
      ((hψimage.trans himage).symm.le)
  have huT : Tendsto u (𝓝 x) (𝓝 0) := by simpa only [hu0] using hua.continuousAt.tendsto
  have hvT : Tendsto v (𝓝 y) (𝓝 0) := by simpa only [hv0] using hva.continuousAt.tendsto
  obtain ⟨U, hU, hUo, hxU⟩ := _root_.eventually_nhds_iff.mp
    (inter_mem hU₀ (hua.eventually_analyticAt.and (hueq.and (huT (ball_mem_nhds _ hr)))))
  obtain ⟨V, hV, hVo, hyV⟩ := _root_.eventually_nhds_iff.mp
    (inter_mem hV₀ (hva.eventually_analyticAt.and (hveq.and (hvT (ball_mem_nhds _ hr)))))
  have hun : ¬ ∀ᶠ z in 𝓝 x, u z = u x := by
    intro h
    apply hfn
    filter_upwards [h, hueq] with z hz he
    exact he.symm.trans (by rw [Function.comp_apply, hz, hu0, hψ0])
  have hvn : ¬ ∀ᶠ z in 𝓝 y, v z = v y := by
    intro h
    apply hgn
    filter_upwards [h, hveq] with z hz he
    exact he.symm.trans (by rw [Function.comp_apply, hz, hv0, hψ0, hxy])
  refine ⟨r, ψ, u, v, U, V, hr, hψa, hψemb, hψ0, hψimage,
    hUo, hxU, fun z hz => (hU z hz).1, hVo, hyV, fun z hz => (hV z hz).1,
    hu0, hv0, fun z hz => (hU z hz).2.1, fun z hz => (hV z hz).2.1,
    fun z hz => (hU z hz).2.2.2, fun z hz => (hV z hz).2.2.2,
    fun z hz => (hU z hz).2.2.1, fun z hz => (hV z hz).2.2.1,
    ?_, hun, hvn, huuniq, hvuniq⟩
  intro z hz w hw
  rw [← (hU z hz).2.2.1, ← (hV w hw).2.2.1]
  exact ⟨hψinj (ball_subset_closedBall (hU z hz).2.2.2)
    (ball_subset_closedBall (hV w hw).2.2.2), congrArg ψ⟩

