import Submission.P2M.Context_7fa7e785824b456f95566e080e042f53
import Submission.Theorems.Thm_Geometry_Equichordal_mdifferentiable_local_power_chart
import Submission.Theorems.Thm_Geometry_Equichordal_local_power_chart_fiber_ncard
                                                                          
                                                                      

open Geometry.Equichordal Topology Filter Metric Set
open scoped Manifold

set_option autoImplicit false

theorem _root_.P2M_Sol_0f5a78abdb28400ea238cf98432ae580.solution {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace ℂ M] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ, ℂ) 1 M] [IsManifold 𝓘(ℂ, ℂ) 1 N]
    (f : M → N) (hf : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f)
    (a : M) (hnonconst : ¬ ∀ᶠ x in 𝓝 a, f x = f a)
    (V : Set M) (hV : V ∈ 𝓝 a) :
    ∃ U : Set M, IsOpen U ∧ a ∈ U ∧ U ⊆ V ∧
      ∀ᶠ y in 𝓝[≠] (f a), (U ∩ f ⁻¹' {y}).Finite ∧
        (U ∩ f ⁻¹' {y}).ncard = curveLocalDegree f a := by
  obtain ⟨hn, c, hac, hcV, hc0, _, _, hmap, hmodel⟩ :=
    mdifferentiable_local_power_chart f hf a hnonconst V hV
  have h0t : (0 : ℂ) ∈ c.target := hc0 ▸ c.map_source hac
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.mp (c.open_target.mem_nhds h0t)
  let U := c.symm '' ball (0 : ℂ) r
  refine ⟨U, c.isOpen_image_symm_of_subset_target isOpen_ball hrsub, ?_, ?_, ?_⟩
  · refine ⟨0, mem_ball_self hr, ?_⟩
    rw [← hc0, c.left_inv hac]
  · rintro x ⟨z, hz, rfl⟩
    exact hcV (c.map_target (hrsub hz))
  · let q := chartAt ℂ (f a)
    have hqa : f a ∈ q.source := mem_chart_source ℂ (f a)
    have hcont : ContinuousAt (fun y => ‖q y - q (f a)‖) (f a) :=
      ((q.continuousAt hqa).sub_const _).norm
    have hsmall : ∀ᶠ y in 𝓝 (f a), ‖q y - q (f a)‖ < r ^ curveLocalDegree f a :=
      hcont (Iio_mem_nhds (show ‖q (f a) - q (f a)‖ < r ^ curveLocalDegree f a by
        simpa using pow_pos hr (curveLocalDegree f a)))
    filter_upwards [nhdsWithin_le_nhds (q.open_source.mem_nhds hqa),
      nhdsWithin_le_nhds hsmall, self_mem_nhdsWithin] with y hy hys hyne
    have hne : q y - q (f a) ≠ 0 := by
      intro h
      exact hyne (q.injOn hy hqa (sub_eq_zero.mp h))
    exact local_power_chart_fiber_ncard f c q (q (f a)) (curveLocalDegree f a)
      hn r hr hrsub hmap hmodel y hy hne hys

