import Submission.P2M.Context_b8f81f80eaaa4a73b78aded29b7129f0
import Submission.Theorems.Thm_Geometry_Equichordal_analytic_image_germ_lift_of_locally_injective
                                                                                      

open Geometry.Equichordal Filter Set
open scoped Topology

set_option autoImplicit false

theorem _root_.P2M_Sol_09e5ffc7ebca49f9a64dd05d5dcf3d0c.solution (e : OpenPartialHomeomorph ℂ ℂ) (x : ℂ)
    (hx : x ∈ e.source) (he : AnalyticAt ℂ e x) :
    AnalyticAt ℂ e.symm (e x) ∧ deriv e x ≠ 0 := by
  have hinv : AnalyticAt ℂ e.symm (e x) := by
    obtain ⟨k, hk0, hka, hkcomp, huniq⟩ :=
      analytic_image_germ_lift_of_locally_injective id e (e x) x analyticAt_id he
        e.source (e.open_source.mem_nhds hx) e.injOn rfl
        (by rw [Filter.map_id, e.map_nhds_eq hx])
    have heq : e.symm =ᶠ[𝓝 (e x)] k := huniq e.symm (e.left_inv hx)
      (e.symm.continuousAt (e.map_source hx)) (by
      filter_upwards [e.open_target.mem_nhds (e.map_source hx)] with z hz
      exact e.right_inv hz)
    exact hka.congr heq.symm
  refine ⟨hinv, ?_⟩
  have hcomp := hinv.differentiableAt.hasDerivAt.comp x
    he.differentiableAt.hasDerivAt
  have hleft : (e.symm ∘ e) =ᶠ[𝓝 x] id := by
    filter_upwards [e.open_source.mem_nhds hx] with z hz
    exact e.left_inv hz
  have hid : HasDerivAt (id : ℂ → ℂ) (deriv e.symm (e x) * deriv e x) x :=
    hcomp.congr_of_eventuallyEq hleft.symm
  have hone := hid.unique (hasDerivAt_id x)
  intro hzero
  rw [hzero, mul_zero] at hone
  exact zero_ne_one hone

