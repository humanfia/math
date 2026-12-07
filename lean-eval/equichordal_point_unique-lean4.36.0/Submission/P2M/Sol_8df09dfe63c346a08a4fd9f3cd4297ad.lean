import Submission.P2M.Context_e79df3bbfdc843c1ab0fd9a5885f4a24
import Submission.Theorems.Thm_Geometry_Equichordal_exists_analytic_openPartialHomeomorph
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.Basic
                                                                              
                                      
                                     

open Geometry.Equichordal Topology Filter Set

set_option autoImplicit false

theorem _root_.P2M_Sol_8df09dfe63c346a08a4fd9f3cd4297ad.solution (f : ℂ → ℂ) (a : ℂ) (hf : AnalyticAt ℂ f a)
    (hnonconst : ¬ ∀ᶠ z in 𝓝 a, f z = f a) (V : Set ℂ) (hV : V ∈ 𝓝 a) :
    ∃ U : Set ℂ, IsOpen U ∧ a ∈ U ∧ U ⊆ V ∧ AnalyticOnNhd ℂ f U ∧
      ∀ z ∈ U, z ≠ a → deriv f z ≠ 0 ∧
        ∃ e : OpenPartialHomeomorph ℂ ℂ,
          z ∈ e.source ∧ e.source ⊆ U ∧ (e : ℂ → ℂ) = f ∧
          AnalyticOnNhd ℂ e e.source ∧ AnalyticOnNhd ℂ e.symm e.target := by
  let g : ℂ → ℂ := fun z => f z - f a
  have hg : AnalyticAt ℂ g a := hf.sub analyticAt_const
  have hg0 : g a = 0 := sub_self _
  have hdg : deriv g = deriv f := by
    funext z
    exact deriv_sub_const (f a)
  have hdnonzero : ¬ ∀ᶠ z in 𝓝 a, deriv f z = 0 := by
    intro hd
    have htop : analyticOrderAt (deriv g) a = ⊤ := by
      apply analyticOrderAt_eq_top.mpr
      simpa only [hdg] using hd
    have hgtop := (analyticOrderAt_deriv_eq_top_iff_of_eq_zero hg hg0).mp htop
    apply hnonconst
    simpa only [g, sub_eq_zero] using analyticOrderAt_eq_top.mp hgtop
  have hpunct := hf.deriv.eventually_eq_zero_or_eventually_ne_zero.resolve_left hdnonzero
  have hall : ∀ᶠ z in 𝓝 a, AnalyticAt ℂ f z ∧ z ∈ V ∧ (z ≠ a → deriv f z ≠ 0) := by
    filter_upwards [hf.eventually_analyticAt, hV, eventually_nhdsWithin_iff.mp hpunct]
      with z hz hzV hzd
    exact ⟨hz, hzV, hzd⟩
  obtain ⟨U, hUprop, hUopen, haU⟩ := eventually_nhds_iff.mp hall
  have hUa : AnalyticOnNhd ℂ f U := fun z hz => (hUprop z hz).1
  refine ⟨U, hUopen, haU, fun z hz => (hUprop z hz).2.1, hUa, ?_⟩
  intro z hz hza
  have hd : deriv f z ≠ 0 := (hUprop z hz).2.2 hza
  refine ⟨hd, ?_⟩
  let L : ℂ ≃L[ℂ] ℂ := ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 (deriv f z) hd)
  have hL : HasFDerivAt f (L : ℂ →L[ℂ] ℂ) z := by
    have hLeq : (L : ℂ →L[ℂ] ℂ) =
        (1 : ℂ →L[ℂ] ℂ).smulRight (deriv f z) := by
      ext
      simp [L, smul_eq_mul, mul_comm]
    rw [hLeq]
    exact (hUa z hz).differentiableAt.hasDerivAt.hasFDerivAt
  exact exists_analytic_openPartialHomeomorph f U hUopen hUa z hz L hL

