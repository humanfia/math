import Submission.P2M.Context_7ced58d2b9424f8386a623cf77e134b5
import Submission.Theorems.Thm_Geometry_Equichordal_analytic_image_germ_lift_of_locally_injective
import Submission.Theorems.Thm_Geometry_Equichordal_exists_analytic_openPartialHomeomorph
                                                                                      
                                                                              

open Geometry.Equichordal Topology Filter Set

theorem _root_.P2M_Sol_8c1c9247c9c74be89ab8d81a5291c971.solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (f g : ℂ → E) (a b : ℂ)
    (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g b)
    (U V : Set ℂ) (hU : U ∈ 𝓝 a) (hV : V ∈ 𝓝 b)
    (hfinj : InjOn f U) (hginj : InjOn g V)
    (hcenter : f a = g b) (himage : Filter.map f (𝓝 a) = Filter.map g (𝓝 b)) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ,
      a ∈ e.source ∧ e.source ⊆ U ∧ e a = b ∧ e.target ⊆ V ∧
      AnalyticOnNhd ℂ e e.source ∧ AnalyticOnNhd ℂ e.symm e.target ∧
      (∀ z ∈ e.source, g (e z) = f z) ∧
      ∀ k : ℂ → ℂ, k a = b → ContinuousAt k a →
        (g ∘ k =ᶠ[𝓝 a] f) → k =ᶠ[𝓝 a] e := by
  obtain ⟨h, hh0, hha, hheq, huniq⟩ :=
    analytic_image_germ_lift_of_locally_injective f g a b hf hg V hV hginj
      hcenter himage.le
  obtain ⟨k, hk0, hka, hkeq, _⟩ :=
    analytic_image_germ_lift_of_locally_injective g f b a hg hf U hU hfinj
      hcenter.symm himage.ge
  have ht : Tendsto h (𝓝 a) (𝓝 b) := hh0 ▸ hha.continuousAt
  have hkha : AnalyticAt ℂ (k ∘ h) a := hka.comp_of_eq hha hh0
  have hkh0 : (k ∘ h) a = a := by simp only [Function.comp_apply, hh0, hk0]
  have hkht : Tendsto (k ∘ h) (𝓝 a) (𝓝 a) := by
    simpa only [hkh0] using hkha.continuousAt.tendsto
  have hstay : ∀ᶠ z in 𝓝 a, (k ∘ h) z ∈ U := hkht.eventually hU
  have hkh : k ∘ h =ᶠ[𝓝 a] id := by
    filter_upwards [hU, hstay, ht.eventually hkeq, hheq] with z hz hkz hkfz hgz
    exact hfinj hkz hz (hkfz.trans hgz)
  have hkha' : AnalyticAt ℂ k (h a) := by simpa only [hh0] using hka
  have hderiv : deriv k b * deriv h a = 1 := by
    have he := hkh.deriv_eq
    rw [deriv_comp a hkha'.differentiableAt hha.differentiableAt, hh0] at he
    simpa using he
  have hdne : deriv h a ≠ 0 := by
    intro hd
    rw [hd, mul_zero] at hderiv
    exact zero_ne_one hderiv
  have hall : ∀ᶠ z in 𝓝 a,
      AnalyticAt ℂ h z ∧ g (h z) = f z ∧ z ∈ U ∧ h z ∈ V := by
    filter_upwards [hha.eventually_analyticAt, hheq, hU, ht.eventually hV]
      with z hz he hzU hzV
    exact ⟨hz, he, hzU, hzV⟩
  obtain ⟨W, hWprop, hWopen, haW⟩ := eventually_nhds_iff.mp hall
  let L : ℂ ≃L[ℂ] ℂ := ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 (deriv h a) hdne)
  have hL : HasFDerivAt h (L : ℂ →L[ℂ] ℂ) a := by
    have hLeq : (L : ℂ →L[ℂ] ℂ) =
        (1 : ℂ →L[ℂ] ℂ).smulRight (deriv h a) := by
      ext
      simp [L, smul_eq_mul, mul_comm]
    rw [hLeq]
    exact hha.differentiableAt.hasDerivAt.hasFDerivAt
  obtain ⟨e, hae, heW, hef, hea, heia⟩ :=
    exists_analytic_openPartialHomeomorph h W hWopen (fun z hz => (hWprop z hz).1)
      a haW L hL
  have heU : e.source ⊆ U := fun z hz => (hWprop z (heW hz)).2.2.1
  have heV : e.target ⊆ V := by
    intro z hz
    have hx := (hWprop (e.symm z) (heW (e.map_target hz))).2.2.2
    rw [← hef, e.right_inv hz] at hx
    exact hx
  refine ⟨e, hae, heU, ?_, heV, hea, heia, ?_, ?_⟩
  · simpa only [hef] using hh0
  · intro z hz
    simpa only [hef] using (hWprop z (heW hz)).2.1
  · intro k hk0 hkc hkeq
    simpa only [hef] using huniq k hk0 hkc hkeq

