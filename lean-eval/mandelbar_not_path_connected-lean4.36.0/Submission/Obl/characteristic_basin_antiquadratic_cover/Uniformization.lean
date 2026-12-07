import Submission.Port.RealIrreducible
import Mathlib
import Submission.LeanPool.RiemannMappingTheorem.Main
import Submission.LeanPool.RiemannMappingTheorem.Etape2
import Submission.LeanPool.RiemannMappingTheorem.DerivInj
import Submission.Obl.parabolic_characteristic_component_properties.ComponentCover

open Set Filter Topology Function Metric

namespace Submission.Obl.characteristic_basin_antiquadratic_cover

/-- The continuous square-root lift on a simply connected domain is holomorphic. -/
theorem holomorphic_square_root {U : Set ℂ} (hU : IsOpen U)
    (hsc : IsSimplyConnected U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    (hn : ∀ w ∈ U, f w ≠ 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g U ∧ ∀ w : ℂ, g w ^ 2 = f w := by
  obtain ⟨g, hgc, hg⟩ := Complex.exists_continuousOn_pow_eq hsc hU hf.continuousOn
    (by rintro ⟨w, hw, he⟩; exact hn w hw he) (by norm_num : 2 ≠ 0)
  refine ⟨g, ?_, hg⟩
  apply parabolic_characteristic_component_properties.differentiableOn_lift
    (F := fun w : ℂ => w ^ 2) hU hgc hf (differentiable_id.pow 2)
    (fun w _ => hg w)
  intro w hw
  have hgn : g w ≠ 0 := by
    intro he
    exact hn w hw (by rw [← hg, he]; simp)
  rw [(hasDerivAt_pow 2 (g w)).deriv]
  simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using
    mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hgn

/-- Package a univalent holomorphic function as an analytic open partial homeomorphism. -/
theorem analytic_chart_of_injOn {U : Set ℂ} {f : ℂ → ℂ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hi : InjOn f U) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, e.source = U ∧ e.target = f '' U ∧
      (∀ w : ℂ, e w = f w) ∧ AnalyticOnNhd ℂ (fun w => e w) e.source ∧
      AnalyticOnNhd ℂ (fun w => e.symm w) e.target := by
  classical
  have ha := hf.analyticOnNhd hU
  have hd : ∀ w ∈ U, deriv f w ≠ 0 := fun w hw => deriv_ne_zero_of_inj hU hf hi hw
  have hl : IsLocalHomeomorphOn f U := by
    intro w hw
    exact ⟨_, ((ha w hw).hasStrictDerivAt.hasStrictFDerivAt_equiv (hd w hw)).mem_toOpenPartialHomeomorph_source,
      by simp⟩
  have hs : IsLocalHomeomorph (Subtype.val : U → ℂ) :=
    hU.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  have ho : IsOpenMap (U.domRestrict f) := by
    apply IsLocalHomeomorph.isOpenMap
    apply isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr
    exact hl.comp hs.isLocalHomeomorphOn (fun w _ => w.property)
  let e := OpenPartialHomeomorph.ofContinuousOpenRestrict
    (hi.toPartialEquiv f U) hf.continuousOn ho hU
  refine ⟨e, rfl, rfl, fun _ => rfl, ha, ?_⟩
  intro y hy
  have hx : e.symm y ∈ U := e.map_target hy
  have hcomp : AnalyticAt ℂ ((fun w => e.symm w) ∘ f) (e.symm y) := by
    apply analyticAt_id.congr
    filter_upwards [hU.mem_nhds hx] with w hw
    exact (e.left_inv hw).symm
  have h := (analyticAt_comp_iff_of_deriv_ne_zero (ha _ hx) (hd _ hx)).mp hcomp
  simpa only [show f (e.symm y) = y from e.right_inv hy] using h

/-- A Riemann map normalized to send any marked point to zero, with an analytic inverse. -/
theorem normalized_analytic_disc_chart {U : Set ℂ} {v : ℂ}
    (hU : IsOpen U) (hsc : IsSimplyConnected U) (hne : U ≠ univ) (hv : v ∈ U) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, e.source = U ∧ e.target = ball (0 : ℂ) 1 ∧
      AnalyticOnNhd ℂ (fun w => e w) e.source ∧
      AnalyticOnNhd ℂ (fun w => e.symm w) e.target ∧ e v = 0 := by
  letI : good_domain U :=
    { is_open := hU
      is_nonempty := hsc.nonempty
      is_preconnected := hsc.isPathConnected.isConnected.isPreconnected
      ne_univ := hne
      hasSqrt := by
        intro f hn hf
        obtain ⟨g, hgd, hg⟩ := holomorphic_square_root hU hsc hf hn
        exact ⟨g, hgd, fun w _ => (hg w).symm⟩ }
  obtain ⟨f, hf, him⟩ := _root_.main (U := U)
  have hm : MapsTo f U 𝔻 := mapsTo_iff_image_subset.mpr him.subset
  have hfv : f v ∈ 𝔻 := hm hv
  let g : ℂ → ℂ := (φ hfv) ∘ f
  have hgd : DifferentiableOn ℂ g U := (φ hfv).is_diff.comp hf.1.1 hm
  have hgi : InjOn g U := (φ hfv).is_inj.comp hf.2 hm
  have hgm : MapsTo g U 𝔻 := (φ hfv).maps_to.comp hm
  have hgs : SurjOn g U 𝔻 := by
    intro y hy
    have hy' : φ (neg_in_𝔻 hfv) y ∈ f '' U := by
      rw [him]
      exact (φ (neg_in_𝔻 hfv)).maps_to hy
    obtain ⟨w, hw, he⟩ := hy'
    refine ⟨w, hw, ?_⟩
    change φ hfv (f w) = y
    rw [he]
    simpa only [neg_neg] using φ_inv (neg_in_𝔻 hfv) hy
  obtain ⟨e, hes, het, hef, hea, hei⟩ := analytic_chart_of_injOn hU hgd hgi
  refine ⟨e, hes, het.trans (hgs.image_eq_of_mapsTo hgm), hea, hei, ?_⟩
  rw [hef]
  change (f v - f v) / (1 - f v * starRingEnd ℂ (f v)) = 0
  rw [sub_self, zero_div]

end Submission.Obl.characteristic_basin_antiquadratic_cover
