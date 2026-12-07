import Submission.P2M.Context_3d3700ddcadc44e7a94647f443fcd6ba
import Submission.Theorems.Thm_Geometry_Equichordal_holomorphic_proper_lift_curve_discrete_extension
import Submission.Theorems.Thm_Geometry_Equichordal_contMDiffOn_openPartialHomeomorph_symm
import Submission.Theorems.Thm_Geometry_Equichordal_complex_curve_punctured_neighborhoods
                                                                                         
                                                                               
                                                                              

open Geometry.Equichordal Filter Topology Set Function
open scoped Manifold ContDiff

theorem _root_.P2M_Sol_5d399fd7933a49fd862235ef7620e74f.solution {M N A B : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]
    [TopologicalSpace N] [T2Space N] [ChartedSpace ℂ N] [IsManifold 𝓘(ℂ, ℂ) ω N]
    [TopologicalSpace A] [TopologicalSpace B]
    (p : M → A) (q : N → B) (hp : IsProperMap p) (hq : IsProperMap q)
    (h : A ≃ₜ B) (e : OpenPartialHomeomorph M N)
    (hsource : IsDiscrete e.sourceᶜ) (htarget : IsDiscrete e.targetᶜ)
    (he : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e e.source)
    (hcomm : EqOn (q ∘ e) (h ∘ p) e.source)
    (hfinite_q : ∀ a ∈ e.sourceᶜ, (q ⁻¹' {h (p a)}).Finite)
    (hfinite_p : ∀ b ∈ e.targetᶜ, (p ⁻¹' {h.symm (q b)}).Finite) :
    ∃! E : M ≃ₜ N, EqOn E e e.source ∧ EqOn E.symm e.symm e.target ∧
      ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω E ∧
      ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω E.symm ∧
      q ∘ E = h ∘ p ∧ E '' e.sourceᶜ = e.targetᶜ := by
  classical
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace ℂ M
  let : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace ℂ N
  have hinv : EqOn (p ∘ e.symm) (h.symm ∘ q) e.target := by
    intro y hy
    have hc := hcomm (e.map_target hy)
    change q (e (e.symm y)) = h (p (e.symm y)) at hc
    rw [e.right_inv hy] at hc
    change p (e.symm y) = h.symm (q y)
    rw [hc, h.symm_apply_apply]
  obtain ⟨F, ⟨hFc, hFe, hFp⟩, -⟩ := holomorphic_proper_lift_curve_discrete_extension
    q hq e.sourceᶜ e.open_source.isClosed_compl hsource e (h ∘ p)
    (h.continuous.comp hp.continuous)
    (by simpa only [compl_compl] using he)
    (by simpa only [compl_compl] using hcomm) hfinite_q
  obtain ⟨G, ⟨hGc, hGe, hGp⟩, -⟩ := holomorphic_proper_lift_curve_discrete_extension
    p hp e.targetᶜ e.open_target.isClosed_compl htarget e.symm (h.symm ∘ q)
    (h.symm.continuous.comp hq.continuous)
    (by simpa only [compl_compl] using contMDiffOn_openPartialHomeomorph_symm e he)
    (by simpa only [compl_compl] using hinv) hfinite_p
  simp only [compl_compl] at hFe hGe
  have havoidM (a : M) : ∀ᶠ z in 𝓝[≠] a, z ∈ e.source := by
    have hh : e.source ∈ 𝓝[≠] a := by
      simpa only [compl_compl] using disjoint_principal_right.mp
        (isClosed_and_discrete_iff.mp ⟨e.open_source.isClosed_compl, hsource⟩ a)
    exact hh
  have havoidN (a : N) : ∀ᶠ z in 𝓝[≠] a, z ∈ e.target := by
    have hh : e.target ∈ 𝓝[≠] a := by
      simpa only [compl_compl] using disjoint_principal_right.mp
        (isClosed_and_discrete_iff.mp ⟨e.open_target.isClosed_compl, htarget⟩ a)
    exact hh
  have hGF : LeftInverse G F := by
    intro a
    let : (𝓝[≠] a).NeBot := (complex_curve_punctured_neighborhoods a).1
    have hh : (G ∘ F) =ᶠ[𝓝[≠] a] id := by
      filter_upwards [havoidM a] with z hz
      change G (F z) = z
      rw [hFe hz, hGe (e.map_source hz), e.left_inv hz]
    exact tendsto_nhds_unique
      (((hGc.continuous.comp hFc.continuous).tendsto a).mono_left
        nhdsWithin_le_nhds |>.congr' hh)
      (tendsto_id.mono_left nhdsWithin_le_nhds)
  have hFG : RightInverse G F := by
    intro a
    let : (𝓝[≠] a).NeBot := (complex_curve_punctured_neighborhoods a).1
    have hh : (F ∘ G) =ᶠ[𝓝[≠] a] id := by
      filter_upwards [havoidN a] with z hz
      change F (G z) = z
      rw [hGe hz, hFe (e.map_target hz), e.right_inv hz]
    exact tendsto_nhds_unique
      (((hFc.continuous.comp hGc.continuous).tendsto a).mono_left
        nhdsWithin_le_nhds |>.congr' hh)
      (tendsto_id.mono_left nhdsWithin_le_nhds)
  let E : M ≃ₜ N := {
    toFun := F, invFun := G, left_inv := hGF, right_inv := hFG,
    continuous_toFun := hFc.continuous, continuous_invFun := hGc.continuous }
  have hends : E '' e.sourceᶜ = e.targetᶜ := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩ hy
      have hh : G (E x) = e.symm (E x) := hGe hy
      change G (F x) = e.symm (E x) at hh
      rw [hGF x] at hh
      exact hx (hh ▸ e.map_target hy)
    · intro hy
      refine ⟨G y, ?_, hFG y⟩
      intro hx
      have hh : F (G y) = e (G y) := hFe hx
      rw [hFG y] at hh
      exact hy (hh.symm ▸ e.map_source hx)
  refine ⟨E, ⟨hFe, hGe, hFc, hGc, hFp, hends⟩, ?_⟩
  intro H hH
  apply Homeomorph.ext
  intro a
  let : (𝓝[≠] a).NeBot := (complex_curve_punctured_neighborhoods a).1
  have hh : (H : M → N) =ᶠ[𝓝[≠] a] F := by
    filter_upwards [havoidM a] with z hz
    exact (hH.1 hz).trans (hFe hz).symm
  exact tendsto_nhds_unique
    ((H.continuous.tendsto a).mono_left nhdsWithin_le_nhds |>.congr' hh)
    ((hFc.continuous.tendsto a).mono_left nhdsWithin_le_nhds)

