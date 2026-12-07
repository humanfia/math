-- Adapted from o050, session x0264, Submission/Obl/Piccirillo__handleAtlasesOfPantsSlide/ChartIsotopy.lean (1c72bc7).
import ChallengeDeps
import Submission.Lib.ChartMotion.ChartSupport

namespace Submission.Obl.Piccirillo__smoothBlockOfEmbeddedPants.CuffMotion

open Set Function LeanEval.KnotTheory

/-- Transport a time-preserving deformation through an open chart. Compact support in
spacetime lets the chart extension be performed simultaneously for the map and its inverse. -/
theorem transport_chart_isotopy {X : Type*} [TopologicalSpace X]
    (e : OpenPartialHomeomorph X R3) (a : (ℝ × X) ≃ₜ (ℝ × X))
    (time : ∀ t x, (a (t,x)).1 = t) (start : ∀ x, (a (0,x)).2 = x)
    (K : Set X) (compact : IsCompact K) (sub : K ⊆ e.source)
    (fix : EqOn a id (Icc 0 2 ×ˢ K)ᶜ) :
    ∃ H : TopAmbientIsotopy,
      (∀ t x, x ∈ e.source → H.H t (e x) = e (a (t,x)).2) ∧
      ∀ t, EqOn (H.H t) id (e '' K)ᶜ := by
  let E := ((Homeomorph.refl ℝ).toOpenPartialHomeomorph).prod e
  have dom (t : ℝ) {x : X} (hx : x ∈ e.source) : (t,x) ∈ E.source :=
    ⟨mem_univ _,hx⟩
  obtain ⟨b,hb,bfix⟩ := Submission.Lib.ChartMotion.transport_compact_support E a
    (Icc 0 2 ×ˢ K) (isCompact_Icc.prod compact) (fun p hp => dom p.1 (sub hp.2)) fix
  have outside (t : ℝ) (y : R3) (hy : y ∉ e '' K) : b (t,y) = (t,y) := by
    apply bfix
    rintro ⟨⟨s,x⟩,⟨_,hx⟩,he⟩
    exact hy ⟨x,hx,congrArg Prod.snd he⟩
  have at_chart (t : ℝ) (x : X) (hx : x ∈ e.source) :
      b (t,e x) = (t,e (a (t,x)).2) := by
    have h := hb (t,x) (dom t hx)
    change b (t,e x) = ((a (t,x)).1, e (a (t,x)).2) at h
    rwa [time] at h
  have first (p : ℝ × R3) : (b p).1 = p.1 := by
    obtain ⟨t,y⟩ := p
    by_cases hy : y ∈ e '' K
    · obtain ⟨x,hx,rfl⟩ := hy
      rw [at_chart t x (sub hx)]
    · exact congrArg Prod.fst (outside t y hy)
  have back (p : ℝ × R3) : (b.symm p).1 = p.1 :=
    (first (b.symm p)).symm.trans (congrArg Prod.fst (b.apply_symm_apply p))
  let H : TopAmbientIsotopy := {
    H := fun t y => (b (t,y)).2
    Hinv := fun t y => (b.symm (t,y)).2
    continuous := continuous_snd.comp b.continuous
    continuous_inv := continuous_snd.comp b.symm.continuous
    inv_left := by
      intro t y
      have h : (t, (b (t,y)).2) = b (t,y) := Prod.ext (first (t,y)).symm rfl
      rw [h,b.symm_apply_apply]
    inv_right := by
      intro t y
      have h : (t, (b.symm (t,y)).2) = b.symm (t,y) := Prod.ext (back (t,y)).symm rfl
      rw [h,b.apply_symm_apply]
    start := by
      funext y
      by_cases hy : y ∈ e '' K
      · obtain ⟨x,hx,rfl⟩ := hy
        rw [at_chart 0 x (sub hx),start]
        rfl
      · exact congrArg Prod.snd (outside 0 y hy) }
  exact ⟨H,fun t x hx => congrArg Prod.snd (at_chart t x hx),
    fun t y hy => congrArg Prod.snd (outside t y hy)⟩

end Submission.Obl.Piccirillo__smoothBlockOfEmbeddedPants.CuffMotion
