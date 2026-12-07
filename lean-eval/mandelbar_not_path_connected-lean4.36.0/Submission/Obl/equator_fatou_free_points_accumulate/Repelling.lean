import Submission.Port.RealIrreducible
import Mathlib

open Set Filter Topology Function

namespace Submission.Obl.equator_fatou_free_points_accumulate

/-- A univalent map on a half-plane cannot attain its limit along the negative
real ray. This uses only the open mapping theorem and injectivity. -/
lemma repelling_ne_limit {Ψ : ℂ → ℂ} {R : ℝ} {z : ℂ}
    (hΨ : DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R})
    (hi : InjOn Ψ {ξ : ℂ | ξ.re < -R})
    (ht : Tendsto (fun x : ℝ => Ψ (x : ℂ)) atBot (𝓝 z)) :
    ∀ ξ : ℂ, ξ.re < -R → Ψ ξ ≠ z := by
  intro ξ hξ heq
  let H : Set ℂ := {w | w.re < -R}
  have hHo : IsOpen H := isOpen_lt Complex.continuous_re continuous_const
  have hξH : ξ ∈ H := hξ
  have ha : AnalyticAt ℂ Ψ ξ := hΨ.analyticAt (hHo.mem_nhds hξH)
  have ho : 𝓝 (Ψ ξ) ≤ map Ψ (𝓝 ξ) := by
    rcases ha.eventually_constant_or_nhds_le_map_nhds with hc | ho
    · have h1 : ∀ᶠ w in 𝓝[≠] ξ, w ∈ H :=
        mem_nhdsWithin_of_mem_nhds (hHo.mem_nhds hξH)
      have h2 : ∀ᶠ w in 𝓝[≠] ξ, Ψ w = Ψ ξ := hc.filter_mono nhdsWithin_le_nhds
      have h3 : ∀ᶠ w in 𝓝[≠] ξ, w ≠ ξ := self_mem_nhdsWithin
      obtain ⟨w, ⟨hwH, hwc⟩, hwne⟩ := ((h1.and h2).and h3).exists
      exact (hwne (hi hwH hξH hwc)).elim
    · exact ho
  let V : Set ℂ := {w | ξ.re - 1 < w.re} ∩ H
  have hV : V ∈ 𝓝 ξ := inter_mem
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by
      change ξ.re - 1 < ξ.re
      linarith))
    (hHo.mem_nhds hξH)
  have hImage : Ψ '' V ∈ 𝓝 z := by
    rw [← heq]
    exact ho (image_mem_map hV)
  have hevent := ht.eventually hImage
  obtain ⟨x, ⟨hximage, hxH⟩, hxsmall⟩ :=
    ((hevent.and (eventually_lt_atBot (-R))).and (eventually_lt_atBot (ξ.re - 1))).exists
  obtain ⟨w, hw, hwΨ⟩ := hximage
  have hwx : w = (x : ℂ) := hi hw.2 (by simpa using hxH) hwΨ
  have hlarge : ξ.re - 1 < x := by simpa only [Set.mem_ofPred_eq, hwx, Complex.ofReal_re] using hw.1
  exact (not_lt_of_ge hlarge.le) hxsmall

end Submission.Obl.equator_fatou_free_points_accumulate
