-- Adapted from this LOT tree, o064/x0160 at 1fe4f52, MorseBall.lean.
-- Adapted from this LOT tree, o060/x0148 at 0be34a4, MorseBall.lean.
import Submission.Obl.Weinstein__stoppedBorelMorseFiltration.MorseCongruence

/-! Invariant open critical charts in the original action coordinates. -/

noncomputable section

namespace Submission.Obl.Weinstein__stoppedBorelMorseFiltration.MorseCongruence

open Filter Set Topology
open scoped ContDiff

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- The physical ball and its open image are invariant under every isometric symmetry fixing the critical point. -/
theorem morse_ball (f : V → ℝ) (hf : ContDiff ℝ ∞ f) (y : V)
    (critical : fderiv ℝ f y = 0) (regular : (fderiv ℝ (fderiv ℝ f) y).IsInvertible) :
    ∃ r > (0:ℝ), ∃ O : Set V, IsOpen O ∧ 0 ∈ O ∧ ∃ e : Metric.ball (0:V) r ≃ₜ O,
      (∀ x, f (y+x.val) = f y + (1/2:ℝ)*fderiv ℝ (fderiv ℝ f) y (e x).val (e x).val) ∧
      (∀ x, (e x).val = 0 ↔ x.val = 0) ∧ ∀ U : V ≃ₗᵢ[ℝ] V,
        U y = y → (∀ z, f (U z) = f z) → MapsTo U O O ∧
          ∀ x x', x'.val = U x.val → (e x').val = U (e x).val := by
  obtain ⟨h,hs,h0,_,_,hform,hnat⟩ := equivariant_morse_chart f hf y critical regular
  have hsrc : ∀ᶠ x in 𝓝 (0:V), x ∈ h.source := h.open_source.mem_nhds hs
  have hn := (hsrc.and hform).and hnat
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff.mp hn
  let D := Metric.ball (0:V) r
  have hD : D ⊆ h.source := fun _ hx => (hball hx).1.1
  let O := h '' D
  let e : D ≃ₜ O := h.homeomorphOfImageSubsetSource hD rfl
  refine ⟨r,hr,O,h.isOpen_image_of_subset_source Metric.isOpen_ball hD,
    ⟨0,Metric.mem_ball_self hr,h0⟩,e,fun x => (hball x.property).1.2,?_,?_⟩
  · intro x
    change h x.val = 0 ↔ x.val = 0
    exact ⟨fun hx => h.injOn (hD x.property) hs (hx.trans h0.symm),fun hx => (congrArg h hx).trans h0⟩
  · intro U hy hinv
    have stable (x : D) : U x.val ∈ D := by
      change dist (U x.val) 0 < r
      simpa only [dist_zero_right,U.norm_map] using (show dist x.val 0 < r from x.property)
    refine ⟨?_,?_⟩
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨U x,stable ⟨x,hx⟩,(hball hx).2 U hy hinv⟩
    · intro x x' he
      change h x'.val = U (h x.val)
      rw [he]
      exact (hball x.property).2 U hy hinv

end Submission.Obl.Weinstein__stoppedBorelMorseFiltration.MorseCongruence
