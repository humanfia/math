import Submission.Lib.CliffordGaussianLower.Normalize

/-! # Integrating a pointwise differential inequality with equality information -/

open Submission.Lib.CliffordAngular.Angular
open Submission.Lib.CliffordEnergy
open MeasureTheory Set Filter
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordGaussianLower.Slice

variable {a b c d x : ℝ} {f g : ℝ → ℝ}

/-- A zero gap forces equality of the differential inequality throughout the interior. -/
theorem compare (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (h : ∀ t ∈ Ioo a b, ∃ s, HasDerivAt g s t ∧ s ≤ f t) :
    g b - g a ≤ (∫ t in a..b, f t) ∧
      ((∫ t in a..b, f t) ≤ g b - g a → ∀ t ∈ Ioo a b, HasDerivAt g (f t) t) := by
  let G (x : ℝ) := (∫ t in a..x, f t) - g x
  have hc : ContinuousOn G (Icc a b) := by
    have hu := intervalIntegral.continuousOn_primitive_interval
      (μ := volume) (a := a) (b := b) (f := f) (by rw [uIcc_of_le hab]; exact hf.integrableOn_Icc)
    rw [uIcc_of_le hab] at hu
    exact hu.sub hg
  have hder (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt (fun s => ∫ v in a..s, f v) (f t) t := by
    have hu := hf.mono Ioo_subset_Icc_self
    exact intervalIntegral.integral_hasDerivAt_right
      (ContinuousOn.intervalIntegrable_of_Icc ht.1.le (hf.mono (Icc_subset_Icc_right ht.2.le)))
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hu _ ht)
      (hu.continuousAt (isOpen_Ioo.mem_nhds ht))
  have hmono : MonotoneOn G (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc
    · rw [interior_Icc]
      intro t ht
      obtain ⟨s, hs, _⟩ := h t ht
      exact ((hder t ht).sub hs).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      obtain ⟨s, hs, hs'⟩ := h t ht
      exact ((hder t ht).sub hs).deriv.symm ▸ sub_nonneg.mpr hs'
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab
  have hb : b ∈ Icc a b := right_mem_Icc.mpr hab
  have he : G a = -g a := by simp [G]
  constructor
  · have hi := hmono ha hb hab
    rw [he] at hi
    dsimp [G] at hi
    linarith
  intro hi t ht
  have hh : G b ≤ G a := by rw [he]; dsimp [G]; linarith
  have heq : g =ᶠ[𝓝 t] (fun s => (∫ v in a..s, f v) - G a) := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    have hk := (hmono ha hs hs.1).antisymm ((hmono hs hb hs.2).trans hh)
    rw [hk]
    dsimp only [G]
    ring
  exact ((hder t ht).sub_const _).congr_of_eventuallyEq heq

end Submission.Lib.CliffordGaussianLower.Slice
