import Mathlib

namespace Submission.Obl.iharm_fitted_envelope_covariance

lemma sSup_affine_image (S : Set ℝ) (R B : ℝ) (hR : 0 < R)
    (hne : S.Nonempty) (hbd : BddAbove S) :
    sSup ((fun s => R * s + B) '' S) = R * sSup S + B := by
  exact (((OrderIso.mulLeft₀ R hR).trans (OrderIso.addRight B)).map_csSup' hne hbd).symm

lemma sInf_affine_image (S : Set ℝ) (R B : ℝ) (hR : 0 < R)
    (hne : S.Nonempty) (hbd : BddBelow S) :
    sInf ((fun s => R * s + B) '' S) = R * sInf S + B := by
  exact (((OrderIso.mulLeft₀ R hR).trans (OrderIso.addRight B)).map_csInf' hne hbd).symm

lemma range_affine {ι κ : Type*} (f : κ → ℝ) (g : ι → ℝ)
    (T : ι → κ) (hT : Function.Surjective T) (R B : ℝ)
    (hf : ∀ y, f (T y) = R * g y + B) :
    Set.range f = (fun s => R * s + B) '' Set.range g := by
  ext s
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨z, rfl⟩ := hT y
    exact ⟨g z, ⟨z, rfl⟩, (hf z).symm⟩
  · rintro ⟨b, ⟨y, rfl⟩, rfl⟩
    exact ⟨T y, hf y⟩

lemma sSup_range_affine {ι κ : Type*} [Nonempty ι]
    (f : κ → ℝ) (g : ι → ℝ) (T : ι → κ) (hT : Function.Surjective T)
    (R B : ℝ) (hR : 0 < R) (hf : ∀ y, f (T y) = R * g y + B)
    (hbd : BddAbove (Set.range g)) :
    sSup (Set.range f) = R * sSup (Set.range g) + B := by
  rw [range_affine f g T hT R B hf]
  exact sSup_affine_image _ R B hR (Set.range_nonempty g) hbd

lemma sInf_range_affine {ι κ : Type*} [Nonempty ι]
    (f : κ → ℝ) (g : ι → ℝ) (T : ι → κ) (hT : Function.Surjective T)
    (R B : ℝ) (hR : 0 < R) (hf : ∀ y, f (T y) = R * g y + B)
    (hbd : BddBelow (Set.range g)) :
    sInf (Set.range f) = R * sInf (Set.range g) + B := by
  rw [range_affine f g T hT R B hf]
  exact sInf_affine_image _ R B hR (Set.range_nonempty g) hbd

end Submission.Obl.iharm_fitted_envelope_covariance
