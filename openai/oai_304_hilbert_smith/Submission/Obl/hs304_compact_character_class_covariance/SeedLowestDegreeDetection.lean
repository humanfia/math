-- Adapted from o215/x1007, commit72a5091 (leaf commita98bab94), Submission/Obl/hs304_canonical_orbit_spectral_forms/LowestDegreeDetection.lean.
import Submission.Obl.hs304_regular_ball_middle_duality.Postnikov
import Mathlib.Algebra.Homology.DerivedCategory.Linear

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_compact_character_class_covariance

open CategoryTheory CategoryTheory.Limits

noncomputable section

section Adjunction

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D]

/-- The right adjoint of a functor preserving upper cohomological bounds
preserves lower cohomological bounds. -/
theorem derivedRightAdjoint_preserves_isGE
    (L : DerivedCategory.Plus C ⥤ DerivedCategory.Plus D)
    (R : DerivedCategory.Plus D ⥤ DerivedCategory.Plus C) [L.Additive]
    (adj : L ⊣ R)
    (hL : ∀ (B : DerivedCategory.Plus C) (r : ℤ), B.IsLE r → (L.obj B).IsLE r)
    (A : DerivedCategory.Plus D) (n : ℤ) (hA : A.IsGE n) :
    (R.obj A).IsGE n := by
  apply ((DerivedCategory.Plus.TStructure.t (C := C)).isGE_iff_orthogonal
    (n - 1) n (by omega) (R.obj A)).mpr
  intro B f hB
  haveI := hA
  haveI := hL B (n - 1) hB
  apply (adj.homEquiv B A).symm.injective
  simp only [Adjunction.homEquiv_symm_apply, L.map_zero, zero_comp]
  exact DerivedCategory.Plus.TStructure.t.zero _ (n - 1) n (by omega)

end Adjunction

variable {k : Type*} [Ring k] {C : Type*} [Category* C] [Abelian C]
  [Linear k C] [HasDerivedCategory C]

/-- Testing maps from all sheaves in the lowest degree detects a scalar on
the actual cohomology object in that degree. -/
theorem lowest_homology_scalar_of_single_maps
    (A : DerivedCategory.Plus C) (n : ℤ) [A.IsGE n]
    [(DerivedCategory.Plus.homologyFunctor C n).Linear k]
    (u : End A) (c : k)
    (h : ∀ (V : C)
      (g : (DerivedCategory.Plus.singleFunctor C n).obj V ⟶ A), g ≫ u = c • g) :
    (DerivedCategory.Plus.homologyFunctor C n).map u =
      c • 𝟙 ((DerivedCategory.Plus.homologyFunctor C n).obj A) := by
  let t := DerivedCategory.Plus.TStructure.t (C := C)
  let B := (t.truncLT (n + 1)).obj A
  obtain ⟨e⟩ := Submission.Obl.hs304_ball_dual_constant_envelope.plus_iso_single_of_homology
    B n (by
      intro r hr
      rcases lt_or_gt_of_ne hr with hr | hr
      · exact DerivedCategory.Plus.isZero_homology_of_isGE B n r hr
      · exact DerivedCategory.Plus.isZero_homology_of_isLE B n r hr)
  let g := e.inv ≫ (t.truncLTι (n + 1)).app A
  let H := DerivedCategory.Plus.homologyFunctor C n
  haveI : IsIso (H.map ((t.truncLTι (n + 1)).app A)) :=
    Submission.Obl.hs304_regular_ball_middle_duality.homology_truncLTι_isIso A
      (n + 1) n (by omega)
  haveI : IsIso (H.map g) := by
    dsimp only [g]
    rw [H.map_comp]
    infer_instance
  apply (cancel_epi (H.map g)).mp
  have hg := congrArg H.map (h _ g)
  simpa [H, Linear.comp_smul] using hg

end
end Submission.Obl.hs304_compact_character_class_covariance
