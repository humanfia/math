import Submission.Obl.dsol_m_functorial_excisive_complex_model.Adapted

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

open CategoryTheory CategoryTheory.Limits Functor LightCondensed LightCondensed.Solid
open Submission.Obl.dsol_gen_free_resolution

namespace Submission.Obl.dsol_m_functorial_excisive_complex_model

open scoped Submission.Obl.dsol_m_functorial_excisive_complex_model

variable (D : DLightCondAb ⥤ DSolid) (adjD : D ⊣ derivedInclusion)

include D adjD

/-- The derived comparison pulled back to strict complexes. -/
def complexComparison : DerivedCategory.Q ⋙ D ⟶
    lcSolidification.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q :=
  (isoWhiskerRight (DerivedCategory.quotientCompQhIso LightCondAb).symm D).hom ≫
    (Functor.associator _ _ _).hom ≫
    whiskerLeft (HomotopyCategory.quotient LightCondAb (.up ℤ)) (homotopyComparison D adjD) ≫
    (Functor.associator _ _ _).inv ≫
    (isoWhiskerRight (lcSolidification.mapHomotopyCategoryFactors (.up ℤ))
      DerivedCategory.Qh).hom ≫
    (Functor.associator _ _ _).hom ≫
    (isoWhiskerLeft (lcSolidification.mapHomologicalComplex (.up ℤ))
      (DerivedCategory.quotientCompQhIso LightCondensed.Solid)).hom

lemma complexComparison_isIso (K : CochainComplex LightCondAb ℤ) (b : ℤ)
    [K.IsStrictlyLE b] (hK : ∀ n, FreeCoproduct (K.X n)) :
    IsIso ((complexComparison D adjD).app K) := by
  have := homotopyComparison_isIso D adjD K b hK
  dsimp [complexComparison]
  infer_instance

/-- Solidification preserves quasi-isomorphisms between the adapted bounded-above complexes. -/
lemma solidification_quasiIso {K L : CochainComplex LightCondAb ℤ} (f : K ⟶ L)
    (bK bL : ℤ) [K.IsStrictlyLE bK] [L.IsStrictlyLE bL]
    (hK : ∀ n, FreeCoproduct (K.X n)) (hL : ∀ n, FreeCoproduct (L.X n))
    [QuasiIso f] : QuasiIso ((lcSolidification.mapHomologicalComplex (.up ℤ)).map f) := by
  have := complexComparison_isIso D adjD K bK hK
  have := complexComparison_isIso D adjD L bL hL
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso]
  have h := (complexComparison D adjD).naturality f
  have : IsIso (((DerivedCategory.Q ⋙ D).map f) ≫ (complexComparison D adjD).app L) := by
    change IsIso (D.map (DerivedCategory.Q.map f) ≫ _)
    infer_instance
  rw [h] at this
  have : IsIso ((complexComparison D adjD).app K ≫
      DerivedCategory.Q.map ((lcSolidification.mapHomologicalComplex (.up ℤ)).map f)) := by
    simpa only [Functor.comp_map] using this
  exact IsIso.of_isIso_comp_left ((complexComparison D adjD).app K) _

end Submission.Obl.dsol_m_functorial_excisive_complex_model
