import Submission.Obl.hs304_sheet_projector_conjugacy.PolarCorrection
import Submission.Lib.HS304CategoricalForms.SpectralMeasure

set_option autoImplicit false

namespace Submission.Obl.hs304_sheet_projector_conjugacy

open CategoryTheory
open Submission.Lib.HS304CategoricalForms

noncomputable section

/-- One corrected isometry retains the simultaneous identities of an entire
self-adjoint spectral projector family. -/
theorem spectral_isometry_of_nilpotent_metric {C Γ : Type*}
    [Category* C] [Preadditive C] [Linear ℚ C]
    (D : Duality C) [D.functor.Additive] (A : D.Form)
    (P : SpectralProjectors A Γ) (σ : Γ → Γ) (u : A.obj ≅ A.obj)
    (hn : IsNilpotent (R := End A.obj) (u.hom ≫ A.adjoint u.hom - 𝟙 _))
    (hu : ∀ E : Set Γ, P.projector (σ '' E) ≫ u.hom = u.hom ≫ P.projector E) :
    ∃ w : A.Isometry A, ∀ E : Set Γ,
      P.projector (σ '' E) ≫ w.iso.hom = w.iso.hom ≫ P.projector E := by
  obtain ⟨w, hw⟩ := isometry_correction_of_nilpotent_metric_comp D A u hn
  exact ⟨w, fun E => hw _ _ (P.selfAdjoint _) (P.selfAdjoint _) (hu E)⟩

end
end Submission.Obl.hs304_sheet_projector_conjugacy
