import Submission.Obl.hs304_sheet_projector_conjugacy.AmbientConjugacy
import Submission.Obl.hs304_sheet_projector_conjugacy.PolarSpectral
import Mathlib.Algebra.Module.RingHom

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 1000000
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_sheet_projector_conjugacy

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Lib.HS304CategoricalForms

noncomputable section

local instance (Z : TopCat.{0}) : HasDerivedCategory (RealSheaf Z) := derivedChoice Z
local instance {X : TestSpace} (L : LocalCategoryData X) : L.objects.IsTriangulated :=
  L.triangulated

/-- Nilpotence of the literal native multiplier's metric defect suffices for
one actual native isometry satisfying every required subset conjugacy. -/
theorem sheetConjugacy_atTest_of_nilpotent_metric {j p : ℕ} [Fact p.Prime]
    (T : Geometry j) (C : Chart j p) (X : TestSpace) (t : C(C.Orbit, X.top))
    [IsIso (planeCoefficientMap T)] [IsIso C.orbitUnit] [IsIso (C.kappa T X t)]
    [Linear ℚ (LocalCategory (T.localData (puncture X (t C.infinity))))]
    (S : SpectralData T C X t) {k : ℕ} {V : Set C.Orbit}
    (ht : ∀ y : C.Orbit, y ∉ V → t y = t C.infinity)
    (hinfty : C.infinity ∉ V) (β : C.W → ZMod (p ^ k))
    (hβ : IsLocallyConstant
      ({w : C.W | C.orbitMap (OnePoint.some w) ∈ V}.domRestrict β))
    (heq : ∀ (b : PadicInt p) (w : C.W), C.orbitMap (OnePoint.some w) ∈ V →
      β (C.action.vadd b w) = β w + PadicInt.toZModPow k b)
    (χ : AddChar (ZMod (p ^ k)) (CommGroup.primaryComponent Circle p))
    (a : ZMod (p ^ k))
    (hn : let u := nativeSheetIso T C X t ht hinfty β hβ χ a
      let A := elementaryForm (T.localTheory.duality (puncture X (t C.infinity)))
        (spectralForm T C X t)
      IsNilpotent (R := End (spectralForm T C X t).obj)
        (u.hom ≫ A.adjoint u.hom - 𝟙 _)) :
    let A := elementaryForm (T.localTheory.duality (puncture X (t C.infinity)))
      (spectralForm T C X t)
    ∃ f : A.Isometry A, ∀ E : Set (CommGroup.primaryComponent Circle p),
      S.projectors.projector ((fun z => χ a * z) '' E) ≫ f.iso.hom =
        f.iso.hom ≫ S.projectors.projector E := by
  let D := T.localTheory.duality (puncture X (t C.infinity))
  let A := elementaryForm D (spectralForm T C X t)
  let u : A.obj ≅ A.obj := nativeSheetIso T C X t ht hinfty β hβ χ a
  letI : (elementaryDuality D).functor.Additive := D.additive
  have hn' : IsNilpotent (R := End A.obj) (u.hom ≫ A.adjoint u.hom - 𝟙 _) := hn
  apply spectral_isometry_of_nilpotent_metric
    (C := LocalCategory (T.localData (puncture X (t C.infinity))))
    (elementaryDuality D) A S.projectors (fun z => χ a * z) u hn'
  intro E
  have hD : S.projectors.projector ((fun z => χ a * z) '' E) =
      nativeProjector T C X t ((fun z => χ a * z) '' E) := S.projector_eq _
  have hE : S.projectors.projector E = nativeProjector T C X t E := S.projector_eq E
  exact (congrArg (fun v => v ≫ u.hom) hD).trans
    ((nativeSheetIso_projector T C X t ht hinfty β hβ heq χ a E).trans
      (congrArg (fun v => u.hom ≫ v) hE.symm))

end
end Submission.Obl.hs304_sheet_projector_conjugacy
