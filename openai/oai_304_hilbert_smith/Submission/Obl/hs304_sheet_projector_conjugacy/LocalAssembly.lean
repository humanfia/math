import Submission.Obl.hs304_sheet_projector_conjugacy.NativeCorrection
import Submission.Obl.hs304_sheet_projector_conjugacy.LocalGhosts

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_sheet_projector_conjugacy

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry

noncomputable section

local instance localAssemblyDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance localAssemblyTriangulated {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated
local instance localAssemblyLinear (X : TopCat.{0}) : Linear ℝ (Ambient X) := ambientLinear X

/-- Pairing preservation of the specified morphism on neighborhoods of every point. -/
def NativeLocallyPreserves {j : ℕ} {L : ∀ X : TestSpace, LocalCategoryData X}
    (M : LocalTheory j L) {X : TestSpace} (A : (M.duality X).Form)
    (u : A.obj ⟶ A.obj) : Prop :=
  ∀ x : X.top, ∃ V : Opens X.top, x ∈ V ∧
    let Y := openSpace X V
    let R := M.restrict X Y (localOpenInclusion X V) (localOpenInclusion_open X V)
    let B := R.mapForm A
    R.functor.map u ≫ B.pairing.hom ≫ (M.duality Y).map (R.functor.map u) = B.pairing.hom

/-- Local preservation of the literal sheet multiplier suffices for the
full actual-isometry and simultaneous-projector conclusion at a test. -/
theorem sheetConjugacy_atTest_of_locally_preserves {j p : ℕ} [Fact p.Prime]
    (T : Geometry j) (C : Chart j p) (X : TestSpace) (t : C(C.Orbit, X.top))
    [IsIso (planeCoefficientMap T)] [IsIso C.orbitUnit] [IsIso (C.kappa T X t)]
    (S : SpectralData T C X t) {k : ℕ} {V : Set C.Orbit}
    (ht : ∀ y : C.Orbit, y ∉ V → t y = t C.infinity)
    (hinfty : C.infinity ∉ V) (β : C.W → ZMod (p ^ k))
    (hβ : IsLocallyConstant
      ({w : C.W | C.orbitMap (OnePoint.some w) ∈ V}.domRestrict β))
    (heq : ∀ (b : PadicInt p) (w : C.W), C.orbitMap (OnePoint.some w) ∈ V →
      β (C.action.vadd b w) = β w + PadicInt.toZModPow k b)
    (χ : AddChar (ZMod (p ^ k)) (CommGroup.primaryComponent Circle p))
    (a : ZMod (p ^ k))
    (hlocal : NativeLocallyPreserves T.localTheory (spectralForm T C X t)
      (nativeSheetIso T C X t ht hinfty β hβ χ a).hom) :
    let A := elementaryForm (T.localTheory.duality (puncture X (t C.infinity)))
      (spectralForm T C X t)
    ∃ f : A.Isometry A, ∀ E : Set (CommGroup.primaryComponent Circle p),
      S.projectors.projector ((fun z => χ a * z) '' E) ≫ f.iso.hom =
        f.iso.hom ≫ S.projectors.projector E := by
  letI : Linear ℚ (LocalCategory (T.localData (puncture X (t C.infinity)))) := {
    homModule A B := Module.compHom (A ⟶ B) (algebraMap ℚ ℝ)
    smul_comp A B C r f g := Linear.smul_comp A B C ((algebraMap ℚ ℝ) r) f g
    comp_smul A B C f r g := Linear.comp_smul A B C f ((algebraMap ℚ ℝ) r) g }
  apply sheetConjugacy_atTest_of_nilpotent_metric T C X t S ht hinfty β hβ heq χ a
  exact nativeMetricDefect_nilpotent_of_locally_preserves T.localTheory
    (spectralForm T C X t) (nativeSheetIso T C X t ht hinfty β hβ χ a).hom hlocal

end
end Submission.Obl.hs304_sheet_projector_conjugacy
