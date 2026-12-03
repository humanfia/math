import Submission.Obl.hs304_compact_cylinder_neutral.DerivedFiberStalk
import Submission.Obl.hs304_compact_source_germ_calculus.Extension
import Submission.Obl.hs304_open_core_image_duality.AmbientSupport.DerivedClosedSupport
import Submission.Lib.HS304TestTopology.OpenSquareBaseChange

namespace Submission.Obl.hs304_compact_cylinder_neutral

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304DerivedSheaves
open Submission.Obl.hs304_compact_source_germ_calculus
open Submission.Obl.hs304_open_core_image_duality.AmbientSupport
open scoped Submission.Lib.HS304DerivedSheaves Submission.Lib.HS304SheafCharacters
open scoped Submission.Obl.hs304_compact_source_germ_calculus

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

local instance properOpenSupportDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance properOpenSupportModuleDerived : HasDerivedCategory (ModuleCat.{0} ℝ) :=
  HasDerivedCategory.standard _

/-- Proper derived direct image carries support in the preimage of a set
to support in that set, using the actual compact-fibre stalk comparison. -/
theorem properDerivedPushforward_supportedIn {W Y : TopCat.{0}} [T2Space W]
    (f : W ⟶ Y) (hf : IsClosedMap f) (hK : ∀ y : Y, IsCompact (f ⁻¹' {y}))
    (A : Ambient W) (S : Set Y) (hA : SupportedIn W A (f ⁻¹' S)) :
    SupportedIn Y ((derivedPush f).obj A) S := by
  intro y hy r
  let I := fiberInclusion f y
  have hI : IsZero ((derivedPullback (R := ℝ) I).obj A) := by
    apply (ClosedSupport.derivedPullback_isZero_iff_stalks I A).mpr
    intro x
    apply (exactDerived_isZero_iff_image_homology
      (Submission.Lib.HS304SheafCharacters.sheafStalk (K := ℝ) x.1) A).mpr
    intro n
    apply hA x.1 _ n
    intro hx
    change f x.1 ∈ S at hx
    exact hy (x.2 ▸ hx)
  have hΓ := (Submission.Lib.HS304SheafCharacters.moduleSheafGlobalSections
    (K := ℝ) (fiberSpace f y)).rightDerivedFunctorPlus.map_isZero hI
  have hs : IsZero ((Submission.Lib.HS304SheafCharacters.sheafStalk (K := ℝ) y).rightDerivedFunctorPlus.obj
      ((derivedPush f).obj A)) :=
    hΓ.of_iso ((derivedProperStalkIso f hf hK y).app A)
  exact (exactDerived_isZero_iff_image_homology
    (Submission.Lib.HS304SheafCharacters.sheafStalk (K := ℝ) y) ((derivedPush f).obj A)).mp hs r

/-- Proper direct image commutes with restricting to an open and extending
by zero, in any actual cartesian square of open embeddings. This is a
natural isomorphism on the actual bounded-below derived categories. -/
def properOpenSupportIso {W Y U V : TopCat.{0}} [T2Space W]
    (f : W ⟶ Y) (g : U ⟶ V) (i : U ⟶ W) (k : V ⟶ Y)
    (hi : Topology.IsOpenEmbedding i) (hk : Topology.IsOpenEmbedding k)
    (sq : IsPullback i g f k)
    (hf : IsClosedMap f) (hK : ∀ y : Y, IsCompact (f ⁻¹' {y})) :
    (derivedRestriction i hi ⋙ derivedExtension i hi) ⋙ derivedPush f ≅
      derivedPush f ⋙ (derivedRestriction k hk ⋙ derivedExtension k hk) := by
  let Ri := derivedRestriction i hi
  let Ei := derivedExtension i hi
  let Rk := derivedRestriction k hk
  let Ek := derivedExtension k hk
  let P := derivedPush f
  let Q := derivedPush g
  let L := Ri ⋙ Ei
  let a := L ⋙ P
  let bc : P ⋙ Rk ≅ Ri ⋙ Q :=
    Submission.Lib.HS304TestTopology.derivedPushforwardOpenSquareIso ℝ f g i k hi hk sq
  have hs (A : Ambient W) : SupportedIn Y (a.obj A) (Set.range k) := by
    apply properDerivedPushforward_supportedIn f hf hK
    have hL : SupportedIn W (L.obj A) (Set.range i) :=
      fun w hw n => stalkZero_derivedExtension i hi (Ri.obj A) w hw n
    apply hL.mono
    rintro _ ⟨x, rfl⟩
    exact ⟨g x, (ConcreteCategory.congr_hom sq.w x).symm⟩
  let t : (a ⋙ Rk) ⋙ Ek ⟶ a :=
    (Functor.associator a Rk Ek).hom ≫
      Functor.whiskerLeft a (derivedExtensionAdjunction k hk).counit ≫ a.rightUnitor.hom
  have (A : Ambient W) : IsIso (t.app A) := by
    have : IsIso ((derivedExtensionAdjunction k hk).counit.app (a.obj A)) :=
      counit_isIso_of_supportedIn k hk (a.obj A) (Set.range k) (fun _ h => h) (hs A)
    dsimp only [t, NatTrans.comp_app, Functor.associator_hom_app,
      Functor.whiskerLeft_app, Functor.rightUnitor_hom_app]
    erw [Category.id_comp, Category.comp_id]
    infer_instance
  have : IsIso t := NatIso.isIso_of_isIso_app t
  let s : a ⋙ Rk ≅ Ri ⋙ Q :=
    Functor.associator L P Rk ≪≫
      Functor.isoWhiskerLeft L bc ≪≫
      (Functor.associator L Ri Q).symm ≪≫
      Functor.isoWhiskerRight (Functor.associator Ri Ei Ri) Q ≪≫
      Functor.isoWhiskerRight
        (Functor.isoWhiskerLeft Ri (derivedExtensionRestrictionIso i hi)) Q ≪≫
      Functor.isoWhiskerRight Ri.rightUnitor Q
  exact (asIso t).symm ≪≫ Functor.isoWhiskerRight (s ≪≫ bc.symm) Ek ≪≫
    Functor.associator P Rk Ek

end
end Submission.Obl.hs304_compact_cylinder_neutral
