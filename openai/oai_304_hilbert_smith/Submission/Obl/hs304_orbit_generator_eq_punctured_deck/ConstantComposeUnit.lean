-- Adapted from this LOT tree, o239 `hs304_native_orbit_generator_isometry`,
-- session x0994, commit 685a0214 (branch x1000 at 207751e7),
-- Submission/Obl/hs304_native_orbit_generator_isometry/ConstantComposeUnit.lean.
-- Only the namespace was renamed into this obligation's namespace.
import Mathlib.CategoryTheory.Sites.ConstantSheaf

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_orbit_generator_eq_punctured_deck

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

/-- The inverse constant/coefficients comparison preserves the sheafification
unit on every site. -/
theorem constantCommuteCompose_unit {C D E : Type*}
    [Category* C] [Category* D] [Category* E] (J : GrothendieckTopology C) (F : D ⥤ E)
    [HasWeakSheafify J D] [HasWeakSheafify J E]
    [J.HasSheafCompose F] [J.PreservesSheafification F] (A : D) :
    toSheafify J ((Functor.const Cᵒᵖ).obj (F.obj A)) ≫
        ((constantCommuteCompose J F).app A).inv.hom =
      (Functor.constComp Cᵒᵖ A F).inv ≫
        Functor.whiskerRight (toSheafify J ((Functor.const Cᵒᵖ).obj A)) F := by
  let P := (Functor.const Cᵒᵖ).obj A
  let d := (constantCommuteCompose J F).app A
  let η := Functor.constComp Cᵒᵖ A F
  have hd' := constantCommuteCompose_hom_app_hom J F A
  change d.hom.hom = (sheafifyComposeIso J F P).inv ≫ sheafifyMap J η.hom at hd'
  have hd : Functor.whiskerRight (toSheafify J P) F ≫ d.hom.hom =
      η.hom ≫ toSheafify J ((Functor.const Cᵒᵖ).obj (F.obj A)) := by
    calc
      _ = (Functor.whiskerRight (toSheafify J P) F ≫
          (sheafifyComposeIso J F P).inv) ≫ sheafifyMap J η.hom := by
        rw [hd', Category.assoc]
      _ = toSheafify J (P ⋙ F) ≫ sheafifyMap J η.hom :=
        congrArg (fun z => z ≫ sheafifyMap J η.hom) (sheafComposeIso_inv_fac J F P)
      _ = η.hom ≫ toSheafify J ((Functor.const Cᵒᵖ).obj (F.obj A)) :=
        (toSheafify_naturality J η.hom).symm
  have hid : d.hom.hom ≫ d.inv.hom = 𝟙 _ :=
    congrArg (fun u => u.hom) d.hom_inv_id
  change toSheafify J ((Functor.const Cᵒᵖ).obj (F.obj A)) ≫ d.inv.hom = _
  calc
    _ = (η.inv ≫ (η.hom ≫ toSheafify J ((Functor.const Cᵒᵖ).obj (F.obj A)))) ≫
        d.inv.hom :=
      congrArg (fun z => z ≫ d.inv.hom)
        (η.inv_hom_id_assoc (toSheafify J ((Functor.const Cᵒᵖ).obj (F.obj A)))).symm
    _ = (η.inv ≫ (Functor.whiskerRight (toSheafify J P) F ≫ d.hom.hom)) ≫
        d.inv.hom := by rw [hd]
    _ = η.inv ≫ Functor.whiskerRight (toSheafify J P) F ≫
        (d.hom.hom ≫ d.inv.hom) := by simp only [Category.assoc]
    _ = _ := by
      rw [hid]
      exact congrArg (fun z => η.inv ≫ z)
        (Category.comp_id (Functor.whiskerRight (toSheafify J P) F))


end
end Submission.Obl.hs304_orbit_generator_eq_punctured_deck
