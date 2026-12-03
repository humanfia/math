-- Adapted from this LOT tree, o239 `hs304_native_orbit_generator_isometry`,
-- session x1000, commit 540ac38e (branch x1000 at 207751e7),
-- Submission/Obl/hs304_native_orbit_generator_isometry/OpenConstantUnits.lean.
-- Only the namespace was renamed into this obligation's namespace.
import Submission.Lib.HS304SheetGeometry.Source
import Submission.Lib.HS304TestTopology.CanonicalConstants

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_orbit_generator_eq_punctured_deck

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Topology
open Submission.Lib.HS304SheetGeometry Submission.Lib.HS304TestTopology

noncomputable section

/-- The adjunction-normalized restriction of constants is the mate of the
actual canonical coefficient-one direct-image map. -/
theorem openConstantIso_hom_equiv (R : Type) [Ring R] (A : ModuleCat.{0} R)
    {X Y : TopCat.{0}} (i : X ⟶ Y) (hi : IsOpenEmbedding i) :
    (openRestrictionAdjunction R i hi).homEquiv _ _
        ((openConstantIso R i hi).hom.app A) = constantModulePush R A i := by
  let aY := constantSheafAdj (Opens.grothendieckTopology Y) (ModuleCat.{0} R)
    (isTerminalTop : IsTerminal (⊤ : Opens Y))
  let aX := constantSheafAdj (Opens.grothendieckTopology X) (ModuleCat.{0} R)
    (isTerminalTop : IsTerminal (⊤ : Opens X))
  let a := openRestrictionAdjunction R i hi
  have h := Adjunction.homEquiv_leftAdjointUniq_hom_app (aY.comp a) aX A
  change (aY.comp a).homEquiv A (constantModuleSheaf R A X)
    ((openConstantIso R i hi).hom.app A) = aX.unit.app A at h
  rw [Adjunction.comp_homEquiv] at h
  apply (aY.homEquiv _ _).injective
  calc
    _ = aX.unit.app A := h
    _ = _ := by
      rw [Adjunction.homEquiv_unit]
      change (𝟙 A ≫ (constantModuleUnit R A X).app (op ⊤)) =
        (𝟙 A ≫ (constantModuleUnit R A Y).app (op ⊤)) ≫
          (constantModulePush R A i).hom.app (op ⊤)
      simp only [Category.id_comp]
      exact (congr_app (constantModulePush_unit R A i) (op ⊤)).symm

/-- The same coefficient normalization, explicitly as an adjunction-unit
factorization. -/
theorem openConstantIso_unit (R : Type) [Ring R] (A : ModuleCat.{0} R)
    {X Y : TopCat.{0}} (i : X ⟶ Y) (hi : IsOpenEmbedding i) :
    (openRestrictionAdjunction R i hi).unit.app (constantModuleSheaf R A Y) ≫
        (TopCat.Sheaf.pushforward (ModuleCat.{0} R) i).map
          ((openConstantIso R i hi).hom.app A) = constantModulePush R A i := by
  have h := openConstantIso_hom_equiv R A i hi
  change (openRestrictionAdjunction R i hi).unit.app (constantModuleSheaf R A Y) ≫
    (TopCat.Sheaf.pushforward (ModuleCat.{0} R) i).map
      ((openConstantIso R i hi).hom.app A) = constantModulePush R A i at h
  exact h

/-- Restricting the canonical coefficient-one push and applying the
counit gives precisely the normalized restriction of constants. -/
theorem openConstantIso_counit (R : Type) [Ring R] (A : ModuleCat.{0} R)
    {X Y : TopCat.{0}} (i : X ⟶ Y) (hi : IsOpenEmbedding i) :
    (hi.sheafPullback (ModuleCat.{0} R)).map (constantModulePush R A i) ≫
        (openRestrictionAdjunction R i hi).counit.app (constantModuleSheaf R A X) =
      (openConstantIso R i hi).hom.app A := by
  have h := congrArg ((openRestrictionAdjunction R i hi).homEquiv _ _).symm
    (openConstantIso_hom_equiv R A i hi)
  simpa only [Equiv.symm_apply_apply, Adjunction.homEquiv_counit] using h.symm

/-- Every constant coefficient section, on every open set, is retained by
the normalized open restriction comparison. -/
theorem openConstantIso_sections_unit (R : Type) [Ring R] (A : ModuleCat.{0} R)
    {X Y : TopCat.{0}} (i : X ⟶ Y) (hi : IsOpenEmbedding i) :
    Functor.whiskerLeft hi.functor.op (constantModuleUnit R A Y) ≫
        ((openConstantIso R i hi).hom.app A).hom = constantModuleUnit R A X := by
  apply ((constantPresheafAdj (ModuleCat.{0} R)
    (isTerminalTop : IsTerminal (⊤ : Opens X))).homEquiv _ _).injective
  change 𝟙 A ≫ ((constantModuleUnit R A Y).app (op (hi.functor.obj ⊤)) ≫
      ((openConstantIso R i hi).hom.app A).hom.app (op ⊤)) =
    𝟙 A ≫ (constantModuleUnit R A X).app (op ⊤)
  simp only [Category.id_comp]
  have h := congrArg (fun a => (constantModuleUnit R A Y).app (op ⊤) ≫ a.hom.app (op ⊤))
    (openConstantIso_unit R A i hi)
  change (constantModuleUnit R A Y).app (op ⊤) ≫
      ((constantModuleSheaf R A Y).obj.map
          ((hi.isOpenMap.adjunction).counit.app ⊤).op ≫
        ((openConstantIso R i hi).hom.app A).hom.app (op ⊤)) =
    (constantModuleUnit R A Y).app (op ⊤) ≫ (constantModulePush R A i).hom.app (op ⊤) at h
  have hn := (constantModuleUnit R A Y).naturality
    ((hi.isOpenMap.adjunction).counit.app ⊤).op
  change 𝟙 A ≫ (constantModuleUnit R A Y).app (op (hi.functor.obj ⊤)) =
    (constantModuleUnit R A Y).app (op ⊤) ≫
      (constantModuleSheaf R A Y).obj.map
        ((hi.isOpenMap.adjunction).counit.app ⊤).op at hn
  have hn' := (Category.id_comp _).symm.trans hn
  exact ((congrArg (fun z => z ≫ ((openConstantIso R i hi).hom.app A).hom.app (op ⊤)) hn').trans
    ((Category.assoc _ _ _).trans h)).trans
      (congr_app (constantModulePush_unit R A i) (op ⊤))

/-- The inverse comparison has the same sectionwise coefficient-one
normalization. -/
theorem openConstantIso_sections_inv_unit (R : Type) [Ring R] (A : ModuleCat.{0} R)
    {X Y : TopCat.{0}} (i : X ⟶ Y) (hi : IsOpenEmbedding i) :
    constantModuleUnit R A X ≫ ((openConstantIso R i hi).inv.app A).hom =
      Functor.whiskerLeft hi.functor.op (constantModuleUnit R A Y) := by
  let e := (TopCat.Sheaf.forget (ModuleCat.{0} R) X).mapIso ((openConstantIso R i hi).app A)
  change constantModuleUnit R A X ≫ e.inv = _
  rw [Iso.comp_inv_eq]
  exact (openConstantIso_sections_unit R A i hi).symm

end
end Submission.Obl.hs304_orbit_generator_eq_punctured_deck
