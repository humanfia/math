-- Adapted from this LOT tree, o239 `hs304_native_orbit_generator_isometry`,
-- session x1000, commit 540ac38e (branch x1000 at 207751e7),
-- Submission/Obl/hs304_native_orbit_generator_isometry/OpenSquareConstants.lean.
-- Only the namespace was renamed into this obligation's namespace.
import Submission.Obl.hs304_orbit_generator_eq_punctured_deck.OpenConstantUnits
import Submission.Obl.hs304_orbit_generator_eq_punctured_deck.OpenSquareUnits

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_orbit_generator_eq_punctured_deck

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Topology
open Submission.Lib.HS304SheetGeometry Submission.Lib.HS304TestTopology

noncomputable section

/-- The actual sectionwise open-square comparison takes every canonical
constant coefficient section to the same coefficient section. -/
theorem pushforwardOpenSquareIso_constant_sections
    (R : Type) [Ring R] (A : ModuleCat.{0} R) {X Y X' Y' : TopCat.{0}}
    (f : X ⟶ Y) (g : X' ⟶ Y') (i : X' ⟶ X) (k : Y' ⟶ Y)
    (hi : IsOpenEmbedding i) (hk : IsOpenEmbedding k) (sq : IsPullback i g f k) :
    Functor.whiskerLeft hk.functor.op (constantModuleUnit R A Y) ≫
      ((openModuleRestriction R k hk).map (constantModulePush R A f)).hom ≫
      ((pushforwardOpenSquareIso R f g i k hi hk sq).hom.app
        (constantModuleSheaf R A X)).hom ≫
      ((TopCat.Sheaf.pushforward (ModuleCat.{0} R) g).map
        ((openConstantIso R i hi).hom.app A)).hom =
    constantModuleUnit R A Y' ≫ (constantModulePush R A g).hom := by
  apply NatTrans.ext
  funext O
  let m := eqToHom (congrArg op (openSquare_sectionOpens f g i k hi hk sq O.unop))
  have hf := congr_app (constantModulePush_unit R A f) (op (hk.functor.obj O.unop))
  have hg := congr_app (constantModulePush_unit R A g) O
  have hiu := congr_app (openConstantIso_sections_unit R A i hi)
    (op ((Opens.map g).obj O.unop))
  have hn := (constantModuleUnit R A X).naturality m
  change 𝟙 A ≫ (constantModuleUnit R A X).app
      (op (hi.functor.obj ((Opens.map g).obj O.unop))) =
    (constantModuleUnit R A X).app
      (op ((Opens.map f).obj (hk.functor.obj O.unop))) ≫
        (constantModuleSheaf R A X).obj.map m at hn
  have hn' := hn.symm.trans (Category.id_comp _)
  change (constantModuleUnit R A Y).app (op (hk.functor.obj O.unop)) ≫
      (constantModulePush R A f).hom.app (op (hk.functor.obj O.unop)) ≫
      (constantModuleSheaf R A X).obj.map m ≫
      ((openConstantIso R i hi).hom.app A).hom.app
        (op ((Opens.map g).obj O.unop)) =
    (constantModuleUnit R A Y').app O ≫ (constantModulePush R A g).hom.app O
  change (constantModuleUnit R A Y).app (op (hk.functor.obj O.unop)) ≫
      (constantModulePush R A f).hom.app (op (hk.functor.obj O.unop)) =
    (constantModuleUnit R A X).app
      (op ((Opens.map f).obj (hk.functor.obj O.unop))) at hf
  change (constantModuleUnit R A X).app
      (op (hi.functor.obj ((Opens.map g).obj O.unop))) ≫
      ((openConstantIso R i hi).hom.app A).hom.app
        (op ((Opens.map g).obj O.unop)) =
    (constantModuleUnit R A X').app (op ((Opens.map g).obj O.unop)) at hiu
  change (constantModuleUnit R A Y').app O ≫ (constantModulePush R A g).hom.app O =
    (constantModuleUnit R A X').app (op ((Opens.map g).obj O.unop)) at hg
  calc
    _ = (constantModuleUnit R A X).app
        (op ((Opens.map f).obj (hk.functor.obj O.unop))) ≫
        (constantModuleSheaf R A X).obj.map m ≫
        ((openConstantIso R i hi).hom.app A).hom.app
          (op ((Opens.map g).obj O.unop)) := by
      rw [← Category.assoc, hf]
    _ = (constantModuleUnit R A X).app
        (op (hi.functor.obj ((Opens.map g).obj O.unop))) ≫
        ((openConstantIso R i hi).hom.app A).hom.app
          (op ((Opens.map g).obj O.unop)) := by rw [← Category.assoc, hn']
    _ = (constantModuleUnit R A X').app (op ((Opens.map g).obj O.unop)) := hiu
    _ = _ := hg.symm

/-- Canonical coefficient-one direct images commute with the actual open
square after the adjunction-normalized restriction of constants. -/
theorem constantModulePush_openSquare
    (R : Type) [Ring R] (A : ModuleCat.{0} R) {X Y X' Y' : TopCat.{0}}
    (f : X ⟶ Y) (g : X' ⟶ Y') (i : X' ⟶ X) (k : Y' ⟶ Y)
    (hi : IsOpenEmbedding i) (hk : IsOpenEmbedding k) (sq : IsPullback i g f k) :
    (openModuleRestriction R k hk).map (constantModulePush R A f) ≫
      (pushforwardOpenSquareIso R f g i k hi hk sq).hom.app (constantModuleSheaf R A X) ≫
      (TopCat.Sheaf.pushforward (ModuleCat.{0} R) g).map
        ((openConstantIso R i hi).hom.app A) =
    (openConstantIso R k hk).hom.app A ≫ constantModulePush R A g := by
  let e := (openConstantIso R k hk).app A
  let a := (openModuleRestriction R k hk).map (constantModulePush R A f) ≫
    (pushforwardOpenSquareIso R f g i k hi hk sq).hom.app (constantModuleSheaf R A X) ≫
    (TopCat.Sheaf.pushforward (ModuleCat.{0} R) g).map ((openConstantIso R i hi).hom.app A)
  let b := e.hom ≫ constantModulePush R A g
  let η := Functor.whiskerLeft hk.functor.op (constantModuleUnit R A Y)
  have h : η ≫ a.hom = η ≫ b.hom := by
    calc
      _ = constantModuleUnit R A Y' ≫ (constantModulePush R A g).hom :=
        pushforwardOpenSquareIso_constant_sections R A f g i k hi hk sq
      _ = η ≫ b.hom := by
        exact (congrArg (fun z => z ≫ (constantModulePush R A g).hom)
          (openConstantIso_sections_unit R A k hk).symm).trans (Category.assoc _ _ _)
  change a = b
  apply (cancel_epi e.inv).1
  apply Sheaf.hom_ext
  apply sheafify_hom_ext (Opens.grothendieckTopology Y') _ _
    ((TopCat.Sheaf.pushforward (ModuleCat.{0} R) g).obj (constantModuleSheaf R A X')).property
  change constantModuleUnit R A Y' ≫ (e.inv.hom ≫ a.hom) =
    constantModuleUnit R A Y' ≫ (e.inv.hom ≫ b.hom)
  calc
    _ = (constantModuleUnit R A Y' ≫ e.inv.hom) ≫ a.hom :=
      (Category.assoc _ _ _).symm
    _ = η ≫ a.hom := congrArg (fun z => z ≫ a.hom)
      (openConstantIso_sections_inv_unit R A k hk)
    _ = η ≫ b.hom := h
    _ = (constantModuleUnit R A Y' ≫ e.inv.hom) ≫ b.hom :=
      congrArg (fun z => z ≫ b.hom) (openConstantIso_sections_inv_unit R A k hk).symm
    _ = _ := Category.assoc _ _ _

end
end Submission.Obl.hs304_orbit_generator_eq_punctured_deck
