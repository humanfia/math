-- Adapted from: here:o166
-- Source: session x0611, commit 026b779, Submission/Obl/hs304_concrete_character_measures/OpenConstantNormalization.lean.
import Submission.Lib.HS304TestTopology.CanonicalConstants
import Submission.Lib.HS304TestTopology.OpenBaseChange
import Mathlib.CategoryTheory.Adjunction.Unique

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Lib.HS304OpenCoefficientTransport


open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304TestTopology

noncomputable section

private def opensTerminal (X : TopCat.{0}) : IsTerminal (⊤ : Opens X) :=
  IsTerminal.ofUniqueHom (fun _ => homOfLE le_top) (fun _ _ => Subsingleton.elim _ _)

/-- The sectionwise adjunction for the actual naive open restriction. -/
def naiveOpenRestrictionAdjunction (R : Type) [Ring R] {X Y : TopCat.{0}}
    (i : X ⟶ Y) (hi : Topology.IsOpenEmbedding i) :
    hi.sheafPullback (ModuleCat.{0} R) ⊣ TopCat.Sheaf.pushforward (ModuleCat.{0} R) i := by
  letI := hi.functor_isContinuous
  exact hi.isOpenMap.adjunction.sheafPushforwardContinuous
    (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)

/-- The actual restriction of constants, normalized by its sectionwise unit. -/
def naiveOpenConstantIso (R : Type) [Ring R] {X Y : TopCat.{0}}
    (i : X ⟶ Y) (hi : Topology.IsOpenEmbedding i) :
    constantSheaf (Opens.grothendieckTopology Y) (ModuleCat.{0} R) ⋙
        hi.sheafPullback (ModuleCat.{0} R) ≅
      constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} R) :=
  Adjunction.leftAdjointUniq
    ((constantSheafAdj (Opens.grothendieckTopology Y) (ModuleCat.{0} R)
      (opensTerminal Y)).comp (naiveOpenRestrictionAdjunction R i hi))
    (constantSheafAdj (Opens.grothendieckTopology X) (ModuleCat.{0} R) (opensTerminal X))

/-- The restriction comparison sends the actual coefficient-one section
to the actual coefficient-one section on every open. -/
theorem naiveOpenConstantIso_unit (R : Type) [Ring R] (A : ModuleCat.{0} R)
    {X Y : TopCat.{0}} (i : X ⟶ Y) (hi : Topology.IsOpenEmbedding i) :
    Functor.whiskerLeft hi.functor.op (constantModuleUnit R A Y) ≫
        ((naiveOpenConstantIso R i hi).hom.app A).hom = constantModuleUnit R A X := by
  let aY := constantSheafAdj (Opens.grothendieckTopology Y) (ModuleCat.{0} R) (opensTerminal Y)
  let aX := constantSheafAdj (Opens.grothendieckTopology X) (ModuleCat.{0} R) (opensTerminal X)
  let ai := naiveOpenRestrictionAdjunction R i hi
  have h := Adjunction.homEquiv_leftAdjointUniq_hom_app (aY.comp ai) aX A
  rw [Adjunction.comp_homEquiv] at h
  change (constantModuleUnit R A Y).app (op ⊤) ≫
    ((constantModuleSheaf R A Y).obj.map
      (homOfLE (show hi.functor.obj ⊤ ≤ ⊤ from le_top)).op ≫
        ((naiveOpenConstantIso R i hi).hom.app A).hom.app (op ⊤)) =
      (constantModuleUnit R A X).app (op ⊤) at h
  have hn := (constantModuleUnit R A Y).naturality
    (homOfLE (show hi.functor.obj ⊤ ≤ ⊤ from le_top)).op
  change 𝟙 A ≫ (constantModuleUnit R A Y).app (op (hi.functor.obj ⊤)) =
    (constantModuleUnit R A Y).app (op ⊤) ≫
      (constantModuleSheaf R A Y).obj.map _ at hn
  rw [Category.id_comp] at hn
  rw [← Category.assoc, ← hn] at h
  let α := Functor.whiskerLeft hi.functor.op (constantModuleUnit R A Y) ≫
    ((naiveOpenConstantIso R i hi).hom.app A).hom
  change α.app (op ⊤) = (constantModuleUnit R A X).app (op ⊤) at h
  apply NatTrans.ext
  funext O
  have hα := α.naturality (homOfLE (show O.unop ≤ ⊤ from le_top)).op
  have hβ := (constantModuleUnit R A X).naturality
    (homOfLE (show O.unop ≤ ⊤ from le_top)).op
  change 𝟙 A ≫ α.app O = α.app (op ⊤) ≫ _ at hα
  change 𝟙 A ≫ (constantModuleUnit R A X).app O =
    (constantModuleUnit R A X).app (op ⊤) ≫ _ at hβ
  rw [Category.id_comp, h] at hα
  rw [Category.id_comp] at hβ
  exact hα.trans hβ.symm

/-- Open base change preserves the normalized constant-coefficient map. -/
theorem constantModulePush_openRestriction (R : Type) [Ring R] (A : ModuleCat.{0} R)
    {X Y : TopCat.{0}} (f : X ⟶ Y) (V : Opens Y) :
    ((naiveOpenConstantIso R (openInclusion V) (openInclusion_isOpenEmbedding V)).inv.app A) ≫
        (coefficientRestriction R V).map (constantModulePush R A f) ≫
        (pushforwardOpenRestrictionIso R f V).hom.app (constantModuleSheaf R A X) ≫
        (TopCat.Sheaf.pushforward (ModuleCat.{0} R) (restrictedProjection f V)).map
          ((naiveOpenConstantIso R (openInclusion ((Opens.map f).obj V))
            (openInclusion_isOpenEmbedding ((Opens.map f).obj V))).hom.app A) =
      constantModulePush R A (restrictedProjection f V) := by
  let ev := (naiveOpenConstantIso R (openInclusion V) (openInclusion_isOpenEmbedding V)).app A
  let eu := (naiveOpenConstantIso R (openInclusion ((Opens.map f).obj V))
    (openInclusion_isOpenEmbedding ((Opens.map f).obj V))).app A
  let B := (TopCat.Sheaf.pushforward (ModuleCat.{0} R) (restrictedProjection f V)).obj
    (constantModuleSheaf R A (TopCat.of ((Opens.map f).obj V)))
  apply ((sheafificationAdjunction (Opens.grothendieckTopology (TopCat.of V))
    (ModuleCat.{0} R)).homEquiv _ B).injective
  change constantModuleUnit R A (TopCat.of V) ≫
      (ev.inv.hom ≫ ((coefficientRestriction R V).map (constantModulePush R A f)).hom ≫
        ((pushforwardOpenRestrictionIso R f V).hom.app _).hom ≫
        ((TopCat.Sheaf.pushforward (ModuleCat.{0} R) (restrictedProjection f V)).map eu.hom).hom) =
    constantModuleUnit R A (TopCat.of V) ≫ (constantModulePush R A (restrictedProjection f V)).hom
  rw [constantModulePush_unit]
  have hv := naiveOpenConstantIso_unit R A (openInclusion V) (openInclusion_isOpenEmbedding V)
  change Functor.whiskerLeft _ (constantModuleUnit R A Y) ≫ ev.hom.hom = _ at hv
  rw [← hv, Category.assoc, ← Category.assoc ev.hom.hom ev.inv.hom,
    ← ObjectProperty.FullSubcategory.comp_hom, ev.hom_inv_id]
  apply NatTrans.ext
  funext O
  change (constantModuleUnit R A Y).app (op ((openInclusion_isOpenEmbedding V).functor.obj O.unop)) ≫
      ((constantModulePush R A f).hom.app (op ((openInclusion_isOpenEmbedding V).functor.obj O.unop)) ≫
        (((pushforwardOpenRestrictionIso R f V).hom.app (constantModuleSheaf R A X)).hom.app O ≫
          eu.hom.hom.app (op ((Opens.map (restrictedProjection f V)).obj O.unop)))) = _
  have hf := congr_app (constantModulePush_unit R A f)
    (op ((openInclusion_isOpenEmbedding V).functor.obj O.unop))
  change (constantModuleUnit R A Y).app _ ≫ (constantModulePush R A f).hom.app _ =
    (constantModuleUnit R A X).app _ at hf
  rw [← Category.assoc, hf]
  let he := congrArg op (openBaseChange_sectionOpens f V O.unop)
  have hbc : ((pushforwardOpenRestrictionIso R f V).hom.app
      (constantModuleSheaf R A X)).hom.app O =
    (constantModuleSheaf R A X).obj.map (eqToHom he) := by
    simp only [pushforwardOpenRestrictionIso, NatIso.ofComponents_hom_app]
    rfl
  rw [hbc]
  have hn := (constantModuleUnit R A X).naturality (eqToHom he)
  change 𝟙 A ≫ (constantModuleUnit R A X).app _ =
    (constantModuleUnit R A X).app _ ≫ (constantModuleSheaf R A X).obj.map (eqToHom he) at hn
  rw [Category.id_comp] at hn
  rw [← Category.assoc]
  change ((constantModuleUnit R A X).app
      (op ((Opens.map f).obj ((openInclusion_isOpenEmbedding V).functor.obj O.unop))) ≫
      (constantModuleSheaf R A X).obj.map (eqToHom he)) ≫ _ = _
  rw [← hn]
  exact congr_app (naiveOpenConstantIso_unit R A
    (openInclusion ((Opens.map f).obj V))
    (openInclusion_isOpenEmbedding ((Opens.map f).obj V)))
      (op ((Opens.map (restrictedProjection f V)).obj O.unop))

/-- The actual coefficient-one map is invertible on a region where the
restricted source projection is a homeomorphism. -/
theorem constantModulePush_openRestriction_isIso (R : Type) [Ring R]
    (A : ModuleCat.{0} R) {X Y : TopCat.{0}} (f : X ⟶ Y) (V : Opens Y)
    [IsIso (restrictedProjection f V)] :
    IsIso ((coefficientRestriction R V).map (constantModulePush R A f)) := by
  let ev := (naiveOpenConstantIso R (openInclusion V) (openInclusion_isOpenEmbedding V)).app A
  let eu := (naiveOpenConstantIso R (openInclusion ((Opens.map f).obj V))
    (openInclusion_isOpenEmbedding ((Opens.map f).obj V))).app A
  let bc := (pushforwardOpenRestrictionIso R f V).app (constantModuleSheaf R A X)
  let H := TopCat.Sheaf.pushforward (ModuleCat.{0} R) (restrictedProjection f V)
  haveI : IsIso (constantModulePush R A (restrictedProjection f V)) :=
    constantModulePush_isIso_of_iso R A (asIso (restrictedProjection f V))
  haveI : IsIso (ev.inv ≫ (coefficientRestriction R V).map (constantModulePush R A f) ≫
      bc.hom ≫ H.map eu.hom) := by
    have hh := constantModulePush_openRestriction R A f V
    change ev.inv ≫ (coefficientRestriction R V).map (constantModulePush R A f) ≫
      bc.hom ≫ H.map eu.hom = _ at hh
    rw [hh]
    infer_instance
  haveI := IsIso.of_isIso_comp_left ev.inv
    ((coefficientRestriction R V).map (constantModulePush R A f) ≫ bc.hom ≫ H.map eu.hom)
  exact IsIso.of_isIso_comp_right
    ((coefficientRestriction R V).map (constantModulePush R A f)) (bc.hom ≫ H.map eu.hom)

end
end Submission.Lib.HS304OpenCoefficientTransport
