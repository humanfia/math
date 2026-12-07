import Submission.Noetherian

import Submission.Probe
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open CategoryTheory.Abelian
open CategoryTheory.Functor
open AlgebraicGeometry

namespace Submission.AffineAcyclicity
noncomputable section

set_option backward.isDefEq.respectTransparency.types false

variable {X Y : TopCat.{0}}

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
noncomputable def topSheafEquiv (H : X ≅ Y) :
    Sheaf (Opens.grothendieckTopology X) AddCommGrpCat ≌
      Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat := by
  let e := (Opens.mapMapIso H).symm
  exact
    { functor := TopCat.Sheaf.pushforward AddCommGrpCat H.hom
      inverse := TopCat.Sheaf.pushforward AddCommGrpCat H.inv
      unitIso := NatIso.ofComponents
        (fun F => ObjectProperty.isoMk _ (isoWhiskerRight e.op.unitIso F.obj))
      counitIso := NatIso.ofComponents
        (fun F => ObjectProperty.isoMk _ (isoWhiskerRight e.op.counitIso F.obj))
      functor_unitIso_comp := fun F => by
        ext U x
        simp only [NatIso.ofComponents_hom_app,
          ObjectProperty.FullSubcategory.comp_hom,
          ObjectProperty.FullSubcategory.id_hom,
          ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom,
          TopCat.Sheaf.pushforward_map,
          NatTrans.comp_app, NatTrans.id_app,
          TopCat.Presheaf.pushforward_map_app',
          isoWhiskerRight_hom, whiskerRight_app,
          ConcreteCategory.comp_apply, ConcreteCategory.id_apply]
        rw [← ConcreteCategory.comp_apply]
        change (F.obj.map _ ≫ F.obj.map _) x = x
        rw [← F.obj.map_comp]
        change (F.obj.map ((e.inverse.map (e.counitInv.app (unop U)) ≫
          e.unitInv.app (e.inverse.obj (unop U))).op)) x = x
        have he := congrArg Quiver.Hom.op
          (e.inverse_counitInv_comp (unop U))
        rw [he, show (𝟙 (e.inverse.obj (unop U))).op = 𝟙 _ by simp]
        exact ConcreteCategory.congr_hom
          (F.obj.map_id (op (e.inverse.obj (unop U)))) x }

set_option linter.checkUnivs false in
noncomputable def topSheafValueAddEquiv (H : X ≅ Y)
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat) :
    F.obj.obj (op (⊤ : Opens X)) ≃+
      ((topSheafEquiv H).functor.obj F).obj.obj (op (⊤ : Opens Y)) := by
  dsimp [topSheafEquiv]
  change F.obj.obj (op (⊤ : Opens X)) ≃+
    F.obj.obj (op ((Opens.map H.hom).obj (⊤ : Opens Y)))
  let i := F.obj.map (eqToHom (Opens.map_top H.hom)).op
  exact (asIso i).addCommGroupIsoToAddEquiv

set_option backward.isDefEq.respectTransparency false in
@[simp]
theorem topSheafEquiv_map_app (H : X ≅ Y)
    {F G : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat}
    (g : F ⟶ G) (U : (Opens Y)ᵒᵖ) :
    ((topSheafEquiv H).functor.map g).hom.app U =
      g.hom.app (op ((Opens.map H.hom).obj (unop U))) := by
  rfl

noncomputable def topSheafHomAddEquiv (H : X ≅ Y)
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat) :
    ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat).obj
        (AddCommGrpCat.of (ULift.{0} ℤ)) ⟶ F) ≃+
      ((constantSheaf (Opens.grothendieckTopology Y) AddCommGrpCat).obj
        (AddCommGrpCat.of (ULift.{0} ℤ)) ⟶
          (topSheafEquiv H).functor.obj F) :=
  (Submission.Probe.constantAddEquivEval (Opens.grothendieckTopology X) F
      isTerminalTop).trans
    ((topSheafValueAddEquiv H F).trans
      (Submission.Probe.constantAddEquivEval (Opens.grothendieckTopology Y)
        ((topSheafEquiv H).functor.obj F) isTerminalTop).symm)

set_option backward.isDefEq.respectTransparency false in
theorem topSheafHomAddEquiv_naturality (H : X ≅ Y)
    {F G : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat}
    (a : (constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat).obj
      (AddCommGrpCat.of (ULift.{0} ℤ)) ⟶ F) (g : F ⟶ G) :
    topSheafHomAddEquiv H G (a ≫ g) =
      topSheafHomAddEquiv H F a ≫ (topSheafEquiv H).functor.map g := by
  apply (Submission.Probe.constantAddEquivEval
    (Opens.grothendieckTopology Y)
    ((topSheafEquiv H).functor.obj G) isTerminalTop).injective
  rw [Submission.Probe.constantAddEquivEval_naturality]
  dsimp [topSheafHomAddEquiv]
  simp only [AddEquiv.apply_symm_apply]
  change topSheafValueAddEquiv H G
      (Submission.Probe.constantAddEquivEval
        (Opens.grothendieckTopology X) G isTerminalTop (a ≫ g)) =
    ((topSheafEquiv H).functor.map g).hom.app (op (⊤ : Opens Y))
      (topSheafValueAddEquiv H F
        (Submission.Probe.constantAddEquivEval
          (Opens.grothendieckTopology X) F isTerminalTop a))
  rw [Submission.Probe.constantAddEquivEval_naturality]
  rw [topSheafEquiv_map_app]
  dsimp [topSheafValueAddEquiv]
  change G.obj.map (eqToHom (Opens.map_top H.hom)).op
      (g.hom.app (op (⊤ : Opens X))
        (Submission.Probe.constantAddEquivEval
          (Opens.grothendieckTopology X) F isTerminalTop a)) =
    g.hom.app (op ((Opens.map H.hom).obj (⊤ : Opens Y)))
      (F.obj.map (eqToHom (Opens.map_top H.hom)).op
        (Submission.Probe.constantAddEquivEval
          (Opens.grothendieckTopology X) F isTerminalTop a))
  exact (ConcreteCategory.congr_hom
    (g.hom.naturality (eqToHom (Opens.map_top H.hom)).op)
    (Submission.Probe.constantAddEquivEval
      (Opens.grothendieckTopology X) F isTerminalTop a)).symm

noncomputable instance topSheafEquiv_additive (H : X ≅ Y) :
    (topSheafEquiv H).functor.Additive :=
  Functor.additive_of_preserves_binary_products _

noncomputable def topSheafCohomologyAddEquiv (H : X ≅ Y)
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat) (n : ℕ) :
    F.H n ≃+ ((topSheafEquiv H).functor.obj F).H n :=
  Submission.Probe.ExtLift.extAddEquiv (topSheafEquiv H).functor
    ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat).obj
      (AddCommGrpCat.of (ULift.{0} ℤ)))
    ((constantSheaf (Opens.grothendieckTopology Y) AddCommGrpCat).obj
      (AddCommGrpCat.of (ULift.{0} ℤ)))
    (topSheafHomAddEquiv H)
    (fun a g => topSheafHomAddEquiv_naturality H a g)
    (injectiveResolution F) n

theorem topSheafCohomologyAddEquiv_naturality (H : X ≅ Y)
    {F G : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat}
    (g : F ⟶ G) (n : ℕ) (x : F.H n) :
    topSheafCohomologyAddEquiv H G n (Sheaf.H.map g n x) =
      Sheaf.H.map ((topSheafEquiv H).functor.map g) n
        (topSheafCohomologyAddEquiv H F n x) := by
  exact Probe.ExtLift.extAddEquiv_naturality (topSheafEquiv H).functor
    ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat).obj
      (AddCommGrpCat.of (ULift.{0} ℤ)))
    ((constantSheaf (Opens.grothendieckTopology Y) AddCommGrpCat).obj
      (AddCommGrpCat.of (ULift.{0} ℤ)))
    (topSheafHomAddEquiv H)
    (fun a h => topSheafHomAddEquiv_naturality H a h)
    (injectiveResolution F) (injectiveResolution G) g
    (Probe.ExtLift.descHom (injectiveResolution F) (injectiveResolution G) g) n x

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
noncomputable def restrictIsoTopSheafEquiv
    {S T : Scheme.{0}} (H : S ≅ T) (M : S.Modules) :
    (M.restrict H.inv).sheaf ≅ (topSheafEquiv (Scheme.forgetToTop.mapIso H)).functor.obj M.sheaf := by
  refine ObjectProperty.isoMk _ (NatIso.ofComponents (fun U =>
    M.sheaf.obj.mapIso (eqToIso (Scheme.Hom.inv_image H (unop U)).symm).op) ?_)
  intro U V f
  dsimp [topSheafEquiv]
  change M.sheaf.obj.map ((Scheme.Hom.opensFunctor H.inv).op.map f) ≫
      M.sheaf.obj.map
        (eqToIso (Scheme.Hom.inv_image H (unop V)).symm).op.hom =
    M.sheaf.obj.map
        (eqToIso (Scheme.Hom.inv_image H (unop U)).symm).op.hom ≫
      M.sheaf.obj.map ((Opens.map H.hom.base).op.map f)
  rw [← M.sheaf.obj.map_comp, ← M.sheaf.obj.map_comp]
  apply congrArg (fun k => M.sheaf.obj.map k)
  exact Subsingleton.elim _ _

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 0 in
noncomputable def overSheafEquivRestrict
    {X : Scheme.{0}} (U : X.Opens) (M : X.Modules) :
    U.sheafEquivOver.functor.obj (M.sheaf.over U) ≅ (M.restrict U.ι).sheaf := by
  let eM := (Scheme.Modules.overFunctorEquiv U).app M
  exact (SheafOfModules.toSheaf (U : Scheme).ringCatSheaf).mapIso eM

noncomputable def sheafHCongr {C : Type*} [Category C]
    {J : GrothendieckTopology C} [HasSheafify J AddCommGrpCat]
    [HasExt (Sheaf J AddCommGrpCat)] {F G : Sheaf J AddCommGrpCat}
    (e : F ≅ G) (n : ℕ) : F.H n ≃+ G.H n where
  toFun := Sheaf.H.map e.hom n
  invFun := Sheaf.H.map e.inv n
  left_inv x := by
    rw [Sheaf.H.map_apply, Sheaf.H.map_apply]
    simp only [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀]
    simp
  right_inv x := by
    rw [Sheaf.H.map_apply, Sheaf.H.map_apply]
    simp only [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀]
    simp
  map_add' := by simp

theorem sheafHCongr_naturality {C : Type*} [Category C]
    {J : GrothendieckTopology C} [HasSheafify J AddCommGrpCat]
    [HasExt (Sheaf J AddCommGrpCat)]
    {F G F' G' : Sheaf J AddCommGrpCat} (eF : F ≅ F') (eG : G ≅ G')
    (g : F ⟶ G) (g' : F' ⟶ G') (h : g ≫ eG.hom = eF.hom ≫ g')
    (n : ℕ) (x : F.H n) :
    sheafHCongr eG n (Sheaf.H.map g n x) =
      Sheaf.H.map g' n (sheafHCongr eF n x) := by
  change Sheaf.H.map eG.hom n (Sheaf.H.map g n x) =
    Sheaf.H.map g' n (Sheaf.H.map eF.hom n x)
  rw [← Sheaf.H.map_comp_apply, h, Sheaf.H.map_comp_apply]

end
end Submission.AffineAcyclicity
