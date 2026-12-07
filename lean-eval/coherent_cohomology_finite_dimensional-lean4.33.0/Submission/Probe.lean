import Submission.CohomologyScalars
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import Mathlib.CategoryTheory.Sites.Over

open CategoryTheory Limits Opposite

set_option linter.unusedSectionVars false

namespace Submission.Probe

set_option backward.isDefEq.respectTransparency.types false

universe w v₁ v₂ u₁ u₂

section

variable {C : Type u₁} [Category.{v₁} C] [Abelian C]
variable {D : Type u₂} [Category.{v₂} D] [Abelian D]
variable (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
  [PreservesFiniteColimits F] [F.PreservesInjectiveObjects]
variable {Y : C}

noncomputable def mapInjectiveResolution (I : InjectiveResolution Y) :
    InjectiveResolution (F.obj Y) where
  cocomplex := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
  injective n := F.injective_obj_of_injective (I.injective n)
  ι := (HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℕ) 0).inv.app Y ≫
    (F.mapHomologicalComplex (ComplexShape.up ℕ)).map I.ι
  quasiIso := by
    letI : F.PreservesHomology := inferInstance
    let a := (HomologicalComplex.singleMapHomologicalComplex F
      (ComplexShape.up ℕ) 0).inv.app Y
    let b := (F.mapHomologicalComplex (ComplexShape.up ℕ)).map I.ι
    haveI : IsIso a := by dsimp [a]; infer_instance
    haveI : QuasiIso a := inferInstance
    have hb : QuasiIso b := by dsimp [b]; infer_instance
    change QuasiIso (a ≫ b)
    exact quasiIso_comp (hφ := inferInstance) (hφ' := hb) a b

end

section

variable {C : Type u₁} [Category.{v₁} C] (J : GrothendieckTopology C)
variable (U : C)

noncomputable abbrev R := J.overPullback AddCommGrpCat U
noncomputable abbrev L := (Over.forget U).sheafPullback AddCommGrpCat (J.over U) J

-- Exactness instances for the over-site functors are installed locally later.

end

section HomEquiv

variable {C : Type u₁} [Category.{v₁} C]

noncomputable def freeYonedaAddEquiv (P : Cᵒᵖ ⥤ AddCommGrpCat.{v₁}) (U : C) :
    (yoneda.obj U ⋙ AddCommGrpCat.free ⟶ P) ≃+ P.obj (.op U) where
  toEquiv := (((AddCommGrpCat.adj).whiskerRight Cᵒᵖ).homEquiv
    (yoneda.obj U) P).trans yonedaEquiv
  map_add' _ _ := rfl

noncomputable def sheafifiedFreeYonedaAddEquiv
    (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{v₁}]
    (F : Sheaf J AddCommGrpCat.{v₁}) (U : C) :
    ((presheafToSheaf J AddCommGrpCat.{v₁}).obj
      (yoneda.obj U ⋙ AddCommGrpCat.free) ⟶ F) ≃+ F.obj.obj (.op U) :=
  ((sheafificationAdjunction J AddCommGrpCat).homAddEquiv _ F).trans
    (freeYonedaAddEquiv F.obj U)

theorem sheafifiedFreeYonedaAddEquiv_naturality
    (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{v₁}]
    {F G : Sheaf J AddCommGrpCat.{v₁}} (g : F ⟶ G) (U : C)
    (a : (presheafToSheaf J AddCommGrpCat.{v₁}).obj
      (yoneda.obj U ⋙ AddCommGrpCat.free) ⟶ F) :
    sheafifiedFreeYonedaAddEquiv J G U (a ≫ g) =
      g.hom.app (.op U) (sheafifiedFreeYonedaAddEquiv J F U a) := by
  rfl

noncomputable def constantAddEquivEval
    (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{v₁}]
    (F : Sheaf J AddCommGrpCat.{v₁}) {T : C} (hT : IsTerminal T) :
    ((constantSheaf J AddCommGrpCat.{v₁}).obj
      (AddCommGrpCat.of (ULift.{v₁} ℤ)) ⟶ F) ≃+
      F.obj.obj (.op T) :=
  ((constantSheafAdj J AddCommGrpCat hT).homAddEquiv _ F).trans
    (AddCommGrpCat.uliftZMultiplesAddEquiv _)

theorem constantAddEquivEval_naturality
    (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{v₁}]
    {F G : Sheaf J AddCommGrpCat.{v₁}} (g : F ⟶ G)
    {T : C} (hT : IsTerminal T)
    (a : (constantSheaf J AddCommGrpCat.{v₁}).obj
      (AddCommGrpCat.of (ULift.{v₁} ℤ)) ⟶ F) :
    constantAddEquivEval J G hT (a ≫ g) =
      g.hom.app (.op T) (constantAddEquivEval J F hT a) := by
  rfl

noncomputable def hPrimeHomAddEquivOver
    (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{v₁}]
    (F : Sheaf J AddCommGrpCat.{v₁}) (U : C)
    [HasSheafify (J.over U) AddCommGrpCat.{v₁}] :
    ((presheafToSheaf J AddCommGrpCat.{v₁}).obj
        (yoneda.obj U ⋙ AddCommGrpCat.free) ⟶ F) ≃+
      ((constantSheaf (J.over U) AddCommGrpCat.{v₁}).obj
          (AddCommGrpCat.of (ULift.{v₁} ℤ)) ⟶ F.over U) :=
  (sheafifiedFreeYonedaAddEquiv J F U).trans
    (constantAddEquivEval (J.over U) (F.over U) (Over.mkIdTerminal (X := U))).symm

theorem hPrimeHomAddEquivOver_naturality
    (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{v₁}]
    {F G : Sheaf J AddCommGrpCat.{v₁}} (g : F ⟶ G) (U : C)
    [HasSheafify (J.over U) AddCommGrpCat.{v₁}]
    (a : (presheafToSheaf J AddCommGrpCat.{v₁}).obj
      (yoneda.obj U ⋙ AddCommGrpCat.free) ⟶ F) :
    hPrimeHomAddEquivOver J G U (a ≫ g) =
      hPrimeHomAddEquivOver J F U a ≫ (J.overPullback AddCommGrpCat.{v₁} U).map g := by
  let eF := constantAddEquivEval (J.over U) (F.over U)
    (Over.mkIdTerminal (X := U))
  let eG := constantAddEquivEval (J.over U) (G.over U)
    (Over.mkIdTerminal (X := U))
  apply eG.injective
  rw [constantAddEquivEval_naturality]
  change eG (hPrimeHomAddEquivOver J G U (a ≫ g)) =
    g.hom.app (.op U) (eF (hPrimeHomAddEquivOver J F U a))
  rw [show eG (hPrimeHomAddEquivOver J G U (a ≫ g)) =
      sheafifiedFreeYonedaAddEquiv J G U (a ≫ g) by
    exact eG.apply_symm_apply _]
  rw [show eF (hPrimeHomAddEquivOver J F U a) =
      sheafifiedFreeYonedaAddEquiv J F U a by
    exact eF.apply_symm_apply _]
  exact sheafifiedFreeYonedaAddEquiv_naturality J g U a

end HomEquiv

namespace ExtLift

open CategoryTheory.Abelian

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [HasExt.{w} C]
variable {D : Type u₂} [Category.{v₂} D] [Abelian D] [HasExt.{w} D]
variable (R : C ⥤ D) [R.Additive] [PreservesFiniteLimits R]
  [PreservesFiniteColimits R] [R.PreservesInjectiveObjects]
variable (A : C) (B : D)
variable (e : ∀ Y : C, (A ⟶ Y) ≃+ (B ⟶ R.obj Y))
variable (e_naturality : ∀ {Y Z : C} (a : A ⟶ Y) (g : Y ⟶ Z),
  e Z (a ≫ g) = e Y a ≫ R.map g)

theorem addEquivZero_mkZero {X Y : C} (f : X ⟶ Y) :
    Ext.addEquiv₀ (Ext.mk₀ f) = f := by
  apply (Ext.mk₀_bijective X Y).1
  rw [Ext.mk₀_addEquiv₀_apply]

theorem addEquivZero_symm_eq_mkZero {X Y : C} (f : X ⟶ Y) :
    Ext.addEquiv₀.symm f = Ext.mk₀ f := by
  apply Ext.addEquiv₀.injective
  rw [AddEquiv.apply_symm_apply, addEquivZero_mkZero]

noncomputable def mapInjectiveResolution' {Y : C} (I : InjectiveResolution Y) :
    InjectiveResolution (R.obj Y) := mapInjectiveResolution R I

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
noncomputable def mapInjectiveResolutionHom {Y Z : C}
    {I : InjectiveResolution Y} {I' : InjectiveResolution Z} {g : Y ⟶ Z}
    (φ : InjectiveResolution.Hom I I' g) :
    InjectiveResolution.Hom (mapInjectiveResolution' R I)
      (mapInjectiveResolution' R I') (R.map g) where
  hom := (R.mapHomologicalComplex (ComplexShape.up ℕ)).map φ.hom
  ι_f_zero_comp_hom_f_zero := by
    have h : R.map (I.ι.f 0) ≫ R.map (φ.hom.f 0) =
        R.map g ≫ R.map (I'.ι.f 0) := by
      simpa only [Functor.map_comp, CochainComplex.single₀_map_f_zero] using
        congrArg (fun k => R.map k) φ.ι_f_zero_comp_hom_f_zero
    dsimp only [mapInjectiveResolution', mapInjectiveResolution]
    simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
      HomologicalComplex.singleMapHomologicalComplex_inv_app_self,
      CochainComplex.single₀ObjXSelf, CochainComplex.single₀_obj_zero,
      Iso.refl_hom, Iso.refl_inv, CochainComplex.single₀_map_f_zero]
    rw [R.map_id Y, R.map_id Z]
    simpa only [Category.id_comp] using h

noncomputable def descHom {Y Z : C} (I : InjectiveResolution Y)
    (I' : InjectiveResolution Z) (g : Y ⟶ Z) :
    InjectiveResolution.Hom I I' g where
  hom := InjectiveResolution.desc g I' I
  ι_f_zero_comp_hom_f_zero := by
    simpa using InjectiveResolution.desc_commutes_zero g I' I

include e_naturality in
theorem e_symm_naturality {Y Z : C} (b : B ⟶ R.obj Y) (g : Y ⟶ Z) :
    (e Z).symm (b ≫ R.map g) = (e Y).symm b ≫ g := by
  apply (e Z).injective
  rw [e_naturality]
  simp

noncomputable def extAddEquivZero (Y : C) :
    Ext A Y 0 ≃+ Ext B (R.obj Y) 0 :=
  Ext.addEquiv₀.trans ((e Y).trans Ext.addEquiv₀.symm)

include e_naturality in
theorem extAddEquivZero_naturality {Y Z : C} (g : Y ⟶ Z) (x : Ext A Y 0) :
    extAddEquivZero R A B e Z
        (x.comp (Ext.mk₀ g) (add_zero 0)) =
      (extAddEquivZero R A B e Y x).comp
        (Ext.mk₀ (R.map g)) (add_zero 0) := by
  apply Ext.addEquiv₀.injective
  dsimp only [extAddEquivZero, AddEquiv.trans_apply]
  rw [AddEquiv.apply_symm_apply]
  change e Z (Ext.addEquiv₀ (x.comp (Ext.mk₀ g) (add_zero 0))) =
    Ext.addEquiv₀ ((Ext.addEquiv₀.symm (e Y (Ext.addEquiv₀ x))).comp
      (Ext.mk₀ (R.map g)) (add_zero 0))
  have hx : Ext.addEquiv₀ (x.comp (Ext.mk₀ g) (add_zero 0)) =
      Ext.addEquiv₀ x ≫ g := by
    apply (Ext.mk₀_bijective _ _).1
    rw [Ext.mk₀_addEquiv₀_apply, ← Ext.mk₀_addEquiv₀_apply x,
      Ext.mk₀_comp_mk₀, addEquivZero_mkZero]
  have hR : Ext.addEquiv₀
      ((Ext.addEquiv₀.symm (e Y (Ext.addEquiv₀ x))).comp
        (Ext.mk₀ (R.map g)) (add_zero 0)) =
      e Y (Ext.addEquiv₀ x) ≫ R.map g := by
    apply (Ext.mk₀_bijective _ _).1
    rw [Ext.mk₀_addEquiv₀_apply, addEquivZero_symm_eq_mkZero,
      Ext.mk₀_comp_mk₀]
  rw [hx, hR]
  exact e_naturality (Ext.addEquiv₀ x) g

structure PositiveRepresentative {Y : C} (I : InjectiveResolution Y) (k : ℕ)
    (x : Ext A Y (k + 1)) where
  f : A ⟶ I.cocomplex.X (k + 1)
  cocycle : f ≫ I.cocomplex.d (k + 1) (k + 2) = 0
  extMk_eq : I.extMk f (k + 2) rfl cocycle = x

noncomputable def positiveRepresentative {Y : C} (I : InjectiveResolution Y)
    (k : ℕ) (x : Ext A Y (k + 1)) : PositiveRepresentative A I k x := by
  let h := I.extMk_surjective x (k + 2) rfl
  let f := Classical.choose h
  let hf := Classical.choose (Classical.choose_spec h)
  exact ⟨f, hf, (Classical.choose_spec (Classical.choose_spec h))⟩

include e_naturality in
theorem mapped_cocycle {Y : C} (I : InjectiveResolution Y) (k : ℕ)
    (f : A ⟶ I.cocomplex.X (k + 1))
    (hf : f ≫ I.cocomplex.d (k + 1) (k + 2) = 0) :
    e _ f ≫ (mapInjectiveResolution' R I).cocomplex.d (k + 1) (k + 2) = 0 := by
  change e _ f ≫ R.map (I.cocomplex.d (k + 1) (k + 2)) = 0
  rw [← e_naturality]
  simp [hf]

include e_naturality in
theorem symm_cocycle {Y : C} (I : InjectiveResolution Y) (k : ℕ)
    (f : B ⟶ (mapInjectiveResolution' R I).cocomplex.X (k + 1))
    (hf : f ≫ (mapInjectiveResolution' R I).cocomplex.d (k + 1) (k + 2) = 0) :
    (e _).symm f ≫ I.cocomplex.d (k + 1) (k + 2) = 0 := by
  apply (e _).injective
  rw [e_naturality]
  simp only [AddEquiv.apply_symm_apply, map_zero]
  exact hf

noncomputable def positiveForward {Y : C} (I : InjectiveResolution Y)
    (k : ℕ) (x : Ext A Y (k + 1)) : Ext B (R.obj Y) (k + 1) :=
  let p := positiveRepresentative A I k x
  let RI := mapInjectiveResolution' R I
  RI.extMk (e _ p.f) (k + 2) rfl
    (mapped_cocycle R A B e e_naturality I k p.f p.cocycle)

noncomputable def positiveBackward {Y : C} (I : InjectiveResolution Y)
    (k : ℕ) (x : Ext B (R.obj Y) (k + 1)) : Ext A Y (k + 1) :=
  let RI := mapInjectiveResolution' R I
  let p := positiveRepresentative B RI k x
  I.extMk ((e _).symm p.f) (k + 2) rfl
    (symm_cocycle R A B e e_naturality I k p.f p.cocycle)

theorem positiveForward_extMk {Y : C} (I : InjectiveResolution Y)
    (k : ℕ) (f : A ⟶ I.cocomplex.X (k + 1))
    (hf : f ≫ I.cocomplex.d (k + 1) (k + 2) = 0) :
    positiveForward R A B e e_naturality I k
        (I.extMk f (k + 2) rfl hf) =
      (mapInjectiveResolution' R I).extMk (e _ f) (k + 2) rfl (by
        exact mapped_cocycle R A B e e_naturality I k f hf) := by
  let p := positiveRepresentative A I k (I.extMk f (k + 2) rfl hf)
  let RI := mapInjectiveResolution' R I
  let hp := mapped_cocycle R A B e e_naturality I k p.f p.cocycle
  let hf' := mapped_cocycle R A B e e_naturality I k f hf
  change RI.extMk (e _ p.f) (k + 2) rfl hp =
    RI.extMk (e _ f) (k + 2) rfl hf'
  rw [← sub_eq_zero]
  rw [RI.sub_extMk]
  apply (RI.extMk_eq_zero_iff (e _ p.f - e _ f) (k + 2) rfl _ k rfl).mpr
  have hzero : I.extMk (p.f - f) (k + 2) rfl (by simp [p.cocycle, hf]) = 0 := by
    rw [← I.sub_extMk p.f f (k + 2) rfl p.cocycle hf]
    rw [p.extMk_eq]
    simp
  obtain ⟨g, hg⟩ :=
    (I.extMk_eq_zero_iff (p.f - f) (k + 2) rfl _ k rfl).mp hzero
  refine ⟨e _ g, ?_⟩
  change e _ g ≫ R.map (I.cocomplex.d k (k + 1)) = e _ p.f - e _ f
  rw [← e_naturality, hg]
  simp

theorem positiveBackward_extMk {Y : C} (I : InjectiveResolution Y)
    (k : ℕ) (f : B ⟶ (mapInjectiveResolution' R I).cocomplex.X (k + 1))
    (hf : f ≫ (mapInjectiveResolution' R I).cocomplex.d (k + 1) (k + 2) = 0) :
    positiveBackward R A B e e_naturality I k
        ((mapInjectiveResolution' R I).extMk f (k + 2) rfl hf) =
      I.extMk ((e _).symm f) (k + 2) rfl (by
        exact symm_cocycle R A B e e_naturality I k f hf) := by
  let RI := mapInjectiveResolution' R I
  let p := positiveRepresentative B RI k (RI.extMk f (k + 2) rfl hf)
  let hp := symm_cocycle R A B e e_naturality I k p.f p.cocycle
  let hf' := symm_cocycle R A B e e_naturality I k f hf
  change I.extMk ((e _).symm p.f) (k + 2) rfl hp =
    I.extMk ((e _).symm f) (k + 2) rfl hf'
  rw [← sub_eq_zero]
  rw [I.sub_extMk]
  apply (I.extMk_eq_zero_iff ((e _).symm p.f - (e _).symm f)
    (k + 2) rfl _ k rfl).mpr
  have hfRI : f ≫ RI.cocomplex.d (k + 1) (k + 2) = 0 := by
    simpa [RI] using hf
  have hzero : RI.extMk (p.f - f) (k + 2) rfl (by simp [p.cocycle, hfRI]) = 0 := by
    rw [← RI.sub_extMk p.f f (k + 2) rfl p.cocycle hfRI]
    rw [p.extMk_eq]
    simp
  obtain ⟨g, hg⟩ :=
    (RI.extMk_eq_zero_iff (p.f - f) (k + 2) rfl _ k rfl).mp hzero
  refine ⟨(e _).symm g, ?_⟩
  apply (e _).injective
  rw [e_naturality]
  simp only [AddEquiv.apply_symm_apply, map_sub]
  change g ≫ RI.cocomplex.d k (k + 1) = p.f - f
  exact hg

include e_naturality in
theorem positiveForward_naturality {Y Z : C}
    (I : InjectiveResolution Y) (I' : InjectiveResolution Z)
    (g : Y ⟶ Z) (φ : InjectiveResolution.Hom I I' g)
    (k : ℕ) (x : Ext A Y (k + 1)) :
    positiveForward R A B e e_naturality I' k
        (x.comp (Ext.mk₀ g) (add_zero (k + 1))) =
      (positiveForward R A B e e_naturality I k x).comp
        (Ext.mk₀ (R.map g)) (add_zero (k + 1)) := by
  let p := positiveRepresentative A I k x
  rw [← p.extMk_eq]
  rw [I.extMk_comp_mk₀ p.f (k + 2) rfl p.cocycle φ]
  rw [positiveForward_extMk, positiveForward_extMk]
  rw [(mapInjectiveResolution' R I).extMk_comp_mk₀
    (e _ p.f) (k + 2) rfl _ (mapInjectiveResolutionHom R φ)]
  congr 1
  exact e_naturality p.f (φ.hom.f (k + 1))

noncomputable def extAddEquivPositive {Y : C} (I : InjectiveResolution Y) (k : ℕ) :
    Ext A Y (k + 1) ≃+ Ext B (R.obj Y) (k + 1) where
  toFun := positiveForward R A B e e_naturality I k
  invFun := positiveBackward R A B e e_naturality I k
  left_inv x := by
    let p := positiveRepresentative A I k x
    rw [← p.extMk_eq]
    rw [positiveForward_extMk, positiveBackward_extMk]
    simp
  right_inv x := by
    let p := positiveRepresentative B (mapInjectiveResolution' R I) k x
    rw [← p.extMk_eq]
    rw [positiveBackward_extMk, positiveForward_extMk]
    simp
  map_add' x y := by
    let p := positiveRepresentative A I k x
    let q := positiveRepresentative A I k y
    rw [← p.extMk_eq, ← q.extMk_eq]
    rw [I.add_extMk]
    rw [positiveForward_extMk, positiveForward_extMk, positiveForward_extMk]
    simp only [map_add]
    let RI := mapInjectiveResolution' R I
    let hp := mapped_cocycle R A B e e_naturality I k p.f p.cocycle
    let hq := mapped_cocycle R A B e e_naturality I k q.f q.cocycle
    have hpRI : e _ p.f ≫ RI.cocomplex.d (k + 1) (k + 2) = 0 := by
      simpa [RI] using hp
    have hqRI : e _ q.f ≫ RI.cocomplex.d (k + 1) (k + 2) = 0 := by
      simpa [RI] using hq
    let hpq : (e _ p.f + e _ q.f) ≫ RI.cocomplex.d (k + 1) (k + 2) = 0 := by
      simp [hpRI, hqRI]
    change RI.extMk (e _ p.f + e _ q.f) (k + 2) rfl hpq =
      RI.extMk (e _ p.f) (k + 2) rfl hpRI + RI.extMk (e _ q.f) (k + 2) rfl hqRI
    exact (RI.add_extMk (e _ p.f) (e _ q.f) (k + 2) rfl hpRI hqRI).symm

noncomputable def extAddEquiv {Y : C} (I : InjectiveResolution Y) (n : ℕ) :
    Ext A Y n ≃+ Ext B (R.obj Y) n := by
  cases n with
  | zero => exact extAddEquivZero R A B e Y
  | succ k => exact extAddEquivPositive R A B e e_naturality I k

include e_naturality in
theorem extAddEquiv_naturality {Y Z : C}
    (I : InjectiveResolution Y) (I' : InjectiveResolution Z)
    (g : Y ⟶ Z) (φ : InjectiveResolution.Hom I I' g)
    (n : ℕ) (x : Ext A Y n) :
    extAddEquiv R A B e e_naturality I' n
        (x.comp (Ext.mk₀ g) (add_zero n)) =
      (extAddEquiv R A B e e_naturality I n x).comp
        (Ext.mk₀ (R.map g)) (add_zero n) := by
  cases n with
  | zero =>
      exact extAddEquivZero_naturality R A B e e_naturality g x
  | succ k =>
      exact positiveForward_naturality R A B e e_naturality I I' g φ k x

end ExtLift


end Submission.Probe
