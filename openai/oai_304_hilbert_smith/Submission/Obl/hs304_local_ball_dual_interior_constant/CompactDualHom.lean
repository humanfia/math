import Submission.Obl.hs304_local_dual_stalk_costalk_zero.ProperHom
import Submission.Obl.hs304_verdier_core_stability.ClosedSheaves
import Submission.Lib.HS304CompactSourceFunctors.DerivedLinear

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_ball_dual_interior_constant

open CategoryTheory Opposite
open Submission.Lib.HS304SheafWitt
open Submission.Obl.hs304_local_dual_stalk_costalk_zero
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance compactDualDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance compactDualSheafLinear (X : TopCat.{0}) : Linear ℝ (RealSheaf X) := realSheafLinear X
local instance compactDualAmbientLinear (X : TopCat.{0}) : Linear ℝ (Ambient X) := ambientLinear X
local instance compactDualLocalTriangulated {X : TestSpace} (L : LocalCategoryData X) : L.objects.IsTriangulated :=
  L.triangulated
local instance compactDualPushLinear {X Y : TopCat.{0}} (f : X ⟶ Y) : (derivedPush f).Linear ℝ :=
  Submission.Lib.HS304CompactSourceFunctors.derivedPush_linear f
local instance compactDualPushAdditive {X Y : TopCat.{0}} (f : X ⟶ Y) : (derivedPush f).Additive := by
  dsimp [derivedPush]
  infer_instance

local instance compactDualDerivedPushLinear {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (Submission.Lib.HS304DerivedSheaves.derivedPushforward (R := ℝ) f).Linear ℝ :=
  Submission.Lib.HS304CompactSourceFunctors.derivedPush_linear f

/-- An adjunction with a linear right adjoint identifies its actual Hom modules. -/
def adjunctionHomLinearEquiv {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] [Linear ℝ C] [Linear ℝ D]
    {F : C ⥤ D} {G : D ⥤ C} (a : F ⊣ G) [G.Additive] [G.Linear ℝ]
    (A : C) (B : D) : (F.obj A ⟶ B) ≃ₗ[ℝ] (A ⟶ G.obj B) where
  toEquiv := a.homEquiv A B
  map_add' f g := by
    change a.homEquiv A B (f + g) = a.homEquiv A B f + a.homEquiv A B g
    simp only [Adjunction.homEquiv_unit, Functor.map_add, Preadditive.comp_add]
  map_smul' r f := by
    change a.homEquiv A B (r • f) = r • a.homEquiv A B f
    simp only [Adjunction.homEquiv_unit, Functor.map_smul, Linear.comp_smul]

/-- The actual derived inverse image of the real constant complex. -/
def derivedConstantPullbackIso {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (Submission.Lib.HS304DerivedSheaves.derivedPullback (R := ℝ) f).obj
      (realConstantComplex Y) ≅ realConstantComplex X :=
  Submission.Lib.HS304DerivedSheaves.derivedPullbackSingleIso f 0 (realConstant Y) ≪≫
    (DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).mapIso
      (Submission.Obl.hs304_verdier_core_stability.constantPullbackIso f)

variable {j : ℕ} {L : ∀ X : TestSpace, LocalCategoryData X} (M : LocalTheory j L)

/-- Normalization of the point transports through any shift, in the ambient category. -/
def pointDualShiftIso
    (x : TestCategory TestSpace.point.top)
    (ex : x.obj ≅ realConstantComplex TestSpace.point.top)
    (ep : (M.duality TestSpace.point).obj ((coreToLocal (L TestSpace.point)).obj x) ≅
      ((coreToLocal (L TestSpace.point)).obj x)⟦-(2 * (j : ℤ) + 3)⟧)
    (q : ℤ) :
    ((M.duality TestSpace.point).obj
      (((coreToLocal (L TestSpace.point)).obj x)⟦-q⟧)).obj ≅
      (realConstantComplex TestSpace.point.top)⟦q - (2 * (j : ℤ) + 3)⟧ := by
  let P := (coreToLocal (L TestSpace.point)).obj x
  let d : ℤ := 2 * (j : ℤ) + 3
  exact (localInclusion (L TestSpace.point)).mapIso
    (dualShiftObjIso (M.duality TestSpace.point) P (-q) ≪≫
      (shiftFunctor _ (-(-q))).mapIso ep ≪≫
      (shiftFunctorAdd' _ (-d) (-(-q)) (q - d) (by omega)).symm.app P) ≪≫
    ((localInclusion (L TestSpace.point)).commShiftIso (q - d)).app P ≪≫
    (shiftFunctor _ (q - d)).mapIso ex

/-- Proper adjunction and the two bidualities exchange the arguments of
this pairing, with the given literal inverse-image comparison. -/
def properPairingHomLinearEquiv
    (X Y : TestSpace) (f : C(X.top, Y.top)) (hf : IsProperMap f)
    (A B : LocalCategory (L X)) (Q : LocalCategory (L Y))
    (u : (Submission.Lib.HS304DerivedSheaves.derivedPullback (R := ℝ)
      (TopCat.ofHom f)).obj Q.obj ≅ A.obj) :
    (B.obj ⟶ ((M.duality X).obj A).obj) ≃ₗ[ℝ]
      ((derivedPush (TopCat.ofHom f)).obj B.obj ⟶ ((M.duality Y).obj Q).obj) := by
  let DX := M.duality X
  let DY := M.duality Y
  let S := derivedPush (TopCat.ofHom f)
  exact (localHomAmbientLinearEquiv B (DX.obj A)).symm
    |>.trans (dualHomLinearEquiv ℝ DX (M.linear X) B (DX.obj A))
    |>.trans (Linear.homCongr ℝ (DX.eta A).symm (Iso.refl _))
    |>.trans (localHomAmbientLinearEquiv A (DX.obj B))
    |>.trans (Linear.homCongr ℝ u.symm (Iso.refl _))
    |>.trans (adjunctionHomLinearEquiv
      (Submission.Lib.HS304DerivedSheaves.derivedPullbackPushforwardAdjunction (R := ℝ)
        (TopCat.ofHom f)) Q.obj (DX.obj B).obj)
    |>.trans (Linear.homCongr ℝ ((localInclusion (L Y)).mapIso (DY.eta Q)) (Iso.refl _))
    |>.trans (properDualHomLinearEquiv M X Y f hf (DX.obj B) (DY.obj Q))
    |>.trans (Linear.homCongr ℝ
      (S.mapIso ((localInclusion (L X)).mapIso (DX.eta B))).symm (Iso.refl _))

/-- Duality and proper adjunction express maps into the dual of a constant
object as compact-support Hom groups at the normalized point. -/
def compactDualHomLinearEquiv
    (x : TestCategory TestSpace.point.top)
    (ex : x.obj ≅ realConstantComplex TestSpace.point.top)
    (ep : (M.duality TestSpace.point).obj ((coreToLocal (L TestSpace.point)).obj x) ≅
      ((coreToLocal (L TestSpace.point)).obj x)⟦-(2 * (j : ℤ) + 3)⟧)
    (X : TestSpace) (f : C(X.top, TestSpace.point.top)) (hf : IsProperMap f)
    (A B : LocalCategory (L X)) (eA : A.obj ≅ realConstantComplex X.top)
    (q : ℤ) :
    (B.obj ⟶ ((M.duality X).obj A).obj⟦q⟧) ≃ₗ[ℝ]
      ((derivedPush (TopCat.ofHom f)).obj B.obj ⟶
        (realConstantComplex TestSpace.point.top)⟦q - (2 * (j : ℤ) + 3)⟧) := by
  let P := (coreToLocal (L TestSpace.point)).obj x
  let Q := P⟦-q⟧
  let DX := M.duality X
  let DP := M.duality TestSpace.point
  let R := Submission.Lib.HS304DerivedSheaves.derivedPullback (R := ℝ) (TopCat.ofHom f)
  let S := derivedPush (TopCat.ofHom f)
  let u : R.obj Q.obj ≅ (A⟦-q⟧).obj :=
    R.mapIso (((localInclusion (L TestSpace.point)).commShiftIso (-q)).app P ≪≫
      (shiftFunctor _ (-q)).mapIso ex) ≪≫
    (R.commShiftIso (-q)).app (realConstantComplex TestSpace.point.top) ≪≫
    (shiftFunctor _ (-q)).mapIso (derivedConstantPullbackIso (TopCat.ofHom f) ≪≫ eA.symm) ≪≫
    (((localInclusion (L X)).commShiftIso (-q)).app A).symm
  let v : (DX.obj (A⟦-q⟧)).obj ≅ (DX.obj A).obj⟦q⟧ :=
    (localInclusion (L X)).mapIso (dualShiftObjIso DX A (-q)) ≪≫
      ((localInclusion (L X)).commShiftIso (-(-q))).app (DX.obj A) ≪≫
      (eqToIso (congrArg (fun t : ℤ => (DX.obj A).obj⟦t⟧) (neg_neg q)))
  exact (Linear.homCongr ℝ (Iso.refl _) v.symm)
    |>.trans (properPairingHomLinearEquiv M X TestSpace.point f hf (A⟦-q⟧) B Q u)
    |>.trans (Linear.homCongr ℝ (Iso.refl _) (pointDualShiftIso M x ex ep q))

/-- Proper Hom reversal is natural in the source-side object. -/
theorem properDualHomLinearEquiv_naturality
    (X Y : TestSpace) (f : C(X.top, Y.top)) (hf : IsProperMap f)
    (A A' : LocalCategory (L X)) (B : LocalCategory (L Y))
    (a : A ⟶ A')
    (b : ((M.duality Y).obj B).obj ⟶ (derivedPush (TopCat.ofHom f)).obj A.obj) :
    properDualHomLinearEquiv M X Y f hf A' B
      (b ≫ (derivedPush (TopCat.ofHom f)).map a.hom) =
      (derivedPush (TopCat.ofHom f)).map ((M.duality X).map a).hom ≫
        properDualHomLinearEquiv M X Y f hf A B b := by
  dsimp [properDualHomLinearEquiv, Linear.homCongr,
    localHomAmbientLinearEquiv, localHomAmbientEquiv,
    dualHomLinearEquiv, dualHomEquiv]
  simp only [Category.id_comp, Category.comp_id, Category.assoc]
  let P := M.proper X Y f hf
  let u := M.properUnderlying X Y f hf
  have hu := u.inv.naturality a
  change (derivedPush (TopCat.ofHom f)).map a.hom ≫ u.inv.app A' =
    u.inv.app A ≫ (P.functor.map a).hom at hu
  rw [show (derivedPush (TopCat.ofHom f)).map a.hom ≫
      (M.properUnderlying X Y f hf).inv.app A' =
      (M.properUnderlying X Y f hf).inv.app A ≫ (P.functor.map a).hom from hu]
  have hb : ObjectProperty.homMk
      (b ≫ u.inv.app A ≫ (P.functor.map a).hom) =
      (ObjectProperty.homMk (b ≫ u.inv.app A) : (M.duality Y).obj B ⟶ P.functor.obj A) ≫
        P.functor.map a := by
    apply ObjectProperty.hom_ext
    exact (Category.assoc _ _ _).symm
  rw [hb]
  change u.inv.app ((M.duality X).obj A') ≫
      (P.compare A').hom.hom ≫
      ((M.duality Y).map
        ((ObjectProperty.homMk (b ≫ u.inv.app A)) ≫ P.functor.map a)).hom ≫
      ((M.duality Y).eta B).inv.hom = _
  rw [Duality.map_comp]
  simp only [ObjectProperty.FullSubcategory.comp_hom, Category.assoc]
  have hc := congrArg (fun k => k.hom) (P.toDualityFunctor.naturality a)
  simp only [ObjectProperty.FullSubcategory.comp_hom] at hc
  have hd := u.inv.naturality ((M.duality X).map a)
  change (derivedPush (TopCat.ofHom f)).map ((M.duality X).map a).hom ≫
    u.inv.app ((M.duality X).obj A) =
      u.inv.app ((M.duality X).obj A') ≫ (P.functor.map ((M.duality X).map a)).hom at hd
  calc
    _ = u.inv.app ((M.duality X).obj A') ≫
        (P.functor.map ((M.duality X).map a)).hom ≫ (P.compare A).hom.hom ≫
        ((M.duality Y).map (ObjectProperty.homMk (b ≫ u.inv.app A))).hom ≫
        ((M.duality Y).eta B).inv.hom := by
      rw [← Category.assoc (P.compare A').hom.hom]
      rw [← hc]
      simp only [Category.assoc]
    _ = _ := by
      rw [← Category.assoc (u.inv.app ((M.duality X).obj A'))]
      rw [← hd]
      simp only [Category.assoc]
      rfl

/-- The proper pairing correspondence respects precomposition with local morphisms. -/
theorem properPairingHomLinearEquiv_naturality
    (X Y : TestSpace) (f : C(X.top, Y.top)) (hf : IsProperMap f)
    (A B C : LocalCategory (L X)) (Q : LocalCategory (L Y))
    (u : (Submission.Lib.HS304DerivedSheaves.derivedPullback (R := ℝ)
      (TopCat.ofHom f)).obj Q.obj ≅ A.obj)
    (a : B ⟶ C) (b : C.obj ⟶ ((M.duality X).obj A).obj) :
    properPairingHomLinearEquiv M X Y f hf A B Q u (a.hom ≫ b) =
      (derivedPush (TopCat.ofHom f)).map a.hom ≫
        properPairingHomLinearEquiv M X Y f hf A C Q u b := by
  let DX := M.duality X
  let DY := M.duality Y
  let S := derivedPush (TopCat.ofHom f)
  let adj := Submission.Lib.HS304DerivedSheaves.derivedPullbackPushforwardAdjunction
    (R := ℝ) (TopCat.ofHom f)
  let g (Z : LocalCategory (L X)) (h : Z.obj ⟶ (DX.obj A).obj) :
      A.obj ⟶ (DX.obj Z).obj :=
    (DX.eta A).hom.hom ≫ (DX.map (ObjectProperty.homMk h)).hom
  have hg : g B (a.hom ≫ b) = g C b ≫ (DX.map a).hom := by
    change (DX.eta A).hom.hom ≫
      (DX.map (a ≫ ObjectProperty.homMk b)).hom = _
    rw [Duality.map_comp]
    simp only [g, ObjectProperty.FullSubcategory.comp_hom, Category.assoc]
  let k (Z : LocalCategory (L X)) (h : Z.obj ⟶ (DX.obj A).obj) :
      (DY.obj (DY.obj Q)).obj ⟶ S.obj (DX.obj Z).obj :=
    (DY.eta Q).inv.hom ≫ adj.unit.app Q.obj ≫ S.map (u.hom ≫ g Z h)
  have hk : k B (a.hom ≫ b) = k C b ≫ S.map (DX.map a).hom := by
    dsimp only [k]
    rw [hg, ← Category.assoc u.hom, Functor.map_comp]
    simp only [Category.assoc]
  have hη : (DX.eta B).hom.hom ≫ (DX.map (DX.map a)).hom =
      a.hom ≫ (DX.eta C).hom.hom := by
    exact congrArg (fun h => h.hom) (DX.bidual.hom.naturality a).symm
  simp only [properPairingHomLinearEquiv, LinearEquiv.trans_apply,
    Linear.homCongr_apply, Iso.refl_hom, Category.comp_id]
  change S.map (DX.eta B).hom.hom ≫
    properDualHomLinearEquiv M X Y f hf (DX.obj B) (DY.obj Q) (k B (a.hom ≫ b)) =
      S.map a.hom ≫ S.map (DX.eta C).hom.hom ≫
        properDualHomLinearEquiv M X Y f hf (DX.obj C) (DY.obj Q) (k C b)
  rw [hk, properDualHomLinearEquiv_naturality]
  rw [← Category.assoc, ← Functor.map_comp, hη, Functor.map_comp]
  simp only [Category.assoc]


/-- Point normalization preserves the naturality of the compact-support
pairing in the test object. -/
theorem compactDualHomLinearEquiv_naturality
    (x : TestCategory TestSpace.point.top)
    (ex : x.obj ≅ realConstantComplex TestSpace.point.top)
    (ep : (M.duality TestSpace.point).obj ((coreToLocal (L TestSpace.point)).obj x) ≅
      ((coreToLocal (L TestSpace.point)).obj x)⟦-(2 * (j : ℤ) + 3)⟧)
    (X : TestSpace) (f : C(X.top, TestSpace.point.top)) (hf : IsProperMap f)
    (A B C : LocalCategory (L X)) (eA : A.obj ≅ realConstantComplex X.top)
    (q : ℤ) (a : B ⟶ C) (b : C.obj ⟶ ((M.duality X).obj A).obj⟦q⟧) :
    compactDualHomLinearEquiv M x ex ep X f hf A B eA q (a.hom ≫ b) =
      (derivedPush (TopCat.ofHom f)).map a.hom ≫
        compactDualHomLinearEquiv M x ex ep X f hf A C eA q b := by
  simp only [compactDualHomLinearEquiv, LinearEquiv.trans_apply,
    Linear.homCongr_apply, Iso.refl_inv,
    Category.id_comp, Category.assoc]
  rw [properPairingHomLinearEquiv_naturality]
  simp only [Category.assoc]

end
end Submission.Obl.hs304_local_ball_dual_interior_constant
