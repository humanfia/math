import Submission.Obl.hs304_ball_dual_basis_sections.HomComparisons
import Submission.Obl.hs304_verdier_core_stability.ClosedSheaves

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_ball_dual_basis_sections

open CategoryTheory Opposite
open Submission.Lib.HS304SheafWitt

noncomputable section

local instance dualSectionsDerivedChoice (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance dualSectionsSheafLinear (X : TopCat.{0}) :
    Linear ℝ (RealSheaf X) := realSheafLinear X
local instance dualSectionsAmbientLinear (X : TopCat.{0}) :
    Linear ℝ (Ambient X) := ambientLinear X
local instance dualSectionsTriangulated {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated
local instance dualSectionsPushLinear {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (derivedPush f).Linear ℝ :=
  Submission.Lib.HS304CompactSourceFunctors.derivedPush_linear f
local instance dualSectionsOrdinaryPushAdditive {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) f).Additive where
  map_add := by intros; rfl
local instance dualSectionsPushAdditive {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (derivedPush f).Additive := by dsimp [derivedPush]; infer_instance

variable {j : ℕ} {L : ∀ X : TestSpace, LocalCategoryData X} (M : LocalTheory j L)

/-- Proper duality and the actual inverse-image adjunction identify entire
linear Hom presheaves. One fixed proper comparison serves every test. -/
def properPairingIso (X Y : TestSpace) (f : C(X.top, Y.top)) (hf : IsProperMap f)
    (A : LocalCategory (L X)) (B : LocalCategory (L Y))
    (eA : A.obj ≅
      (Submission.Lib.HS304DerivedSheaves.derivedPullback (R := ℝ) (TopCat.ofHom f)).obj
        B.obj) :
    (linearYoneda ℝ (LocalCategory (L X))).obj ((M.duality X).obj A) ≅
      (M.proper X Y f hf).functor.op ⋙
        (linearYoneda ℝ (LocalCategory (L Y))).obj ((M.duality Y).obj B) := by
  let DX := M.duality X
  let DY := M.duality Y
  let F := M.proper X Y f hf
  let IX := localInclusion (L X)
  let IY := localInclusion (L Y)
  let P := derivedPush (TopCat.ofHom f)
  let CY := (linearCoyoneda ℝ (Ambient Y.top)).obj (op B.obj)
  let adj : Submission.Lib.HS304DerivedSheaves.derivedPullback
      (R := ℝ) (TopCat.ofHom f) ⊣ P :=
    Submission.Lib.HS304DerivedSheaves.derivedPullbackPushforwardAdjunction
      (R := ℝ) (TopCat.ofHom f)
  calc
    (linearYoneda ℝ (LocalCategory (L X))).obj (DX.obj A)
        ≅ DX.functor ⋙ (linearCoyoneda ℝ (LocalCategory (L X))).obj (op A) :=
      pairingIso DX (M.linear X) A
    _ ≅ (DX.functor ⋙ IX) ⋙
        (linearCoyoneda ℝ (Ambient X.top)).obj (op A.obj) :=
      Functor.isoWhiskerLeft DX.functor (localCoyonedaIso (L X) A)
    _ ≅ (DX.functor ⋙ IX) ⋙
        (linearCoyoneda ℝ (Ambient X.top)).obj
          (op ((Submission.Lib.HS304DerivedSheaves.derivedPullback
            (R := ℝ) (TopCat.ofHom f)).obj B.obj)) :=
      Functor.isoWhiskerLeft _ ((linearCoyoneda ℝ (Ambient X.top)).mapIso eA.symm.op)
    _ ≅ ((DX.functor ⋙ IX) ⋙ P) ⋙ CY :=
      Functor.isoWhiskerLeft _ (adjunctionCoyonedaIso adj B.obj)
    _ ≅ ((DX.functor ⋙ F.functor) ⋙ IY) ⋙ CY :=
      Functor.isoWhiskerRight
        (Functor.isoWhiskerLeft DX.functor (M.properUnderlying X Y f hf).symm) CY
    _ ≅ (F.functor.op ⋙ DY.functor) ⋙ IY ⋙ CY :=
      Functor.isoWhiskerRight F.toDualityFunctor.comparison (IY ⋙ CY)
    _ ≅ F.functor.op ⋙ DY.functor ⋙
        (linearCoyoneda ℝ (LocalCategory (L Y))).obj (op B) :=
      Functor.isoWhiskerLeft (F.functor.op ⋙ DY.functor)
        (localCoyonedaIso (L Y) B).symm
    _ ≅ F.functor.op ⋙
        (linearYoneda ℝ (LocalCategory (L Y))).obj (DY.obj B) :=
      Functor.isoWhiskerLeft F.functor.op (pairingIso DY (M.linear Y) B).symm

/-- Forgetting local subcategories gives the corresponding comparison for
actual ambient Hom modules. -/
def properAmbientPairingIso (X Y : TestSpace) (f : C(X.top, Y.top)) (hf : IsProperMap f)
    (A : LocalCategory (L X)) (B : LocalCategory (L Y))
    (eA : A.obj ≅
      (Submission.Lib.HS304DerivedSheaves.derivedPullback (R := ℝ) (TopCat.ofHom f)).obj
        B.obj) :
    (localInclusion (L X)).op ⋙
        (linearYoneda ℝ (Ambient X.top)).obj ((M.duality X).obj A).obj ≅
      (localInclusion (L X) ⋙ derivedPush (TopCat.ofHom f)).op ⋙
        (linearYoneda ℝ (Ambient Y.top)).obj ((M.duality Y).obj B).obj := by
  let u : ((M.proper X Y f hf).functor ⋙ localInclusion (L Y)).op ≅
      (localInclusion (L X) ⋙ derivedPush (TopCat.ofHom f)).op :=
    NatIso.op (M.properUnderlying X Y f hf).symm
  exact (localYonedaIso (L X) ((M.duality X).obj A)).symm ≪≫
    properPairingIso M X Y f hf A B eA ≪≫
    Functor.isoWhiskerLeft (M.proper X Y f hf).functor.op
      (localYonedaIso (L Y) ((M.duality Y).obj B)) ≪≫
    Functor.isoWhiskerRight u
      ((linearYoneda ℝ (Ambient Y.top)).obj ((M.duality Y).obj B).obj)

/-- Pullback of the actual constant complex is the actual constant complex. -/
def derivedConstantPullbackIso {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (Submission.Lib.HS304DerivedSheaves.derivedPullback (R := ℝ) f).obj
      (realConstantComplex Y) ≅ realConstantComplex X :=
  Submission.Lib.HS304DerivedSheaves.derivedPullbackSingleIso f 0 (realConstant Y) ≪≫
    (DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).mapIso
      (Submission.Obl.hs304_verdier_core_stability.constantPullbackIso f)

/-- A constant diagram represents the constant diagram of Hom modules. -/
def constantYonedaIso {I : Type} [Category I] {X : TopCat.{0}} (T : Ambient X) :
    ((Functor.const I).obj T).op ⋙ (linearYoneda ℝ (Ambient X)).obj T ≅
      (Functor.const Iᵒᵖ).obj (ModuleCat.of ℝ (T ⟶ T)) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro U V f
    ext g
    exact Category.id_comp g)

end

end Submission.Obl.hs304_ball_dual_basis_sections
