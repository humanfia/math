import Submission.Obl.hs304_ball_dual_basis_sections.FreeSections
import Submission.Obl.hs304_ball_dual_basis_sections.DualSections
import Submission.Obl.hs304_ball_dual_basis_sections.BasisConstants
import Submission.Obl.hs304_ball_dual_basis_sections.PointLine

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_ball_dual_basis_sections

open CategoryTheory Opposite
open Submission.Lib.HS304SheafWitt

noncomputable section

local instance assemblyDerivedChoice (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance assemblySheafLinear (X : TopCat.{0}) :
    Linear ℝ (RealSheaf X) := realSheafLinear X
local instance assemblyAmbientLinear (X : TopCat.{0}) :
    Linear ℝ (Ambient X) := ambientLinear X
local instance assemblyLocalTriangulated {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated
local instance assemblyOrdinaryPushAdditive {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) f).Additive where
  map_add := by intros; rfl
local instance assemblyPushShift {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (derivedPush f).CommShift ℤ := by dsimp [derivedPush]; infer_instance
local instance assemblyBallCompact (n : ℕ) : CompactSpace (TestSpace.closedBall n).top := by
  change CompactSpace ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
  infer_instance
local instance assemblyPointT2 : T2Space TestSpace.point.top := by
  change T2Space ↥({0} : Set (EuclideanSpace ℝ (Fin 1)))
  infer_instance

/-- The specified proper map to the specified point. -/
def ballToPoint (n : ℕ) : C((TestSpace.closedBall n).top, TestSpace.point.top) :=
  ⟨fun _ => ⟨0, Set.mem_singleton 0⟩, continuous_const⟩

/-- The canonical derived diagram from the frozen statement. -/
def basisTests (n : ℕ) : (smallBallProperty n).FullSubcategory ⥤
    Ambient (TestSpace.closedBall n).top :=
  ObjectProperty.ι (smallBallProperty n) ⋙ freeOpenSheaf (TestSpace.closedBall n).top ⋙
    DerivedCategory.Plus.singleFunctor (RealSheaf (TestSpace.closedBall n).top) 0

/-- Shifting the entire compact-support diagram makes its value the
normalized point dual, because n+q=d. -/
def shiftedCompactDiagramIso {I : Type} [Category I] {X : TopCat.{0}}
    (f : X ⟶ TestSpace.point.top) (J : I ⥤ Ambient X) (n q d : ℤ) (h : n + q = d)
    (eC : J ⋙ derivedPush f ≅ (Functor.const I).obj
      ((realConstantComplex TestSpace.point.top)⟦-n⟧)) :
    (J ⋙ shiftFunctor (Ambient X) (-q)) ⋙ derivedPush f ≅
      (Functor.const I).obj ((realConstantComplex TestSpace.point.top)⟦-d⟧) :=
  Functor.isoWhiskerLeft J ((derivedPush f).commShiftIso (-q)) ≪≫
    Functor.isoWhiskerRight eC (shiftFunctor (Ambient TestSpace.point.top) (-q)) ≪≫
    Functor.constComp I ((realConstantComplex TestSpace.point.top)⟦-n⟧)
      (shiftFunctor (Ambient TestSpace.point.top) (-q)) ≪≫
    (Functor.const I).mapIso
      ((shiftFunctorAdd' (Ambient TestSpace.point.top) (-n) (-q) (-d) (by omega)).symm.app
        (realConstantComplex TestSpace.point.top))

/-- The categorical assembly, stated with names for the frozen basis and
test diagram. -/
theorem basisSections (j : ℕ) (L : ∀ X : TestSpace, LocalCategoryData X)
    [∀ X : TestSpace, (L X).objects.IsTriangulated] (M : LocalTheory j L)
    (x : TestCategory TestSpace.point.top)
    (ex : (testInclusion TestSpace.point.top).obj x ≅ realConstantComplex TestSpace.point.top)
    (ep : (M.duality TestSpace.point).obj ((coreToLocal (L TestSpace.point)).obj x) ≅
      ((coreToLocal (L TestSpace.point)).obj x)⟦-(2 * (j : ℤ) + 3)⟧)
    (n : ℕ) (v : TestCategory (TestSpace.closedBall n).top)
    (ev : (testInclusion (TestSpace.closedBall n).top).obj v ≅
      realConstantComplex (TestSpace.closedBall n).top)
    (hc : ∀ r : ℤ, r ≠ (2 * (j : ℤ) + 3) - (n : ℤ) → CategoryTheory.Limits.IsZero
      (cohomologySheaf (TestSpace.closedBall n).top
        ((M.duality (TestSpace.closedBall n)).obj
          ((coreToLocal (L (TestSpace.closedBall n))).obj v)).obj r))
    (ht : ∀ V : (smallBallProperty n).FullSubcategory,
      testObjects (TestSpace.closedBall n).top ((basisTests n).obj V))
    (eC : basisTests n ⋙ derivedPush (TopCat.ofHom (ballToPoint n)) ≅
      (Functor.const (smallBallProperty n).FullSubcategory).obj
        ((realConstantComplex TestSpace.point.top)⟦-(n : ℤ)⟧)) :
    Nonempty ((ObjectProperty.ι (smallBallProperty n)).op ⋙
      (cohomologySheaf (TestSpace.closedBall n).top
        ((M.duality (TestSpace.closedBall n)).obj
          ((coreToLocal (L (TestSpace.closedBall n))).obj v)).obj
            ((2 * (j : ℤ) + 3) - (n : ℤ))).obj ≅
      (ObjectProperty.ι (smallBallProperty n)).op ⋙
        (realConstant (TestSpace.closedBall n).top).obj) := by
  let X := TestSpace.closedBall n
  let d : ℤ := 2 * (j : ℤ) + 3
  let q : ℤ := d - (n : ℤ)
  let A := (coreToLocal (L X)).obj v
  let B := (coreToLocal (L TestSpace.point)).obj x
  let D := (M.duality X).obj A
  let H := cohomologySheaf X.top D.obj q
  let a := ballToPoint n
  have ha : IsProperMap a := a.continuous.isProperMap
  let K₀ : (smallBallProperty n).FullSubcategory ⥤ LocalCategory (L X) :=
    (L X).objects.lift (basisTests n)
      (fun U => (L X).containsTest _ (ht U))
  let K := K₀ ⋙ shiftFunctor (LocalCategory (L X)) (-q)
  let eA : A.obj ≅
      (Submission.Lib.HS304DerivedSheaves.derivedPullback (R := ℝ) (TopCat.ofHom a)).obj
        B.obj :=
    ev ≪≫ (derivedConstantPullbackIso (TopCat.ofHom a)).symm ≪≫
      (Submission.Lib.HS304DerivedSheaves.derivedPullback (R := ℝ)
        (TopCat.ofHom a)).mapIso ex.symm
  let T := (realConstantComplex TestSpace.point.top)⟦-d⟧
  let eD : ((M.duality TestSpace.point).obj B).obj ≅ T :=
    (localInclusion (L TestSpace.point)).mapIso ep ≪≫
      ((localInclusion (L TestSpace.point)).commShiftIso (-d)).app B ≪≫
      (shiftFunctor (Ambient TestSpace.point.top) (-d)).mapIso ex
  let eKI : K ⋙ localInclusion (L X) ≅
      basisTests n ⋙ shiftFunctor (Ambient X.top) (-q) :=
    Functor.isoWhiskerLeft K₀ ((localInclusion (L X)).commShiftIso (-q))
  let eK : (K ⋙ localInclusion (L X)) ⋙ derivedPush (TopCat.ofHom a) ≅
      (Functor.const (smallBallProperty n).FullSubcategory).obj T :=
    Functor.isoWhiskerRight eKI (derivedPush (TopCat.ofHom a)) ≪≫
      shiftedCompactDiagramIso (TopCat.ofHom a) (basisTests n) (n : ℤ) q d
        (by dsimp [q]; omega) eC
  let e₁ : ((ObjectProperty.ι (smallBallProperty n)).op ⋙ H.obj) ⋙
      ModuleCat.uliftFunctor.{1,0} ℝ ≅
      (K ⋙ localInclusion (L X)).op ⋙ (linearYoneda ℝ (Ambient X.top)).obj D.obj :=
    Functor.isoWhiskerLeft (ObjectProperty.ι (smallBallProperty n)).op
      (concentratedSectionsIso X.top D.obj q hc) ≪≫
      Functor.isoWhiskerRight (Functor.opComp (ObjectProperty.ι (smallBallProperty n))
        ((freeOpenSheaf X.top ⋙ DerivedCategory.Plus.singleFunctor (RealSheaf X.top) 0) ⋙
          shiftFunctor (Ambient X.top) (-q))).symm
        ((linearYoneda ℝ (Ambient X.top)).obj D.obj) ≪≫
      Functor.isoWhiskerRight (NatIso.op eKI) ((linearYoneda ℝ (Ambient X.top)).obj D.obj)
  let e₂ : (K ⋙ localInclusion (L X)).op ⋙
      (linearYoneda ℝ (Ambient X.top)).obj D.obj ≅
      ((K ⋙ localInclusion (L X)) ⋙ derivedPush (TopCat.ofHom a)).op ⋙
        (linearYoneda ℝ (Ambient TestSpace.point.top)).obj T :=
    Functor.isoWhiskerRight (Functor.opComp K (localInclusion (L X)))
        ((linearYoneda ℝ (Ambient X.top)).obj D.obj) ≪≫
      Functor.isoWhiskerLeft K.op (properAmbientPairingIso M X TestSpace.point a ha A B eA) ≪≫
      Functor.isoWhiskerRight
        (Functor.opComp K (localInclusion (L X) ⋙ derivedPush (TopCat.ofHom a))).symm
        ((linearYoneda ℝ (Ambient TestSpace.point.top)).obj ((M.duality TestSpace.point).obj B).obj) ≪≫
      Functor.isoWhiskerLeft ((K ⋙ localInclusion (L X)) ⋙ derivedPush (TopCat.ofHom a)).op
        ((linearYoneda ℝ (Ambient TestSpace.point.top)).mapIso eD)
  let e₃ : ((K ⋙ localInclusion (L X)) ⋙ derivedPush (TopCat.ofHom a)).op ⋙
      (linearYoneda ℝ (Ambient TestSpace.point.top)).obj T ≅
      (Functor.const ((smallBallProperty n).FullSubcategory)ᵒᵖ).obj
        ((ModuleCat.uliftFunctor.{1,0} ℝ).obj (ModuleCat.of ℝ ℝ)) :=
    Functor.isoWhiskerRight (NatIso.op eK.symm) _ ≪≫ constantYonedaIso T ≪≫
      (Functor.const _).mapIso (shiftedPointEndIso d)
  let e₄ := Functor.isoWhiskerRight (basisConstantSectionsIso n)
    (ModuleCat.uliftFunctor.{1,0} ℝ) ≪≫
      Functor.constComp ((smallBallProperty n).FullSubcategory)ᵒᵖ (ModuleCat.of ℝ ℝ)
        (ModuleCat.uliftFunctor.{1,0} ℝ)
  exact ⟨((ModuleCat.fullyFaithfulUliftFunctor ℝ).whiskeringRight _).preimageIso
    (e₁ ≪≫ e₂ ≪≫ e₃ ≪≫ e₄.symm)⟩

end

end Submission.Obl.hs304_ball_dual_basis_sections
