import Submission.Lib.HS304SphereWittInputs
import Submission.Obl.hs304_semialgebraic_finite_signature.MiddleFunctor
import Mathlib.CategoryTheory.Limits.Connected
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Topology.Sheaves.Sheafify

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_semialgebraic_finite_signature

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Submission.Lib.HS304SheafWitt

noncomputable section

local instance stalksDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance stalksTestTriangulated (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X

/-- The actual module-valued stalk functor on real sheaves. -/
def realStalkFunctor (X : TopCat.{0}) (x : X) : RealSheaf X ⥤ ModuleCat.{0} ℝ :=
  TopCat.Sheaf.forget (ModuleCat.{0} ℝ) X ⋙
    TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℝ) x

/-- The actual degree-zero cohomology stalk of the ambient derived sheaf. -/
def middleStalkFunctor (X : TopCat.{0}) (x : X) : TestCategory X ⥤ ModuleCat.{0} ℝ :=
  (testInclusion X ⋙ DerivedCategory.Plus.homologyFunctor (RealSheaf X) 0) ⋙
    realStalkFunctor X x

local instance (X : TopCat.{0}) (x : X) : (realStalkFunctor X x).PreservesZeroMorphisms :=
  inferInstanceAs ((TopCat.Sheaf.forget (ModuleCat.{0} ℝ) X ⋙
    TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℝ) x).PreservesZeroMorphisms)

local instance (X : TopCat.{0}) (x : X) : (realStalkFunctor X x).PreservesHomology :=
  inferInstanceAs ((TopCat.Sheaf.forget (ModuleCat.{0} ℝ) X ⋙
    TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℝ) x).PreservesHomology)

local instance (X : TopCat.{0}) (x : X) : (middleStalkFunctor X x).PreservesZeroMorphisms :=
  inferInstanceAs (((testInclusion X ⋙ DerivedCategory.Plus.homologyFunctor (RealSheaf X) 0) ⋙
    realStalkFunctor X x).PreservesZeroMorphisms)

theorem middleStalkFunctor_homological (X : TopCat.{0}) (x : X) :
    (middleStalkFunctor X x).IsHomological where
  exact T hT := by
    have he := (testInclusion X ⋙ DerivedCategory.Plus.homologyFunctor (RealSheaf X) 0).map_distinguished_exact T hT
    exact he.map (realStalkFunctor X x)

/-- The stalk of a constant presheaf is its coefficient module. -/
def constantPresheafStalkIso (X : TopCat.{0}) (x : X) :
    (TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℝ) x).obj
      ((Functor.const (Opens X)ᵒᵖ).obj (ModuleCat.of ℝ ℝ)) ≅ ModuleCat.of ℝ ℝ := by
  change colimit ((Functor.const (OpenNhds x)ᵒᵖ).obj (ModuleCat.of ℝ ℝ)) ≅ _
  exact (colimit.isColimit _).coconePointUniqueUpToIso
    (isColimitConstCocone (OpenNhds x)ᵒᵖ (ModuleCat.of ℝ ℝ))

/-- Sheafification does not change stalks, so the actual real constant
sheaf has a one-dimensional stalk. -/
def realConstantStalkIso (X : TopCat.{0}) (x : X) :
    (realStalkFunctor X x).obj (realConstant X) ≅ ModuleCat.of ℝ ℝ := by
  let F := (Functor.const (Opens X)ᵒᵖ).obj (ModuleCat.of ℝ ℝ)
  let S := TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℝ) x
  letI := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x (ModuleCat.{0} ℝ) F
  exact (asIso (S.map (CategoryTheory.toSheafify (Opens.grothendieckTopology X) F))).symm ≪≫
    constantPresheafStalkIso X x

def constantComplexMiddleIso (X : TopCat.{0}) :
    (DerivedCategory.Plus.homologyFunctor (RealSheaf X) 0).obj
      (realConstantComplex X) ≅ realConstant X :=
  (DerivedCategory.singleFunctorCompHomologyFunctorIso (RealSheaf X) 0).app (realConstant X)

/-- The orientation object in Geometry is the actual constant line, hence
its actual middle stalk is a line at every point. -/
def orientationMiddleStalkIso {j : ℕ} (T : Geometry j)
    (x : (TestSpace.sphere (2 * j + 3)).top) :
    (middleStalkFunctor (TestSpace.sphere (2 * j + 3)).top x).obj T.orientation.obj ≅
      ModuleCat.of ℝ ℝ :=
  (realStalkFunctor _ x).mapIso
    ((DerivedCategory.Plus.homologyFunctor (RealSheaf _) 0).mapIso T.orientationIso ≪≫
      constantComplexMiddleIso _) ≪≫ realConstantStalkIso _ x

theorem orientation_middle_finrank {j : ℕ} (T : Geometry j)
    (x : (TestSpace.sphere (2 * j + 3)).top) :
    Module.finrank ℝ
      ((middleStalkFunctor (TestSpace.sphere (2 * j + 3)).top x).obj T.orientation.obj) = 1 := by
  rw [(orientationMiddleStalkIso T x).toLinearEquiv.finrank_eq]
  exact Module.finrank_self ℝ

end

end Submission.Obl.hs304_semialgebraic_finite_signature
