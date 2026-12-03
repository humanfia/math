-- Adapted from this LOT tree, o239 `hs304_native_orbit_generator_isometry`,
-- session x0976, commit 4c56fded (branch x1000 at 207751e7),
-- Submission/Obl/hs304_native_orbit_generator_isometry/RestrictedLine.lean.
-- Only the namespace was renamed into this obligation's namespace.
import Submission.Obl.hs304_orbit_generator_eq_punctured_deck.SquareLine
import Submission.Obl.hs304_verdier_sphere_line.ConstantRestriction

/-! The restriction of the given sphere orientation to an actual chart.
The constant-line comparison retains the supplied underlying maps. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_orbit_generator_eq_punctured_deck

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Submission.Lib.HS304SheafWitt
open Submission.Obl.hs304_local_orientation_underlying_normalization

noncomputable section

local instance restrictedLineDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance restrictedLineCoreTriangulated (X : TopCat.{0}) : (testObjects X).IsTriangulated := testObjects_triangulated X
local instance restrictedLineLocalTriangulated {X : TestSpace} (L : LocalCategoryData X) : L.objects.IsTriangulated :=
  L.triangulated

variable {j : ℕ} (T : Geometry j)

/-- The given orientation restricted through the specified local inclusion
and open restriction. -/
def openOrientation (U : Opens (EuclideanSpace ℝ (Fin (2 * j + 3))))
    (i : C((TestSpace.euclideanOpen (2 * j + 3) U).top,
      (TestSpace.sphere (2 * j + 3)).top)) (hi : Topology.IsOpenEmbedding i) :
    (T.localTheory.duality (TestSpace.euclideanOpen (2 * j + 3) U)).Form :=
  (T.localTheory.restrict _ _ i hi).toDualityFunctor.mapForm
    ((T.inclusionDuality _).toDualityFunctor.mapForm T.orientation)

/-- The underlying restricted sphere line is the actual real constant
complex, using the exact fixed inclusion and restriction comparisons. -/
def openOrientationConstantIso (U : Opens (EuclideanSpace ℝ (Fin (2 * j + 3))))
    (i : C((TestSpace.euclideanOpen (2 * j + 3) U).top,
      (TestSpace.sphere (2 * j + 3)).top)) (hi : Topology.IsOpenEmbedding i) :
    (localInclusion (T.localData (TestSpace.euclideanOpen (2 * j + 3) U))).obj
      (openOrientation T U i hi).obj ≅
    realConstantComplex (TestSpace.euclideanOpen (2 * j + 3) U).top :=
  (T.localTheory.restrictionUnderlying _ _ i hi).app
      ((T.inclusionDuality _).functor.obj T.orientation.obj) ≪≫
    (T.localTheory.ambientRestriction _ _ i hi).functor.mapIso
      ((localInclusion (T.localData _)).mapIso
        ((T.inclusionUnderlying _).app T.orientation.obj) ≪≫ T.orientationIso) ≪≫
    Submission.Obl.hs304_verdier_sphere_line.restrictionConstantIso i hi
      (T.localTheory.ambientRestriction _ _ i hi)

/-- The actual stereographic inclusion of the chart open used in the
collapse equations. -/
def chartSphereInclusion (U : Opens (EuclideanSpace ℝ (Fin (2 * j + 3)))) :
    C((TestSpace.euclideanOpen (2 * j + 3) U).top,
      (TestSpace.sphere (2 * j + 3)).top) :=
  ⟨fun x => Submission.Seed.HSPort.hs_newman.onePointSphereHomeomorph (2 * j + 2)
      (OnePoint.some x.val),
    (Submission.Seed.HSPort.hs_newman.onePointSphereHomeomorph (2 * j + 2)).continuous.comp
      (OnePoint.continuous_coe.comp continuous_subtype_val)⟩

theorem chartSphereInclusion_open (U : Opens (EuclideanSpace ℝ (Fin (2 * j + 3)))) :
    Topology.IsOpenEmbedding (chartSphereInclusion U) :=
  (Submission.Seed.HSPort.hs_newman.onePointSphereHomeomorph (2 * j + 2)).isOpenEmbedding.comp
    (OnePoint.isOpenEmbedding_coe.comp U.isOpen.isOpenEmbedding_subtypeVal)

section Chart

variable {p : ℕ} [Fact p.Prime] (C : Submission.Lib.HS304CharacterGeometry.Chart j p)

local instance restrictedLineChartAction : AddAction (PadicInt p) C.W := C.action
local instance restrictedLineChartContinuous : ContinuousVAdd (PadicInt p) C.W := C.continuousAction

/-- The literal sphere orientation restricted to the chart's sphere image. -/
def chartOrientation :
    (T.localTheory.duality (TestSpace.euclideanOpen (2 * j + 3) C.W)).Form :=
  openOrientation T C.W (chartSphereInclusion C.W) (chartSphereInclusion_open C.W)

def chartOrientationConstantIso :
    (localInclusion (T.localData (TestSpace.euclideanOpen (2 * j + 3) C.W))).obj
      (chartOrientation T C).obj ≅
    realConstantComplex (TestSpace.euclideanOpen (2 * j + 3) C.W).top :=
  openOrientationConstantIso T C.W (chartSphereInclusion C.W) (chartSphereInclusion_open C.W)

/-- The source isometry for the literal chart translation on the restriction
of the given sphere orientation. Its underlying map is the canonical
coefficient-one transport, with no rescaling of the sphere form. -/
def chartOrientationTranslationIsometry (b : PadicInt p) :
    let X := TestSpace.euclideanOpen (2 * j + 3) C.W
    let g := Homeomorph.vadd (α := C.W) b
    ((T.localTheory.proper X X (g : C(C.W, C.W)) g.isProperMap).toDualityFunctor.mapForm
      (chartOrientation T C)).Isometry (chartOrientation T C) :=
  { iso := constantTransport T.localTheory
      (X := TestSpace.euclideanOpen (2 * j + 3) C.W)
      (Y := TestSpace.euclideanOpen (2 * j + 3) C.W)
      ((Homeomorph.vadd (α := C.W) b) : C(C.W, C.W))
      (Homeomorph.vadd (α := C.W) b).isProperMap
      (T.localTheory.homeoConstantIso (TestSpace.euclideanOpen (2 * j + 3) C.W)
        (TestSpace.euclideanOpen (2 * j + 3) C.W) (Homeomorph.vadd (α := C.W) b))
      (chartOrientation T C).obj (chartOrientation T C).obj
      (chartOrientationConstantIso T C) (chartOrientationConstantIso T C)
    preserves := chart_constantTransport_preserves T.localTheory C T.orientationTransport b
      (chartOrientation T C) (chartOrientationConstantIso T C) }

end Chart

end
end Submission.Obl.hs304_orbit_generator_eq_punctured_deck
