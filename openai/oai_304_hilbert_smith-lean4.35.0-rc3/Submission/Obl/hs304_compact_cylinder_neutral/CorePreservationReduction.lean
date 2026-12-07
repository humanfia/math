import Submission.Obl.hs304_compact_cylinder_neutral.CylinderSheaves
import Submission.Obl.hs304_compact_cylinder_neutral.PrismConstants
import Submission.Obl.hs304_verdier_core_stability.ClosedSheaves
import Submission.Lib.HS304DerivedSheaves.DerivedBaseChange

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_compact_cylinder_neutral

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt
open Submission.Lib.HS304CompactSourceFunctors
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance coreReductionDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance coreReductionTriangulated (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X
local instance coreReductionIsoClosed (X : TopCat.{0}) :
    (testObjects X).IsClosedUnderIsomorphisms := by
  dsimp [testObjects]
  infer_instance
local instance coreReductionCylinderAdditive (X Z : TestSpace)
    (e : unitInterval × X.top ≃ₜ Z.top) : (ambientCylinder X Z e).Additive := by
  dsimp [ambientCylinder]
  infer_instance

/-- Actual inverse image of the literal constant derived object. The sheaf
comparison is the accepted global-sections-adjunction comparison. -/
def derivedConstantPullbackIso {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (Submission.Lib.HS304DerivedSheaves.derivedPullback (R := ℝ) f).obj
      (realConstantComplex Y) ≅ realConstantComplex X :=
  Submission.Lib.HS304DerivedSheaves.derivedPullbackSingleIso f 0 (realConstant Y) ≪≫
    (DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).mapIso
      (Submission.Obl.hs304_verdier_core_stability.constantPullbackIso f)

/-- The literal prism projection, including prisms whose base is just a
compact-source polyhedron rather than an explicitly chosen test-space model. -/
def intervalProjection (Y : TopCat.{0}) : TopCat.of (unitInterval × Y) ⟶ Y :=
  TopCat.ofHom ⟨Prod.snd, continuous_snd⟩

/-- The product of a compact-source map with the interval, followed by the
specified homeomorphic cylinder model. -/
def cylinderPrismMap {Y : TopCat.{0}} {X Z : TestSpace}
    (e : unitInterval × X.top ≃ₜ Z.top) (f : Y ⟶ X.top) :
    TopCat.of (unitInterval × Y) ⟶ Z.top :=
  TopCat.ofHom ⟨fun y => e (y.1, f y.2), by fun_prop⟩

theorem cylinderPrism_square {Y : TopCat.{0}} {X Z : TestSpace}
    (e : unitInterval × X.top ≃ₜ Z.top) (f : Y ⟶ X.top) :
    cylinderPrismMap e f ≫ TopCat.ofHom (cylinderProjection e) = intervalProjection Y ≫ f := by
  ext y
  change (e.symm (e (y.1, f y.2))).2 = f y.2
  rw [e.symm_apply_apply]

/-- The canonical actual derived base-change map on a compact-polyhedron
constant generator. Its invertibility is a geometric input. -/
def cylinderGeneratorBaseChange (X Z : TestSpace)
    (e : unitInterval × X.top ≃ₜ Z.top) (N : ℕ)
    (K : _root_.Geometry.SimplicialComplex ℝ (Fin N → ℝ)) (f : C(↥K.space, X.top)) :
    (ambientCylinder X Z e).obj
      ((derivedPush (TopCat.ofHom f)).obj (realConstantComplex (TopCat.of ↥K.space))) ⟶
    (derivedPush (cylinderPrismMap e (TopCat.ofHom f))).obj
      ((Submission.Lib.HS304DerivedSheaves.derivedPullback (R := ℝ)
        (intervalProjection (TopCat.of ↥K.space))).obj
          (realConstantComplex (TopCat.of ↥K.space))) :=
  (Submission.Lib.HS304DerivedSheaves.derivedBaseChange ℝ (TopCat.ofHom f)
    (cylinderPrismMap e (TopCat.ofHom f)) (intervalProjection (TopCat.of ↥K.space))
    (TopCat.ofHom (cylinderProjection e)) (cylinderPrism_square e (TopCat.ofHom f))).app _

/-- Core preservation reduces exactly to invertibility of the canonical
proper base-change maps on constant compact-polyhedron generators. The
prism constants and all finite thick operations are discharged here. -/
theorem cylinderCore_preserves_of_generatorBaseChange (X Z : TestSpace)
    (e : unitInterval × X.top ≃ₜ Z.top)
    (hBC : ∀ (N : ℕ) (K : _root_.Geometry.SimplicialComplex ℝ (Fin N → ℝ))
      (_hK : K.faces.Finite) (f : C(↥K.space, X.top)),
      IsIso (cylinderGeneratorBaseChange X Z e N K f)) :
    testObjects X.top ≤ (testObjects Z.top).inverseImage (ambientCylinder X Z e) := by
  apply cylinderCore_preserves_of_generators X Z e
  intro A hA
  rcases hA with rfl | ⟨N, K, hK, f, ⟨v⟩⟩
  · exact (testObjects Z.top).prop_of_isZero
      ((ambientCylinder X Z e).map_isZero (isZero_zero _))
  · haveI := hBC N K hK f
    let g := cylinderPrismMap e (TopCat.ofHom f)
    let w := (ambientCylinder X Z e).mapIso v ≪≫
      asIso (cylinderGeneratorBaseChange X Z e N K f) ≪≫
      (derivedPush g).mapIso (derivedConstantPullbackIso (intervalProjection (TopCat.of ↥K.space)))
    exact (testObjects Z.top).prop_of_iso w.symm
      (derivedPush_testObjects g _ (intervalPolyhedronConstant_mem_test N K hK))

end
end Submission.Obl.hs304_compact_cylinder_neutral
