import Submission.Obl.hs304_local_dual_stalk_costalk_zero.StalkDetection
import Submission.Obl.hs304_local_dual_stalk_costalk_zero.PointPush
import Submission.Obl.hs304_local_dual_stalk_costalk_zero.DualityHom
import Submission.Lib.HS304DerivedSheaves.SheafComposition

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_compact_cylinder_neutral

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt
open Submission.Obl.hs304_local_dual_stalk_costalk_zero
open scoped Classical

noncomputable section

local instance pointBoundsDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance pointBoundsTriangulated (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X
local instance pointBoundsSubsingleton : Subsingleton TestSpace.point.top := by
  change Subsingleton ↥({0} : Set (EuclideanSpace ℝ (Fin 1)))
  infer_instance

/-- On the specified one-point space, the literal shifted constant is the
injective skyscraper single used by actual cohomology-stalk detection. -/
def pointShiftedConstantSkyscraperIso (z : TestSpace.point.top) (r : ℤ) :
    (realConstantComplex TestSpace.point.top)⟦-r⟧ ≅
      (DerivedCategory.Plus.singleFunctor (RealSheaf TestSpace.point.top) r).obj
        ((skyscraperSheafFunctor z).obj (ModuleCat.of ℝ ℝ)) := by
  let f : TestSpace.point.top ⟶ TestSpace.point.top :=
    TopCat.ofHom (ContinuousMap.const TestSpace.point.top z)
  have hf : f = 𝟙 TestSpace.point.top := by
    ext x
    exact Subsingleton.elim _ _
  let v : (derivedPush f).obj ((realConstantComplex TestSpace.point.top)⟦-r⟧) ≅
      (realConstantComplex TestSpace.point.top)⟦-r⟧ :=
    eqToIso (congrArg (fun g => (derivedPush g).obj
      ((realConstantComplex TestSpace.point.top)⟦-r⟧)) hf) ≪≫
    (Submission.Lib.HS304DerivedSheaves.derivedPushforwardIdIso
      (R := ℝ) (X := TestSpace.point.top)).app _
  exact v.symm ≪≫ pointDerivedConstantSkyscraperIso TestSpace.point z r

/-- Point normalization bounds the dual of every nonnegative object from
above. No finite-dimensionality or scalar normalization of morphisms is
needed: point skyscraper cogeneration and t-structure orthogonality suffice. -/
theorem pointDuality_cohomology_zero_above
    (D : Duality (TestCategory TestSpace.point.top))
    (x : TestCategory TestSpace.point.top)
    (xi : x.obj ≅ realConstantComplex TestSpace.point.top)
    (d : ℤ) (xd : D.obj x ≅ x⟦-d⟧)
    (A : TestCategory TestSpace.point.top) (a r : ℤ)
    [A.obj.IsGE a] (hr : d - a < r) :
    IsZero (cohomologySheaf TestSpace.point.top (D.obj A).obj r) := by
  let P := TestSpace.point
  let i := testInclusion P.top
  let T : TestCategory P.top := x⟦-r⟧
  let v : (D.obj T).obj ≅ (realConstantComplex P.top)⟦r - d⟧ :=
    i.mapIso (dualShiftObjIso D x (-r) ≪≫
      (shiftFunctor _ (-(-r))).mapIso xd ≪≫
      (shiftFunctorAdd' _ (-d) (-(-r)) (r - d) (by omega)).symm.app x) ≪≫
    (i.commShiftIso (r - d)).app x ≪≫ (shiftFunctor _ (r - d)).mapIso xi
  let v' : (D.obj T).obj ≅
      (DerivedCategory.Plus.singleFunctor (RealSheaf P.top) (d - r)).obj
        (realConstant P.top) :=
    v ≪≫ (by simpa only [neg_sub] using shiftedConstantSingleIso P.top (d - r))
  let ff := Functor.FullyFaithful.ofFullyFaithful i
  apply (TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero _).mpr
  intro z
  apply (cohomology_stalk_zero_iff_hom_skyscraper_subsingleton P.top (D.obj A).obj r z).mpr
  let u : T.obj ≅
      (DerivedCategory.Plus.singleFunctor (RealSheaf P.top) r).obj
        ((skyscraperSheafFunctor z).obj (ModuleCat.of ℝ ℝ)) :=
    (i.commShiftIso (-r)).app x ≪≫ (shiftFunctor _ (-r)).mapIso xi ≪≫
      pointShiftedConstantSkyscraperIso z r
  let e₁ := (Iso.homCongr (Iso.refl (D.obj A).obj) u.symm).trans
    ((ff.homEquiv (X := D.obj A) (Y := T)).symm.trans
      ((Submission.Obl.hs304_local_dual_stalk_costalk_zero.dualHomEquiv D (D.obj A) T).trans
        ((Iso.homCongr (Iso.refl (D.obj T)) (D.eta A).symm).trans
          (ff.homEquiv (X := D.obj T) (Y := A)))))
  let e := e₁.trans (Iso.homCongr v' (Iso.refl A.obj))
  have hz : ∀ f : (DerivedCategory.Plus.singleFunctor (RealSheaf P.top) (d - r)).obj
      (realConstant P.top) ⟶ A.obj, f = 0 := by
    intro f
    exact DerivedCategory.Plus.TStructure.t.zero f (d - r) a (by omega)
  exact ⟨fun f g => e.injective ((hz (e f)).trans (hz (e g)).symm)⟩

/-- The same bound read through biduality. In the interval calculation,
`a = d` makes every positive cohomology object of the original image zero. -/
theorem pointCohomology_zero_above_of_dual_isGE
    (D : Duality (TestCategory TestSpace.point.top))
    (x : TestCategory TestSpace.point.top)
    (xi : x.obj ≅ realConstantComplex TestSpace.point.top)
    (d : ℤ) (xd : D.obj x ≅ x⟦-d⟧)
    (A : TestCategory TestSpace.point.top) (a r : ℤ)
    [(D.obj A).obj.IsGE a] (hr : d - a < r) :
    IsZero (cohomologySheaf TestSpace.point.top A.obj r) := by
  have hz := pointDuality_cohomology_zero_above D x xi d xd (D.obj A) a r hr
  exact hz.of_iso ((DerivedCategory.Plus.homologyFunctor
    (RealSheaf TestSpace.point.top) r).mapIso
      ((testInclusion TestSpace.point.top).mapIso (D.eta A)))

end
end Submission.Obl.hs304_compact_cylinder_neutral
