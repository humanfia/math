import Submission.Lib.HS304FiniteCoefficientForms.CoefficientGenerator
import Submission.Lib.HS304FiniteConstantForms
import Submission.Lib.HS304RegularLocalWitt
import Submission.Obl.hs304_verdier_sphere_line.ConstantRestriction

/-! Actual global objects realizing finite sums of shifts of local constants. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_regular_ball_global_form_normalization

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304RegularLocalWitt
open Submission.Lib.HS304FiniteCoefficientForms

noncomputable section

/-- Basis inclusions and coordinate projections have the usual Kronecker entries. -/
theorem coefficientBasis_cross (V : FGModuleCat.{0} ℝ)
    (i j : Fin (Module.finrank ℝ V)) :
    coefficientBasisInclusion V i ≫ coefficientBasisProjection V j =
      if i = j then 𝟙 realLine else 0 := by
  classical
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl]
    apply FGModuleCat.hom_ext
    ext
    change (Module.finBasis ℝ V).coord i ((1 : ℝ) • (Module.finBasis ℝ V) i) = 1
    simp
  · rw [ite_eq_right hij]
    apply FGModuleCat.hom_ext
    ext
    change (Module.finBasis ℝ V).coord j ((1 : ℝ) • (Module.finBasis ℝ V) i) = 0
    simp [Module.Basis.coord_apply, Ne.symm hij]

section Coefficients

universe u v
variable {B : Type u} [Category.{v} B] [Preadditive B] [HasFiniteBiproducts B]
    (P : FGModuleCat.{0} ℝ ⥤ B) [P.Additive]

/-- Any additive finite-coefficient functor takes a coefficient basis to an
actual biproduct decomposition by copies of its real line. -/
def coefficientBiproductIso (V : FGModuleCat.{0} ℝ) :
    (⨁ (fun _ : Fin (Module.finrank ℝ V) => P.obj realLine)) ≅ P.obj V where
  hom := biproduct.desc (fun i => P.map (coefficientBasisInclusion V i))
  inv := biproduct.lift (fun i => P.map (coefficientBasisProjection V i))
  hom_inv_id := by
    classical
    apply biproduct.hom_ext'
    intro i
    apply biproduct.hom_ext
    intro j
    simp only [Category.assoc, biproduct.ι_desc_assoc, biproduct.lift_π]
    rw [← P.map_comp, coefficientBasis_cross]
    by_cases hij : i = j
    · subst j
      simp
    · simp [hij]
  inv_hom_id := by
    rw [biproduct.lift_desc]
    simp only [← P.map_comp, ← P.map_sum, coefficientBasis_resolution, P.map_id]

end Coefficients

section GlobalObjects

universe u v u' v'
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
    {B : Type u'} [Category.{v'} B] [Preadditive B] [HasFiniteBiproducts B]
    (G : C ⥤ B) [G.Additive] (P : FGModuleCat.{0} ℝ ⥤ B) [P.Additive]
    (O : C) (eO : G.obj O ≅ P.obj realLine)

/-- An actual finite biproduct of the chosen global line. -/
def coefficientGlobalObject (V : FGModuleCat.{0} ℝ) : C :=
  ⨁ (fun _ : Fin (Module.finrank ℝ V) => O)

/-- Each finite coefficient object is the actual image of a finite global sum. -/
def coefficientImageIso (V : FGModuleCat.{0} ℝ) :
    G.obj (coefficientGlobalObject O V) ≅ P.obj V :=
  G.mapBiproduct (fun _ : Fin (Module.finrank ℝ V) => O) ≪≫
    biproduct.mapIso (fun _ => eO) ≪≫ coefficientBiproductIso P V

variable [HasShift C ℤ] [HasShift B ℤ] [G.CommShift ℤ]

/-- The global realization of a finite coefficient object in a specified shift. -/
def coefficientGlobalShift (V : FGModuleCat.{0} ℝ) (r : ℤ) : C :=
  (coefficientGlobalObject O V)⟦r⟧

/-- Commutation with shifts identifies the actual shifted global image. -/
def coefficientImageShiftIso (V : FGModuleCat.{0} ℝ) (r : ℤ) :
    G.obj (coefficientGlobalShift O V r) ≅ (P.obj V)⟦r⟧ :=
  (G.commShiftIso r).app (coefficientGlobalObject O V) ≪≫
    (shiftFunctor B r).mapIso (coefficientImageIso G P O eO V)

/-- The actual global finite sum realizing a family of shifted coefficients. -/
def coefficientGradedGlobalObject {ι : Type} [Fintype ι]
    (V : ι → FGModuleCat.{0} ℝ) (r : ι → ℤ) : C :=
  ⨁ (fun i => coefficientGlobalShift O (V i) (r i))

/-- Every finite family of shifted coefficient objects is an actual global image. -/
def coefficientGradedImageIso {ι : Type} [Fintype ι]
    (V : ι → FGModuleCat.{0} ℝ) (r : ι → ℤ) :
    G.obj (coefficientGradedGlobalObject O V r) ≅ ⨁ (fun i => (P.obj (V i))⟦r i⟧) :=
  G.mapBiproduct (fun i => coefficientGlobalShift O (V i) (r i)) ≪≫
    biproduct.mapIso (fun i => coefficientImageShiftIso G P O eO (V i) (r i))

end GlobalObjects

section Geometry

local instance globalRealizationDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance globalRealizationTestTri (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X
local instance globalRealizationLocalTri {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated

local instance globalRealizationRestrictionAdditive {j : ℕ} (T : Geometry j) (U : TestSpace)
    (k : C(U.top, (TestSpace.sphere (2 * j + 3)).top))
    (hk : Topology.IsOpenEmbedding k) : (restriction T U k hk).functor.Additive := by
  have := (T.inclusionDuality (TestSpace.sphere (2 * j + 3))).additive
  have := (T.localTheory.restrict (TestSpace.sphere (2 * j + 3)) U k hk).additive
  change ((T.inclusionDuality (TestSpace.sphere (2 * j + 3))).functor ⋙
    (T.localTheory.restrict (TestSpace.sphere (2 * j + 3)) U k hk).functor).Additive
  infer_instance

local instance globalRealizationRestrictionShift {j : ℕ} (T : Geometry j) (U : TestSpace)
    (k : C(U.top, (TestSpace.sphere (2 * j + 3)).top))
    (hk : Topology.IsOpenEmbedding k) : (restriction T U k hk).functor.CommShift ℤ := by
  letI := (T.inclusionDuality (TestSpace.sphere (2 * j + 3))).commShift
  letI := (T.localTheory.restrict (TestSpace.sphere (2 * j + 3)) U k hk).commShift
  change ((T.inclusionDuality (TestSpace.sphere (2 * j + 3))).functor ⋙
    (T.localTheory.restrict (TestSpace.sphere (2 * j + 3)) U k hk).functor).CommShift ℤ
  infer_instance

local instance globalRealizationFiniteAdditive {j : ℕ} (T : Geometry j)
    (U : Opens (EuclideanSpace ℝ (Fin (2 * j + 3)))) :
    (T.localTheory.finiteConstants U).Additive :=
  Submission.Lib.HS304FiniteConstantForms.finiteConstants_additive _ _

/-- The actual global orientation object restricts to the specified finite
constant real line, before making any claim about its pairing or sign. -/
def sphereRestrictionOrientationIso {j : ℕ} (T : Geometry j)
    (U : Opens (EuclideanSpace ℝ (Fin (2 * j + 3))))
    (k : C((TestSpace.euclideanOpen (2 * j + 3) U).top,
      (TestSpace.sphere (2 * j + 3)).top)) (hk : Topology.IsOpenEmbedding k) :
    (restriction T (TestSpace.euclideanOpen (2 * j + 3) U) k hk).functor.obj T.orientation.obj ≅
      (T.localTheory.finiteConstants U).obj realLine := by
  let X := TestSpace.sphere (2 * j + 3)
  let Y := TestSpace.euclideanOpen (2 * j + 3) U
  let R := T.localTheory.ambientRestriction X Y k hk
  exact (localInclusion (T.localData Y)).preimageIso
    ((T.localTheory.restrictionUnderlying X Y k hk).app
        ((T.inclusionDuality X).functor.obj T.orientation.obj) ≪≫
      R.functor.mapIso
        ((localInclusion (T.localData X)).mapIso ((T.inclusionUnderlying X).app T.orientation.obj) ≪≫
          T.orientationIso) ≪≫
      Submission.Obl.hs304_verdier_sphere_line.restrictionConstantIso k hk R ≪≫
      ((T.localTheory.finiteConstantsUnderlying U).app realLine).symm)

/-- Finite shifted constant local objects are actual restrictions of finite
sums of shifts of the actual global orientation object. -/
def sphereGradedRealizationIso {j : ℕ} (T : Geometry j)
    (U : Opens (EuclideanSpace ℝ (Fin (2 * j + 3))))
    (k : C((TestSpace.euclideanOpen (2 * j + 3) U).top,
      (TestSpace.sphere (2 * j + 3)).top)) (hk : Topology.IsOpenEmbedding k)
    {ι : Type} [Fintype ι] (V : ι → FGModuleCat.{0} ℝ) (r : ι → ℤ) :
    (restriction T (TestSpace.euclideanOpen (2 * j + 3) U) k hk).functor.obj
        (coefficientGradedGlobalObject T.orientation.obj V r) ≅
      ⨁ (fun i => ((T.localTheory.finiteConstants U).obj (V i))⟦r i⟧) :=
  coefficientGradedImageIso
    (restriction T (TestSpace.euclideanOpen (2 * j + 3) U) k hk).functor
    (T.localTheory.finiteConstants U) T.orientation.obj (sphereRestrictionOrientationIso T U k hk)
    V r

end Geometry

end
end Submission.Obl.hs304_regular_ball_global_form_normalization
