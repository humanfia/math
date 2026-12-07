import Submission.Obl.hs304_regular_ball_middle_duality.LocalTruncations

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_regular_ball_middle_duality

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.Pretriangulated.Opposite Opposite TopologicalSpace
open Submission.Lib.HS304SheafWitt

noncomputable section

local instance pureDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance pureLocalTriangulated {X : TestSpace} (L : LocalCategoryData X) : L.objects.IsTriangulated :=
  L.triangulated
local instance pureLocalRetracts {X : TestSpace} (L : LocalCategoryData X) : L.objects.IsStableUnderRetracts :=
  L.retracts

/-- Contravariant duality reverses shifts. -/
def dualShiftIso {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ]
    (D : Duality C) (A : C) (s : ℤ) : D.obj (A⟦s⟧) ≅ (D.obj A)⟦-s⟧ := by
  letI := D.commShift
  exact D.functor.mapIso ((shiftFunctorOpIso C (-s) s (by omega)).app (op A)).symm ≪≫
    (D.functor.commShiftIso (-s)).app (op A)

/-- A single finite constant sheaf has finite constant cohomology in every
degree, including the zero cohomology groups. -/
theorem regular_single {X : TopCat.{0}} (F : RealSheaf X) (s : ℤ)
    (hF : FiniteConstant X F) :
    Regular X ((DerivedCategory.Plus.singleFunctor (RealSheaf X) s).obj F) := by
  intro r
  by_cases hr : r = s
  · subst r
    let e := (DerivedCategory.homologyFunctor (RealSheaf X) s).mapIso
        ((DerivedCategory.Plus.singleFunctorιIso (RealSheaf X) s).app F) ≪≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso (RealSheaf X) s).app F
    exact finiteConstant_of_iso e.symm hF
  · rcases lt_or_gt_of_ne hr with hr | hr
    · exact finiteConstant_of_isZero
        (DerivedCategory.Plus.isZero_homology_of_isGE _ s r hr)
    · exact finiteConstant_of_isZero
        (DerivedCategory.Plus.isZero_homology_of_isLE _ s r hr)

variable {j : ℕ} {L : ∀ X : TestSpace, LocalCategoryData X} (M : LocalTheory j L)
  (U : Opens (EuclideanSpace ℝ (Fin (2 * j + 3))))

/-- The actual underlying complex of a shifted specified finite constant. -/
def finiteConstantShiftIso (V : FGModuleCat.{0} ℝ) (s : ℤ) :
    (((M.finiteConstants U).obj V)⟦s⟧).obj ≅
      (DerivedCategory.Plus.singleFunctor _ (-s)).obj
        ((constantSheaf (Opens.grothendieckTopology
          (TestSpace.euclideanOpen (2 * j + 3) U).top) (ModuleCat.{0} ℝ)).obj
            ((forget₂ (FGModuleCat.{0} ℝ) (ModuleCat.{0} ℝ)).obj V)) :=
  ((localInclusion (L (TestSpace.euclideanOpen (2 * j + 3) U))).commShiftIso s).app _ ≪≫
    (shiftFunctor _ s).mapIso ((M.finiteConstantsUnderlying U).app V) ≪≫
    ((DerivedCategory.Plus.singleFunctors _).shiftIso s (-s) 0 (by omega)).app _

theorem finiteConstantShift_regular (V : FGModuleCat.{0} ℝ) (s : ℤ) :
    Regular _ (((M.finiteConstants U).obj V)⟦s⟧).obj := by
  apply regular_of_iso (finiteConstantShiftIso M U V s).symm
  exact regular_single _ _ ⟨V, ⟨Iso.refl _⟩⟩

theorem finiteConstantShift_isGE (V : FGModuleCat.{0} ℝ) (s : ℤ) :
    (((M.finiteConstants U).obj V)⟦s⟧).obj.IsGE (-s) :=
  DerivedCategory.Plus.TStructure.t.isGE_of_iso (finiteConstantShiftIso M U V s).symm (-s)

theorem finiteConstantShift_isLE (V : FGModuleCat.{0} ℝ) (s : ℤ) :
    (((M.finiteConstants U).obj V)⟦s⟧).obj.IsLE (-s) :=
  DerivedCategory.Plus.TStructure.t.isLE_of_iso (finiteConstantShiftIso M U V s).symm (-s)

/-- A regular local object concentrated in one degree is a shifted specified
finite constant object. -/
theorem local_pure_iso
    (A : LocalCategory (L (TestSpace.euclideanOpen (2 * j + 3) U))) (s : ℤ)
    [A.obj.IsGE s] [A.obj.IsLE s] (hA : Regular _ A.obj) :
    ∃ V : FGModuleCat.{0} ℝ, Nonempty (A ≅ ((M.finiteConstants U).obj V)⟦-s⟧) := by
  obtain ⟨e⟩ := Submission.Obl.hs304_ball_dual_constant_envelope.plus_iso_single_of_homology
    A.obj s (by
      intro r hr
      rcases lt_or_gt_of_ne hr with hr | hr
      · exact DerivedCategory.Plus.isZero_homology_of_isGE _ s r hr
      · exact DerivedCategory.Plus.isZero_homology_of_isLE _ s r hr)
  obtain ⟨V, ⟨eV⟩⟩ := hA s
  have e' := e ≪≫ (DerivedCategory.Plus.singleFunctor _ s).mapIso eV
  have eV' : (((M.finiteConstants U).obj V)⟦-s⟧).obj ≅
      (DerivedCategory.Plus.singleFunctor _ s).obj
        ((constantSheaf (Opens.grothendieckTopology
          (TestSpace.euclideanOpen (2 * j + 3) U).top) (ModuleCat.{0} ℝ)).obj
            ((forget₂ (FGModuleCat.{0} ℝ) (ModuleCat.{0} ℝ)).obj V)) := by
    simpa only [neg_neg] using finiteConstantShiftIso M U V (-s)
  exact ⟨V, ⟨(localInclusion _).preimageIso (e' ≪≫ eV'.symm)⟩⟩

/-- The dual of a pure regular local object is pure in the opposite degree,
and still has finite constant cohomology. -/
theorem dual_pure_regular
    (A : LocalCategory (L (TestSpace.euclideanOpen (2 * j + 3) U))) (s : ℤ)
    [A.obj.IsGE s] [A.obj.IsLE s] (hA : Regular _ A.obj) :
    let DA := (M.duality (TestSpace.euclideanOpen (2 * j + 3) U)).obj A
    DA.obj.IsGE (-s) ∧ DA.obj.IsLE (-s) ∧ Regular _ DA.obj := by
  let D := M.duality (TestSpace.euclideanOpen (2 * j + 3) U)
  obtain ⟨V, ⟨e⟩⟩ := local_pure_iso M U A s hA
  let eShift : D.obj (((M.finiteConstants U).obj V)⟦-s⟧) ≅
      (D.obj ((M.finiteConstants U).obj V))⟦s⟧ := by
    simpa only [neg_neg] using dualShiftIso D ((M.finiteConstants U).obj V) (-s)
  let eD : D.obj A ≅ ((M.finiteConstants U).obj (finiteVectorDual.obj (op V)))⟦s⟧ :=
    D.functor.mapIso e.symm.op ≪≫ eShift ≪≫
      (shiftFunctor _ s).mapIso ((M.finiteDualComparison U).app (op V)).symm
  let eAmb : (D.obj A).obj ≅
      (((M.finiteConstants U).obj (finiteVectorDual.obj (op V)))⟦s⟧).obj :=
    (localInclusion _).mapIso eD
  have := finiteConstantShift_isGE M U (finiteVectorDual.obj (op V)) s
  have := finiteConstantShift_isLE M U (finiteVectorDual.obj (op V)) s
  exact ⟨DerivedCategory.Plus.TStructure.t.isGE_of_iso eAmb.symm (-s),
    DerivedCategory.Plus.TStructure.t.isLE_of_iso eAmb.symm (-s),
    regular_of_iso eAmb.symm (finiteConstantShift_regular M U _ s)⟩

end
end Submission.Obl.hs304_regular_ball_middle_duality
