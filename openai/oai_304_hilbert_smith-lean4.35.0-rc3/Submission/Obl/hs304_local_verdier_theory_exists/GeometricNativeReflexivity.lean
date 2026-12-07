import Submission.Obl.hs304_local_verdier_theory_exists.GeometricNormalizedNativeComparison
import Submission.Obl.hs304_local_verdier_theory_exists.GeometricNormalizedExact
import Submission.Obl.hs304_local_verdier_theory_exists.GeometricDerivedAdditive
import Submission.Obl.hs304_local_verdier_theory_exists.RawDerivedBound
import Submission.Obl.hs304_local_verdier_theory_exists.BoundedCarrier
import Submission.Obl.hs304_local_verdier_theory_exists.ScalarReflexivity

/-! Native double-dual object computations imply reflexivity for the original
geometric evaluation. The native operation has no replacement evaluation. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists
open CategoryTheory CategoryTheory.Limits Opposite
open Submission.Lib.HS304SheafWitt
open Submission.Lib.HS304CategoricalForms
open Submission.Obl.hs304_compact_source_bounded
open CategoryTheory.Pretriangulated
open CategoryTheory.Pretriangulated.Opposite
noncomputable section

local instance geometricNativeReflexiveChoice (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance geometricNativeReflexiveBounded (X : TestSpace) :
    (boundedAbove X.top).IsTriangulated := boundedAbove_triangulated X.top
local instance geometricNativeReflexiveLinear (X : TestSpace) :
    Linear ℝ (Ambient X.top) := ambientLinear X.top
local instance geometricNativeReflexiveAdditive (j : ℕ) (X : TestSpace) :
    (actualNormalizedBoundedDerivedBiduality j X).functor.Additive :=
  actualNormalizedBoundedDerivedBiduality_additive j X
local instance geometricNativeReflexiveShift (j : ℕ) (X : TestSpace) :
    (actualNormalizedBoundedDerivedBiduality j X).functor.CommShift ℤ :=
  actualNormalizedBoundedDerivedCommShift j X

/-- The original geometric operation on the strict bounded-plus carrier is
naturally the literal native compact dual with the prescribed odd shift. -/
def actualNormalizedNativeCarrierComparison (j : ℕ) (X : TestSpace) :
    (boundedPlusBiduality (RealSheaf X.top)
      (actualNormalizedBoundedDerivedBiduality j X)).functor ≅
        normalizedBoundedCompactDual j X := by
  let T := (boundedAbove X.top).ι ⋙ DerivedCategory.Plus.ι
  exact ((Functor.FullyFaithful.ofFullyFaithful T).whiskeringRight _).preimageIso
    (actualNormalizedBoundedDerivedNativeComparison j X ≪≫
      (normalizedBoundedCompactDualUnderlying j X).symm)

/-- Shift data for the literal normalized native bounded operation, induced
from the already checked original geometric operation. -/
def actualNormalizedNativeCarrierCommShift (j : ℕ) (X : TestSpace) :
    (normalizedBoundedCompactDual j X).CommShift ℤ := by
  letI := boundedPlusBidualityCommShift (RealSheaf X.top)
    (actualNormalizedBoundedDerivedBiduality j X)
  exact Functor.CommShift.ofIso (actualNormalizedNativeCarrierComparison j X) ℤ

/-- The unshifted native bounded functor inherits shift data by reflecting
through the fully faithful normalization shift. This does not choose eta. -/
def actualNativeBoundedRawCommShift (j : ℕ) (X : TestSpace) :
    (boundedRawDerivedCompactDual X).CommShift ℤ := by
  letI := actualNormalizedNativeCarrierCommShift j X
  letI := signedShiftCommShift (C := (boundedAbove X.top).FullSubcategory) (-(2 * j + 3 : ℤ))
  exact Functor.CommShift.ofComp
    (F := boundedRawDerivedCompactDual X)
    (G := shiftFunctor ((boundedAbove X.top).FullSubcategory) (-(2 * j + 3 : ℤ)))
    (H := normalizedBoundedCompactDual j X) (Iso.refl _) ℤ

/-- A contravariant shift cancels when the same shifted operation is
applied twice. Only objectwise shift isomorphisms are used here. -/
def shiftedContravariantDoubleIso {C : Type*} [Category* C] [HasShift C ℤ]
    (F : Cᵒᵖ ⥤ C) [F.CommShift ℤ] (n : ℤ) (A : C) :
    (F ⋙ shiftFunctor C n).obj (op ((F ⋙ shiftFunctor C n).obj (op A))) ≅
      F.obj (op (F.obj (op A))) :=
  (shiftFunctor C n).mapIso
    (F.mapIso ((shiftFunctorOpIso C (-n) n (by omega)).app (op (F.obj (op A)))).symm ≪≫
      (F.commShiftIso (-n)).app (op (F.obj (op A)))) ≪≫
    (shiftFunctorCompIsoId C (-n) n (neg_add_cancel n)).app (F.obj (op (F.obj (op A))))

/-- Compare the same original geometric double-dual OBJECT with the actual
unshifted native bounded compact dual applied twice. -/
def actualNormalizedNativeDoubleComparison (j : ℕ) (X : TestSpace)
    (A : (boundedAbove X.top).FullSubcategory) :
    (boundedPlusBiduality (RealSheaf X.top) (actualNormalizedBoundedDerivedBiduality j X)).obj
      ((boundedPlusBiduality (RealSheaf X.top)
        (actualNormalizedBoundedDerivedBiduality j X)).obj A) ≅
    (boundedRawDerivedCompactDual X).obj
      (op ((boundedRawDerivedCompactDual X).obj (op A))) := by
  let D := boundedPlusBiduality (RealSheaf X.top) (actualNormalizedBoundedDerivedBiduality j X)
  let G := normalizedBoundedCompactDual j X
  let e := actualNormalizedNativeCarrierComparison j X
  letI := actualNativeBoundedRawCommShift j X
  exact e.app (op (D.obj A)) ≪≫ G.mapIso (e.app (op A)).symm.op ≪≫
    shiftedContravariantDoubleIso (boundedRawDerivedCompactDual X) (-(2 * j + 3 : ℤ)) A

/-- A native double-dual object computation and scalar endomorphisms force
invertibility of the ORIGINAL normalized compact-cutoff evaluation. No new
evaluation or form is selected in this criterion. -/
theorem actualNormalizedBoundedDerived_reflexive_of_native_double_model
    (j : ℕ) (X : TestSpace) (A : (boundedAbove X.top).FullSubcategory)
    (q : (((boundedRawDerivedCompactDual X).obj
      (op ((boundedRawDerivedCompactDual X).obj (op A)))).obj).obj ≅ A.obj.obj)
    (hEnd : ∀ f : A.obj ⟶ A.obj, ∃ r : ℝ, f = r • 𝟙 A.obj) :
    (actualNormalizedBoundedDerivedBiduality j X).reflexive ((boundedAmbientToFull X.top).obj A) := by
  let D := boundedPlusBiduality (RealSheaf X.top) (actualNormalizedBoundedDerivedBiduality j X)
  letI : D.functor.Additive := boundedPlusBidualityAdditive (RealSheaf X.top)
    (actualNormalizedBoundedDerivedBiduality j X)
  let T := (boundedAbove X.top).ι ⋙ DerivedCategory.Plus.ι
  let q' : (boundedRawDerivedCompactDual X).obj
      (op ((boundedRawDerivedCompactDual X).obj (op A))) ≅ A :=
    (Functor.FullyFaithful.ofFullyFaithful T).preimageIso q
  have hA : D.reflexive A := reflexive_of_bidual_iso_scalarEnd ℝ D A
    (actualNormalizedNativeDoubleComparison j X A ≪≫ q') (by
      intro f
      obtain ⟨r, hr⟩ := hEnd f.hom
      exact ⟨r, ObjectProperty.hom_ext _ hr⟩)
  exact (boundedPlus_reflexive_iff (RealSheaf X.top)
    (actualNormalizedBoundedDerivedBiduality j X) A).mp hA

end
end Submission.Obl.hs304_local_verdier_theory_exists
