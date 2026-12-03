import Submission.Obl.hs304_local_verdier_theory_exists.GeometricNativeReflexivity
import Submission.Obl.hs304_local_verdier_theory_exists.GeometricDerivedLinear
import Submission.Obl.hs304_local_verdier_theory_exists.WeakLineNormalization
import Submission.Obl.hs304_verdier_sphere_line.ConstantComplexEndomorphisms

/-! Literal constant objects in the native comparison and the two remaining
geometric interfaces: double-dual reflexivity and a normalized real line. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists
open CategoryTheory CategoryTheory.Limits Opposite
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CategoricalForms
open Submission.Obl.hs304_compact_source_bounded
open CategoryTheory.Pretriangulated CategoryTheory.Pretriangulated.Opposite
noncomputable section

local instance nativeConstantChoice (X : TestSpace) :
    HasDerivedCategory (RealSheaf X.top) := derivedChoice X.top
local instance nativeConstantSheafLinear (X : TestSpace) :
    Linear ℝ (RealSheaf X.top) := realSheafLinear X.top
local instance nativeConstantAmbientLinear (X : TestSpace) :
    Linear ℝ (Ambient X.top) := ambientLinear X.top
local instance nativeConstantBounded (X : TestSpace) :
    (boundedAbove X.top).IsTriangulated := boundedAbove_triangulated X.top
local instance nativeConstantDualAdditive (j : ℕ) (X : TestSpace) :
    (actualNormalizedBoundedDerivedBiduality j X).functor.Additive :=
  actualNormalizedBoundedDerivedBiduality_additive j X
local instance nativeConstantDualShift (j : ℕ) (X : TestSpace) :
    (actualNormalizedBoundedDerivedBiduality j X).functor.CommShift ℤ :=
  actualNormalizedBoundedDerivedCommShift j X
local instance nativeConstantPlusDualAdditive (j : ℕ) (X : TestSpace) :
    (boundedPlusBiduality (RealSheaf X.top)
      (actualNormalizedBoundedDerivedBiduality j X)).functor.Additive :=
  boundedPlusBidualityAdditive _ _

/-- The literal real constant complex, with just its actual upper bound. -/
def actualBoundedConstant (X : TestSpace) : (boundedAbove X.top).FullSubcategory := by
  refine ⟨realConstantComplex X.top, 0, ?_⟩
  apply (DerivedCategory.Plus.isLE_ι_obj_iff (realConstantComplex X.top) 0).mp
  change ((DerivedCategory.singleFunctor (RealSheaf X.top) 0).obj
    (realConstant X.top)).IsLE 0
  infer_instance

/-- On a preconnected test space the native double-dual object model alone
implies reflexivity of the original normalized constant evaluation. -/
theorem actualNormalizedConstant_reflexive_of_native_double_model
    (j : ℕ) (X : TestSpace) [PreconnectedSpace X.top]
    (q : (((boundedRawDerivedCompactDual X).obj
      (op ((boundedRawDerivedCompactDual X).obj (op (actualBoundedConstant X))))).obj).obj ≅
        (realConstantComplex X.top).obj) :
    (actualNormalizedBoundedDerivedBiduality j X).reflexive
      ((boundedAmbientToFull X.top).obj (actualBoundedConstant X)) :=
  actualNormalizedBoundedDerived_reflexive_of_native_double_model j X
    (actualBoundedConstant X) q
    (Submission.Obl.hs304_verdier_sphere_line.realConstantComplex_endo_eq_smul X.top)

/-- Closed balls need only their literal native double-dual object model;
preconnectedness and scalar endomorphisms are discharged here. -/
theorem actualNormalizedBallConstant_reflexive_of_native_double_model
    (j n : ℕ)
    (q : (((boundedRawDerivedCompactDual (TestSpace.closedBall n)).obj
      (op ((boundedRawDerivedCompactDual (TestSpace.closedBall n)).obj
        (op (actualBoundedConstant (TestSpace.closedBall n)))))).obj).obj ≅
          (realConstantComplex (TestSpace.closedBall n).top).obj) :
    (actualNormalizedBoundedDerivedBiduality j (TestSpace.closedBall n)).reflexive
      ((boundedAmbientToFull (TestSpace.closedBall n).top).obj
        (actualBoundedConstant (TestSpace.closedBall n))) := by
  letI : PreconnectedSpace (TestSpace.closedBall n).top := by
    change PreconnectedSpace ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
    exact isPreconnected_iff_preconnectedSpace.mp
      (convex_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).isPreconnected
  exact actualNormalizedConstant_reflexive_of_native_double_model
    j (TestSpace.closedBall n) q

/-- A native shifted real-constant model supplies actual normalized
self-duality on the strict bounded-plus carrier. -/
def actualNormalizedConstantSelfdualOfNativeShiftedModel
    (j : ℕ) (X : TestSpace)
    (q : (((boundedRawDerivedCompactDual X).obj (op (actualBoundedConstant X))).obj).obj ≅
      (realConstantComplex X.top).obj⟦(2 * (j : ℤ) + 3)⟧) :
    actualBoundedConstant X ≅
      (boundedPlusBiduality (RealSheaf X.top)
        (actualNormalizedBoundedDerivedBiduality j X)).obj (actualBoundedConstant X) := by
  let A := actualBoundedConstant X
  let m : ℤ := 2 * (j : ℤ) + 3
  let T := (boundedAbove X.top).ι ⋙ DerivedCategory.Plus.ι
  let q' : (boundedRawDerivedCompactDual X).obj (op A) ≅ A⟦m⟧ :=
    (Functor.FullyFaithful.ofFullyFaithful T).preimageIso
      (q ≪≫ ((T.commShiftIso m).app A).symm)
  let g : (normalizedBoundedCompactDual j X).obj (op A) ≅ A :=
    (shiftFunctor ((boundedAbove X.top).FullSubcategory) (-m)).mapIso q' ≪≫
      (shiftFunctorCompIsoId ((boundedAbove X.top).FullSubcategory) m (-m)
        (add_neg_cancel m)).app A
  exact ((actualNormalizedNativeCarrierComparison j X).app (op A) ≪≫ g).symm

/-- The remaining Euclidean native object computation gives a symmetric
actual constant line for one UNIFORM choice of evaluation sign. This is an
explicit optional sign normalization, not a symmetry claim about raw eta. -/
theorem actualNormalizedConstant_form_up_to_sign_of_native_shifted_model
    (j : ℕ) (X : TestSpace) [PreconnectedSpace X.top]
    (q : (((boundedRawDerivedCompactDual X).obj (op (actualBoundedConstant X))).obj).obj ≅
      (realConstantComplex X.top).obj⟦(2 * (j : ℤ) + 3)⟧) :
    (∃ A : (boundedPlusBiduality (RealSheaf X.top)
      (actualNormalizedBoundedDerivedBiduality j X)).Form, A.obj = actualBoundedConstant X) ∨
    (∃ A : (negatedBiduality (boundedPlusBiduality (RealSheaf X.top)
      (actualNormalizedBoundedDerivedBiduality j X))).Form, A.obj = actualBoundedConstant X) := by
  let D := actualNormalizedBoundedDerivedBiduality j X
  let E := boundedPlusBiduality (RealSheaf X.top) D
  apply selfdual_scalarLine_form_up_to_sign E ℝ
    (fun {_ _} r f => boundedPlusBiduality_map_smul (RealSheaf X.top) D
      (fun _ _ r f => actualNormalizedBoundedDerivedBiduality_map_smul j X r f) _ _ r f)
    (actualBoundedConstant X) (actualNormalizedConstantSelfdualOfNativeShiftedModel j X q)
  intro f
  obtain ⟨r, hr⟩ := Submission.Obl.hs304_verdier_sphere_line.realConstantComplex_endo_eq_smul
    X.top f.hom
  exact ⟨r, ObjectProperty.hom_ext _ hr⟩

end
end Submission.Obl.hs304_local_verdier_theory_exists
