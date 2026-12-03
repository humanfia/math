import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactDual.EuclideanDuality
import Submission.Obl.hs304_local_verdier_theory_exists.GeometricNativeConstants

/-! The Euclidean native object model on the literal whole-space test carrier.
The homeomorphism transport keeps the entire native compact-cohomology diagram. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt
open CategoryTheory.Pretriangulated.Opposite
noncomputable section

local instance wholeGeometricChoice (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance wholeGeometricModuleChoice : HasDerivedCategory (ModuleCat.{0} ℝ) :=
  HasDerivedCategory.standard _
local instance wholeGeometricTestT2 (X : TestSpace) : T2Space X.top :=
  Submission.Lib.HS304CompactSourceFunctors.testSpace_t2 X
local instance wholeGeometricDualAdditive (j : ℕ) (X : TestSpace) :
    (actualNormalizedBoundedDerivedBiduality j X).functor.Additive :=
  actualNormalizedBoundedDerivedBiduality_additive j X
local instance wholeGeometricDualShift (j : ℕ) (X : TestSpace) :
    (actualNormalizedBoundedDerivedBiduality j X).functor.CommShift ℤ :=
  actualNormalizedBoundedDerivedCommShift j X
local instance wholeGeometricPlusDualAdditive (j : ℕ) (X : TestSpace) :
    (boundedPlusBiduality (RealSheaf X.top)
      (actualNormalizedBoundedDerivedBiduality j X)).functor.Additive :=
  boundedPlusBidualityAdditive _ _

/-- Recognize the native constant dual on any specified Euclidean carrier,
using actual compact-cohomology corestrictions under its homeomorphism. -/
def nativeConstantDualOfEuclideanHomeomorph (n : ℕ) (X : TopCat.{0}) [T2Space X]
    (e : X ≃ₜ Geometric.Dimension.Hemisphere.E n) :
    Geometric.rawDerivedCompactDual.obj (op (Geometric.locallyConstantComplex X)) ≅
      (DerivedCategory.singleFunctor (RealSheaf X) (-(n : ℤ))).obj (realConstant X) := by
  let t : X ≅ TopCat.of (Geometric.Dimension.Hemisphere.E n) := TopCat.isoOfHomeo e
  let f := t.hom
  let g := t.inv
  apply Geometric.rawDerivedCompactDualConstantSingleIso _ (-(n : ℤ))
  · rw [neg_neg]
    convert (Geometric.Dimension.constantCompactHomeoDiagramIso
        (X := X) (Y := TopCat.of (Geometric.Dimension.Hemisphere.E n)) e (n : ℤ)).app ⊤ ≪≫
        Geometric.Dimension.euclideanCompactTopIso n using 1 <;> rfl
  · intro x V hxV
    let V' := (Opens.map g).obj V
    have hxV' : e x ∈ V' := by
      change e.symm (e x) ∈ V
      simpa using hxV
    obtain ⟨U, hxU, hUV, hU⟩ :=
      Geometric.euclideanConstantCorestrictionsBasis_isIso n (e x) V' hxV'
    refine ⟨(Opens.map f).obj U, hxU, ?_, ?_⟩
    · intro z hz
      have hz' := hUV hz
      change e.symm (e z) ∈ V at hz'
      simpa using hz'
    · rw [neg_neg]
      convert (NatIso.isIso_map_iff (Geometric.Dimension.constantCompactHomeoDiagramIso
          (X := X) (Y := TopCat.of (Geometric.Dimension.Hemisphere.E n)) e (n : ℤ))
          (homOfLE (show U ≤ ⊤ from le_top))).mpr hU using 1 <;> rfl
  · intro s hs x V hxV
    let V' := (Opens.map g).obj V
    have hxV' : e x ∈ V' := by
      change e.symm (e x) ∈ V
      simpa using hxV
    obtain ⟨U, hxU, hUV, hU⟩ :=
      Geometric.euclideanConstantCompactLocalVanishing n (-s) (by omega) (e x) V' hxV'
    refine ⟨(Opens.map f).obj U, hxU, ?_, ?_⟩
    · intro z hz
      have hz' := hUV hz
      change e.symm (e z) ∈ V at hz'
      simpa using hz'
    · exact hU.of_iso
        ((Geometric.Dimension.constantCompactHomeoDiagramIso
          (X := X) (Y := TopCat.of (Geometric.Dimension.Hemisphere.E n)) e (-s)).app U)

/-- The same carrier transport uses the frozen sheafification constant. -/
def nativeRealConstantDualOfEuclideanHomeomorph (n : ℕ) (X : TopCat.{0}) [T2Space X]
    (e : X ≃ₜ Geometric.Dimension.Hemisphere.E n) :
    Geometric.rawDerivedCompactDual.obj (op (realConstantComplex X)) ≅
      (DerivedCategory.singleFunctor (RealSheaf X) (-(n : ℤ))).obj (realConstant X) :=
  (Geometric.rawDerivedCompactDual.mapIso
    (Geometric.Dimension.realConstantComplexLocallyConstantIso X).op).symm ≪≫
      nativeConstantDualOfEuclideanHomeomorph n X e

/-- The native shifted constant model on the EXACT whole-Euclidean test
space used by the finite-normalization field, with no geometric premise. -/
def actualWholeEuclideanNativeShiftedModel (j : ℕ) :
    let X := TestSpace.euclideanOpen (2 * j + 3) ⊤
    (((boundedRawDerivedCompactDual X).obj (op (actualBoundedConstant X))).obj).obj ≅
      (realConstantComplex X.top).obj⟦(2 * (j : ℤ) + 3)⟧ := by
  let n : ℕ := 2 * j + 3
  let X := TestSpace.euclideanOpen n ⊤
  let e : X.top ≃ₜ Geometric.Dimension.Hemisphere.E n := Homeomorph.Set.univ _
  let q := nativeRealConstantDualOfEuclideanHomeomorph n X.top e
  let s := ((DerivedCategory.singleFunctors (RealSheaf X.top)).shiftIso
    (n : ℤ) (-(n : ℤ)) 0 (by omega)).app (realConstant X.top)
  let a : (((boundedRawDerivedCompactDual X).obj (op (actualBoundedConstant X))).obj).obj ≅
      Geometric.rawDerivedCompactDual.obj (op (realConstantComplex X.top)) := Iso.refl _
  let b := (DerivedCategory.Plus.singleFunctorιIso (RealSheaf X.top) 0).app
    (realConstant X.top)
  have hn : (n : ℤ) = 2 * (j : ℤ) + 3 := by simp [n]
  change (((boundedRawDerivedCompactDual X).obj (op (actualBoundedConstant X))).obj).obj ≅
    (realConstantComplex X.top).obj⟦(2 * (j : ℤ) + 3)⟧
  rw [← hn]
  exact a ≪≫ q ≪≫ s.symm ≪≫
    (shiftFunctor (DerivedCategory (RealSheaf X.top)) (n : ℤ)).mapIso b.symm

/-- Actual normalized self-duality of the whole Euclidean real constant. -/
def actualWholeEuclideanConstantSelfdual (j : ℕ) :
    let X := TestSpace.euclideanOpen (2 * j + 3) ⊤
    actualBoundedConstant X ≅
      (boundedPlusBiduality (RealSheaf X.top)
        (actualNormalizedBoundedDerivedBiduality j X)).obj (actualBoundedConstant X) :=
  actualNormalizedConstantSelfdualOfNativeShiftedModel j _ (actualWholeEuclideanNativeShiftedModel j)

/-- The literal whole-space constant is a symmetric form for one global
evaluation sign, with all geometric and scalar inputs discharged. -/
theorem actualWholeEuclideanConstantFormUpToSign (j : ℕ) :
    let X := TestSpace.euclideanOpen (2 * j + 3) ⊤
    let D := boundedPlusBiduality (RealSheaf X.top) (actualNormalizedBoundedDerivedBiduality j X)
    (∃ A : D.Form, A.obj = actualBoundedConstant X) ∨
      (∃ A : (negatedBiduality D).Form, A.obj = actualBoundedConstant X) := by
  let X := TestSpace.euclideanOpen (2 * j + 3) ⊤
  letI : PreconnectedSpace X.top := by
    change PreconnectedSpace ↥(Set.univ : Set (EuclideanSpace ℝ (Fin (2 * j + 3))))
    exact Subtype.preconnectedSpace isPreconnected_univ
  exact actualNormalizedConstant_form_up_to_sign_of_native_shifted_model
    j X (actualWholeEuclideanNativeShiftedModel j)

end
end Submission.Obl.hs304_local_verdier_theory_exists
