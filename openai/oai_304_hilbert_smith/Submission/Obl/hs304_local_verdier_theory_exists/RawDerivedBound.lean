-- Adapted from this LOT tree, o180, session x0660, commit
-- 14b55e2317c5203dac93e6e253d5756baf8bd198,
-- Submission/Obl/hs304_local_verdier_construction/RawDerivedBound.lean.
import Submission.Obl.hs304_local_verdier_theory_exists.RawDualBound
import Submission.Obl.hs304_local_verdier_theory_exists.RawDualModels.NativeDerived
import Submission.Obl.hs304_compact_source_bounded.BoundedClosure
import Submission.Lib.HS304CompactSourceFunctors.TestTopology
import Mathlib.CategoryTheory.Whiskering

/-! Actual native derived compact duality preserves bounded objects. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open CategoryTheory.Pretriangulated.Opposite
open Submission.Lib.HS304SheafWitt
open Submission.Obl.hs304_compact_source_bounded
open CompactSectionModels

noncomputable section

local instance nativeBoundDerivedChoice (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X

local instance nativeBoundRawAdditive {X : TopCat.{0}} [T2Space X] :
    (rawCompactDualFunctor (K := ℝ) (X := X)).Additive := rawCompactDualFunctor_additive

local instance nativeBoundTestT2 (X : TestSpace) : T2Space X.top :=
  Submission.Lib.HS304CompactSourceFunctors.testSpace_t2 X

local instance nativeBoundTestLCH (X : TestSpace) : LocallyCompactSpace X.top :=
  Submission.Lib.HS304CompactSourceFunctors.testSpace_locallyCompact X

local instance nativeBoundTestSecondCountable (X : TestSpace) : SecondCountableTopology X.top :=
  Submission.Lib.HS304CompactSourceFunctors.testSpace_secondCountable X

/-- An actual bounded derived sheaf has native derived compact dual in
the interval obtained from the finite compact-section dimension bound. -/
theorem rawDerivedCompactDual_bounds
    {X : TopCat.{0}} [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    (N : ℕ) (φ : X → (Fin N → ℝ)) (hφ : Continuous φ) (hinj : Function.Injective φ)
    (A : Ambient X) (a b : ℤ) [A.IsGE a] [A.IsLE b] :
    ((rawDerivedCompactDual (X := X)).obj (op A)).IsGE (-(b + (N : ℤ) + 2)) ∧
      ((rawDerivedCompactDual (X := X)).obj (op A)).IsLE (-a) := by
  obtain ⟨I, hI, ⟨e⟩⟩ := DerivedCategory.Plus.exists_injective_nonempty_iso A a
  let J := (InjectiveObject.ι (RealSheaf X)).mapCochainComplexPlus.obj I
  have hJinj (n : ℤ) : Injective (J.obj.X n) := by
    change Injective ((InjectiveObject.ι (RealSheaf X)).obj (I.obj.X n))
    exact (I.obj.X n).property
  have hfl (n : ℤ) : (J.obj.X n).IsFlasque :=
    injective_moduleSheaf_isFlasque _
  have hJge : J.obj.IsStrictlyGE a := by
    dsimp [J, Functor.mapCochainComplexPlus]
    infer_instance
  have hAle : A.obj.IsLE b := (DerivedCategory.Plus.isLE_ι_obj_iff A b).mpr inferInstance
  have hJle : J.obj.IsLE b :=
    (DerivedCategory.isLE_Q_obj_iff J.obj b).mp
      (DerivedCategory.TStructure.t.isLE_of_iso
        ((DerivedCategory.Plus.ι.mapIso e).symm) b)
  let d : (rawDerivedCompactDual (X := X)).obj (op A) ≅
      DerivedCategory.Q.obj (rawCompactDualComplex J.obj) :=
    (rawDerivedCompactDual (X := X)).mapIso e.op ≪≫
      totalContravariantDerivedOnInjectiveComplexIso rawCompactDualFunctor J
  have hlow := rawCompactDualComplex_Q_isGE_of_isLE N φ hφ hinj J.obj hfl b
  have hhigh := rawCompactDualComplex_Q_isLE_of_isStrictlyGE J.obj a
  exact ⟨DerivedCategory.TStructure.t.isGE_of_iso d.symm _,
    DerivedCategory.TStructure.t.isLE_of_iso d.symm _⟩

/-- The same native total derived compact dual takes every bounded
derived sheaf on a test space into the full native bounded category. -/
theorem rawDerivedCompactDual_bounded (X : TestSpace) (A : Ambient X.top)
    (hA : boundedAbove X.top A) :
    DerivedCategory.TStructure.t.bounded
      ((rawDerivedCompactDual (X := X.top)).obj (op A)) := by
  obtain ⟨N, s, hs, ⟨e⟩⟩ := X.euclidean
  let c := PiLp.homeomorph (2 : ENNReal) (fun _ : Fin N => ℝ)
  let φ : X.top → (Fin N → ℝ) := fun x => c (e x).val
  have hφ : Continuous φ :=
    c.continuous.comp (continuous_subtype_val.comp e.continuous)
  have hinj : Function.Injective φ :=
    c.injective.comp (Subtype.val_injective.comp e.injective)
  obtain ⟨a, ha⟩ := A.property
  have hAge : A.IsGE a := (DerivedCategory.Plus.isGE_ι_obj_iff A a).mp ha
  obtain ⟨b, hb⟩ := hA
  obtain ⟨hlow, hhigh⟩ := rawDerivedCompactDual_bounds N φ hφ hinj A a b
  exact ⟨⟨-(b + (N : ℤ) + 2), hlow⟩, ⟨-a, hhigh⟩⟩

local instance nativeBoundedTriangulated (X : TestSpace) :
    (boundedAbove X.top).IsTriangulated := boundedAbove_triangulated X.top

/-- Lift the actual native raw dual of a bounded object into D^+. -/
def rawDerivedCompactDualPlusOnBounded (X : TestSpace) :
    ((boundedAbove X.top).FullSubcategory)ᵒᵖ ⥤ Ambient X.top :=
  DerivedCategory.TStructure.t.plus.lift
    ((boundedAbove X.top).ι.op ⋙ rawDerivedCompactDual)
    (fun A => (rawDerivedCompactDual_bounded X A.unop.obj A.unop.property).1)

/-- The native raw derived compact dual, restricted to the actual bounded
full subcategory. No reflexivity is assumed in this definition. -/
def boundedRawDerivedCompactDual (X : TestSpace) :
    ((boundedAbove X.top).FullSubcategory)ᵒᵖ ⥤ (boundedAbove X.top).FullSubcategory :=
  (boundedAbove X.top).lift (rawDerivedCompactDualPlusOnBounded X) (fun A => by
    obtain ⟨b, hb⟩ := (rawDerivedCompactDual_bounded X A.unop.obj A.unop.property).2
    exact ⟨b, (DerivedCategory.Plus.isLE_ι_obj_iff _ b).mp hb⟩)

/-- This restriction is literally the same functor in the full native
derived category, rather than a replacement with isomorphic values. -/
def boundedRawDerivedCompactDualUnderlying (X : TestSpace) :
    boundedRawDerivedCompactDual X ⋙ (boundedAbove X.top).ι ⋙ DerivedCategory.Plus.ι ≅
      (boundedAbove X.top).ι.op ⋙ rawDerivedCompactDual := Iso.refl _

/-- The normalization used for local theory, with the same actual raw
derived functor and the prescribed shift by minus the ambient odd dimension. -/
def normalizedBoundedCompactDual (j : ℕ) (X : TestSpace) :
    ((boundedAbove X.top).FullSubcategory)ᵒᵖ ⥤ (boundedAbove X.top).FullSubcategory :=
  boundedRawDerivedCompactDual X ⋙ shiftFunctor _ (-(2 * j + 3 : ℤ))

/-- Normalization retains the specified actual derived operation and
the native ambient shift. -/
def normalizedBoundedCompactDualUnderlying (j : ℕ) (X : TestSpace) :
    normalizedBoundedCompactDual j X ⋙ (boundedAbove X.top).ι ⋙ DerivedCategory.Plus.ι ≅
      (boundedAbove X.top).ι.op ⋙ rawDerivedCompactDual ⋙
        shiftFunctor (DerivedCategory (RealSheaf X.top)) (-(2 * j + 3 : ℤ)) :=
  Functor.isoWhiskerLeft (boundedRawDerivedCompactDual X)
      (((boundedAbove X.top).ι ⋙ DerivedCategory.Plus.ι).commShiftIso (-(2 * j + 3 : ℤ))) ≪≫
    Functor.isoWhiskerRight (boundedRawDerivedCompactDualUnderlying X)
      (shiftFunctor (DerivedCategory (RealSheaf X.top)) (-(2 * j + 3 : ℤ)))

section Exactness

variable (X : TestSpace) [(rawDerivedCompactDual (X := X.top)).CommShift ℤ]

/-- A shift structure on the native derived operation induces the unique
one compatible with the literal bounded inclusion. -/
@[instance_reducible] def boundedRawDerivedCompactDualCommShift :
    (boundedRawDerivedCompactDual X).CommShift ℤ :=
  Functor.CommShift.ofComp (boundedRawDerivedCompactDualUnderlying X) ℤ

local instance nativeBoundedRawCommShift : (boundedRawDerivedCompactDual X).CommShift ℤ :=
  boundedRawDerivedCompactDualCommShift X

local instance nativeBoundedRawUnderlyingCommShift :
    NatTrans.CommShift (boundedRawDerivedCompactDualUnderlying X).hom ℤ :=
  Functor.CommShift.ofComp_compatibility (boundedRawDerivedCompactDualUnderlying X) ℤ

/-- Exactness of the same native raw operation restricts to its bounded
full subcategory, with the specified underlying shift comparison. -/
theorem boundedRawDerivedCompactDual_triangulated
    [(rawDerivedCompactDual (X := X.top)).IsTriangulated] :
    (boundedRawDerivedCompactDual X).IsTriangulated := by
  apply (Functor.isTriangulated_iff_comp_right
    (boundedRawDerivedCompactDualUnderlying X)).mpr
  infer_instance

end Exactness

end
end Submission.Obl.hs304_local_verdier_theory_exists
