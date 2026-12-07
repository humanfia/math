import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactDual.TransportBiduality
import Submission.Obl.hs304_local_verdier_theory_exists.CoefficientModelBounds
import Submission.Obl.hs304_local_verdier_theory_exists.ComplexBiduality
import Submission.Lib.HS304CompactSourceFunctors.TestTopology

/-! The actual compact-cutoff evaluation supplies the geometric coefficient
input for bounded derived-model descent. No reflexivity assertion is made here.
-/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt
open Submission.Lib.HS304CompactSourceFunctors

noncomputable section

local instance geometricInputT2 (X : TestSpace) : T2Space X.top := testSpace_t2 X
local instance geometricInputLC (X : TestSpace) : LocallyCompactSpace X.top := testSpace_locallyCompact X
local instance geometricInputSC (X : TestSpace) : SecondCountableTopology X.top := testSpace_secondCountable X
local instance geometricInputDerived (X : TestSpace) : HasDerivedCategory (RealSheaf X.top) := derivedChoice X.top

local instance geometricInputRawAdditive (X : TestSpace) :
    (Geometric.rawCompactDualFunctor (K := ℝ) (X := X.top)).Additive :=
  Geometric.rawCompactDualFunctor_additive

local instance geometricInputModelRawAdditive (X : TestSpace) :
    (CompactSectionModels.rawCompactDualFunctor (K := ℝ) (X := X.top)).Additive :=
  CompactSectionModels.rawCompactDualFunctor_additive

/-- The proof-only geometric package and the earlier finite-bound model
use the very same actual section, extension, dual and sheafification operations. -/
def geometricRawFunctorIso (X : TestSpace) :
    Geometric.rawCompactDualFunctor (K := ℝ) (X := X.top) ≅
      CompactSectionModels.rawCompactDualFunctor (K := ℝ) (X := X.top) := Iso.refl _

/-- The concrete weak biduality is the actual compact-cutoff evaluation
transported along sheafification's canonical comparison on flabby sheaves. -/
def actualFlabbyBiduality (X : TestSpace) :
    Submission.Lib.HS304CategoricalForms.Biduality (Geometric.FlasqueSheaf ℝ X.top) :=
  Geometric.rawFlasqueCompactBiduality

theorem actualFlabbyBiduality_additive (X : TestSpace) :
    (actualFlabbyBiduality X).functor.Additive := by
  change (Geometric.rawFlasqueCompactDualEndofunctor (K := ℝ) (X := X.top)).Additive
  dsimp [Geometric.rawFlasqueCompactDualEndofunctor]
  infer_instance

local instance geometricInputFlabbyAdditive (X : TestSpace) :
    (actualFlabbyBiduality X).functor.Additive := actualFlabbyBiduality_additive X

/-- The concrete coefficient class contains every actual injective sheaf. -/
theorem actualFlabby_contains_injectives (X : TestSpace) (F : RealSheaf X.top) [Injective F] :
    Geometric.flasqueSheaves ℝ X.top F :=
  Submission.Obl.hs304_compact_source_bounded.injective_moduleSheaf_isFlasque F

/-- The concrete weak operation has the prescribed raw underlying sheaf functor. -/
def actualFlabbyUnderlyingIso (X : TestSpace) :
    (actualFlabbyBiduality X).functor ⋙ (Geometric.flasqueSheaves ℝ X.top).ι ≅
      (Geometric.flasqueSheaves ℝ X.top).ι.op ⋙
        CompactSectionModels.rawCompactDualFunctor :=
  Functor.isoWhiskerLeft (Geometric.flasqueSheaves ℝ X.top).ι.op (geometricRawFunctorIso X)

/-- The actual compact-cutoff weak dual preserves all bounded-cohomology
flabby cochain models, including those with unbounded terms. -/
theorem actualFlabbyDual_model_bounded
    (X : TestSpace) (N : ℕ) (φ : X.top → (Fin N → ℝ))
    (hφ : Continuous φ) (hinj : Function.Injective φ)
    (K : CochainComplex (Geometric.FlasqueSheaf ℝ X.top) ℤ)
    (hK : DerivedCategory.TStructure.t.bounded
      (DerivedCategory.Q.obj
        (((Geometric.flasqueSheaves ℝ X.top).ι.mapHomologicalComplex (.up ℤ)).obj K))) :
    DerivedCategory.TStructure.t.bounded
      (DerivedCategory.Q.obj
        (((Geometric.flasqueSheaves ℝ X.top).ι.mapHomologicalComplex (.up ℤ)).obj
          ((cochainDual (actualFlabbyBiduality X)).obj (op K)))) :=
  coefficientModelDual_bounded (Geometric.flasqueSheaves ℝ X.top)
    (actualFlabbyBiduality X).functor (actualFlabbyUnderlyingIso X)
    (fun A => A.property) N φ hφ hinj K hK

/-- Actual derived denominators are stable under the SAME concrete
cochain operation whose evaluation is the compact-cutoff evaluation. -/
theorem actualFlabbyDual_model_denominators
    (X : TestSpace) (N : ℕ) (φ : X.top → (Fin N → ℝ))
    (hφ : Continuous φ) (hinj : Function.Injective φ)
    {K L : CochainComplex (Geometric.FlasqueSheaf ℝ X.top) ℤ} (f : K ⟶ L)
    (hf : IsIso (DerivedCategory.Q.map
      (((Geometric.flasqueSheaves ℝ X.top).ι.mapHomologicalComplex (.up ℤ)).map f))) :
    IsIso (DerivedCategory.Q.map
      (((Geometric.flasqueSheaves ℝ X.top).ι.mapHomologicalComplex (.up ℤ)).map
        ((cochainDual (actualFlabbyBiduality X)).map f.op))) :=
  coefficientModelDual_inverts_denominators (Geometric.flasqueSheaves ℝ X.top)
    (actualFlabbyBiduality X).functor (actualFlabbyUnderlyingIso X)
    (fun A => A.property) N φ hφ hinj f hf

private theorem testSpace_coordinate_embedding (X : TestSpace) :
    ∃ (N : ℕ) (φ : X.top → (Fin N → ℝ)), Continuous φ ∧ Function.Injective φ := by
  obtain ⟨N, s, hs, ⟨e⟩⟩ := X.euclidean
  let c := PiLp.homeomorph (2 : ENNReal) (fun _ : Fin N => ℝ)
  exact ⟨N, fun x => c (e x).val,
    c.continuous.comp (continuous_subtype_val.comp e.continuous),
    c.injective.comp (Subtype.val_injective.comp e.injective)⟩

/-- Coordinate-free concrete boundedness input for the model localization. -/
theorem actualFlabbyDual_model_bounded_auto (X : TestSpace)
    (K : CochainComplex (Geometric.FlasqueSheaf ℝ X.top) ℤ)
    (hK : DerivedCategory.TStructure.t.bounded
      (DerivedCategory.Q.obj
        (((Geometric.flasqueSheaves ℝ X.top).ι.mapHomologicalComplex (.up ℤ)).obj K))) :
    DerivedCategory.TStructure.t.bounded
      (DerivedCategory.Q.obj
        (((Geometric.flasqueSheaves ℝ X.top).ι.mapHomologicalComplex (.up ℤ)).obj
          ((cochainDual (actualFlabbyBiduality X)).obj (op K)))) := by
  obtain ⟨N, φ, hφ, hinj⟩ := testSpace_coordinate_embedding X
  exact actualFlabbyDual_model_bounded X N φ hφ hinj K hK

/-- Coordinate-free concrete denominator input for the SAME operation. -/
theorem actualFlabbyDual_model_denominators_auto (X : TestSpace)
    {K L : CochainComplex (Geometric.FlasqueSheaf ℝ X.top) ℤ} (f : K ⟶ L)
    (hf : IsIso (DerivedCategory.Q.map
      (((Geometric.flasqueSheaves ℝ X.top).ι.mapHomologicalComplex (.up ℤ)).map f))) :
    IsIso (DerivedCategory.Q.map
      (((Geometric.flasqueSheaves ℝ X.top).ι.mapHomologicalComplex (.up ℤ)).map
        ((cochainDual (actualFlabbyBiduality X)).map f.op))) := by
  obtain ⟨N, φ, hφ, hinj⟩ := testSpace_coordinate_embedding X
  exact actualFlabbyDual_model_denominators X N φ hφ hinj f hf

end
end Submission.Obl.hs304_local_verdier_theory_exists
