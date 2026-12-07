-- Adapted from this LOT tree, o242 (hs304_translated_pole_localization_data), branch x1196
-- at e6f20f1f, file NativeAssembly.lean; only the namespace and module paths are changed.
-- Credits of that file, if any, follow.
import Submission.Lib.HS304SemialgebraicWitt
import Submission.Lib.HS304WittBridge

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_translated_region_contraction

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt
open Submission.Lib.HS304SphereWittInputs
open Submission.Lib.HS304CharacterLattice
open Submission.Lib.HS304FiniteAlgebra
open Submission.Lib.HS304SemialgebraicWitt

noncomputable section

/-- The general native doubling assertion supplied to the conditional middle
family in the frozen statement. -/
abbrev DenseDoubling : Prop :=
  ∀ (A C : Type 1) [Category.{1} A] [Category.{1} C]
    [Preadditive A] [Preadditive C] [HasShift A ℤ] [HasShift C ℤ]
    [HasZeroObject A] [HasZeroObject C]
    [∀ n : ℤ, (shiftFunctor A n).Additive]
    [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated A] [Pretriangulated C]
    [HasBinaryBiproducts A] [HasBinaryBiproducts C]
    (DA : Duality A) (DC : Duality C) (G : ExactDualityFunctor DA DC),
    G.functor.Full → G.functor.Faithful →
    (∀ Y : C, ∃ X : A, Nonempty (Retract Y (G.functor.obj X))) →
    ∀ q : WittGroup DA →+ WittGroup DC,
    (∀ a : DA.Form, q (wittClass DA a) =
      wittClass DC (G.toDualityFunctor.mapForm a)) → HasExponentBound q 2

section NativeMaps

variable {A B : Type 1} [Category.{1} A] [Category.{1} B]
  [Preadditive A] [Preadditive B] [HasShift A ℤ] [HasShift B ℤ]
  [HasZeroObject A] [HasZeroObject B]
  [∀ n : ℤ, (shiftFunctor A n).Additive]
  [∀ n : ℤ, (shiftFunctor B n).Additive]
  [Pretriangulated A] [Pretriangulated B]
  [HasBinaryBiproducts A] [HasBinaryBiproducts B]
  {DA : Duality A} {DB : Duality B}

/-- A comparison on the actual native form presentations. -/
def nativeComparison (F : ExactDualityFunctor DA DB) : Comparison.{1} where
  source := AddCommGrpCat.of (WittGroup DA)
  target := AddCommGrpCat.of (WittGroup DB)
  map := nativeMapWittGroup F

/-- The two accepted constructions of the native class map agree. -/
theorem nativeMap_eq_sharedMap (hA : DA.IsExact) (hB : DB.IsExact)
    (F : ExactDualityFunctor DA DB) :
    nativeMapWittGroup F =
      Submission.Lib.HS304WittBridge.Witt.SharedBridge.mapSharedWittGroup hA hB F :=
  Submission.Lib.HS304WittBridge.Witt.SharedBridge.mapSharedWittGroup_unique
    hA hB F _ (nativeMapWittGroup_class F)

variable {C : Type 1} [Category.{1} C] [Preadditive C] [HasShift C ℤ]
  [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [HasBinaryBiproducts C] {DC : Duality C}

/-- Composition retains the prescribed pairing comparison, rather than
merely an isomorphism of underlying functors. -/
theorem nativeMap_composition (hA : DA.IsExact) (hB : DB.IsExact) (hC : DC.IsExact)
    (F : ExactDualityFunctor DA DB) (G : ExactDualityFunctor DB DC)
    (K : ExactDualityFunctor DA DC)
    (e : DualityFunctor.CompositionComparison
      F.toDualityFunctor G.toDualityFunctor K.toDualityFunctor) :
    nativeMapWittGroup K = (nativeMapWittGroup G).comp (nativeMapWittGroup F) := by
  rw [nativeMap_eq_sharedMap hA hC K, nativeMap_eq_sharedMap hB hC G,
    nativeMap_eq_sharedMap hA hB F]
  exact Submission.Lib.HS304WittBridge.Witt.SharedBridge.mapSharedWittGroup_composition
    hA hB hC F G K e

end NativeMaps

section NativeSquare

variable {A B C E : Type 1}
  [Category.{1} A] [Category.{1} B] [Category.{1} C] [Category.{1} E]
  [Preadditive A] [Preadditive B] [Preadditive C] [Preadditive E]
  [HasShift A ℤ] [HasShift B ℤ] [HasShift C ℤ] [HasShift E ℤ]
  [HasZeroObject A] [HasZeroObject B] [HasZeroObject C] [HasZeroObject E]
  [∀ n : ℤ, (shiftFunctor A n).Additive]
  [∀ n : ℤ, (shiftFunctor B n).Additive]
  [∀ n : ℤ, (shiftFunctor C n).Additive]
  [∀ n : ℤ, (shiftFunctor E n).Additive]
  [Pretriangulated A] [Pretriangulated B] [Pretriangulated C] [Pretriangulated E]
  [HasBinaryBiproducts A] [HasBinaryBiproducts B]
  [HasBinaryBiproducts C] [HasBinaryBiproducts E]
  {DA : Duality A} {DB : Duality B} {DC : Duality C} {DE : Duality E}

/-- Apply general dense doubling to the actual two horizontal functors of
a coherent square. All four groups remain their native Witt presentations. -/
def nativeDenseSquare (doubling : DenseDoubling)
    (hA : DA.IsExact) (hB : DB.IsExact) (hC : DC.IsExact) (hE : DE.IsExact)
    (left : ExactDualityFunctor DA DB) (right : ExactDualityFunctor DC DE)
    (top : ExactDualityFunctor DA DC) (bottom : ExactDualityFunctor DB DE)
    (diagonal : ExactDualityFunctor DA DE)
    (etop : DualityFunctor.CompositionComparison
      top.toDualityFunctor right.toDualityFunctor diagonal.toDualityFunctor)
    (ebottom : DualityFunctor.CompositionComparison
      left.toDualityFunctor bottom.toDualityFunctor diagonal.toDualityFunctor)
    (htopFull : top.functor.Full) (htopFaithful : top.functor.Faithful)
    (htopDense : ∀ Y : C, ∃ X : A, Nonempty (Retract Y (top.functor.obj X)))
    (hbottomFull : bottom.functor.Full) (hbottomFaithful : bottom.functor.Faithful)
    (hbottomDense : ∀ Y : E, ∃ X : B, Nonempty (Retract Y (bottom.functor.obj X))) :
    DenseSquare (nativeComparison left) (nativeComparison right) where
  sourceMap := nativeMapWittGroup top
  targetMap := nativeMapWittGroup bottom
  comm x := by
    have htop := nativeMap_composition hA hC hE top right diagonal etop
    have hbottom := nativeMap_composition hA hB hE left bottom diagonal ebottom
    exact DFunLike.congr_fun (htop.symm.trans hbottom) x
  sourceBound := doubling A C DA DC top htopFull htopFaithful htopDense
    (nativeMapWittGroup top) (nativeMapWittGroup_class top)
  targetBound := doubling B E DB DE bottom hbottomFull hbottomFaithful hbottomDense
    (nativeMapWittGroup bottom) (nativeMapWittGroup_class bottom)

end NativeSquare

section Endpoint

local instance (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X

local instance {j : ℕ} (T : Geometry j) : (semialgebraicTestObjects T).IsTriangulated :=
  semialgebraicTestObjects_triangulated T

/-- The endpoint comparison has the exact presentation and comparison map
required by the frozen statement. -/
theorem native_endpoint {j : ℕ} (T : Geometry j) (h : SemialgebraicDuality T) :
    ∃ (a : (nativeComparison (semialgebraicExactInclusion T h)).source ≃+
        SemialgebraicWittGroup T)
      (b : (nativeComparison (semialgebraicExactInclusion T h)).target ≃+ sphereGroup T),
      ∀ x, semialgebraicComparison T (a x) =
        b ((nativeComparison (semialgebraicExactInclusion T h)).map x) := by
  refine ⟨semialgebraicWittEquiv T h, AddEquiv.refl _, ?_⟩
  exact DFunLike.congr_fun (semialgebraicWittEquiv_comparison T h)

end Endpoint

end
end Submission.Obl.hs304_translated_region_contraction
