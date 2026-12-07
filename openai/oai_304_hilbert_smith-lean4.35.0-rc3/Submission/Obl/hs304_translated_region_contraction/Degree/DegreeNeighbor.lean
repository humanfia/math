-- Adapted from this LOT tree, o242 (hs304_translated_pole_localization_data), branch x1196
-- at e6f20f1f, file DegreeNeighbor.lean; only the namespace and module paths are changed.
-- Credits of that file, if any, follow.
import Submission.Obl.hs304_translated_region_contraction.Degree.IntegerDuality
import Submission.Obl.hs304_translated_region_contraction.Degree.NeighborCancellation
import Submission.Obl.hs304_translated_region_contraction.Degree.NativeWittEquivalence
import Submission.Obl.hs304_open_core_image_duality.FunctorComparisons
import Submission.Lib.HS304CategoricalForms.TriangularComposition

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_translated_region_contraction

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.Pretriangulated.Opposite
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304TranslatedDuality
open Submission.Lib.HS304WittBridge.Witt.SharedBridge

noncomputable section

universe v u

variable {C : Type u} [Category.{v} C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C] [Pretriangulated C]

def identityNativeExact (D : Duality C) : ExactDualityFunctor D D := by
  let F := Submission.Obl.hs304_open_core_image_duality.identityDualityFunctor D
  letI : F.functor.CommShift ℤ := inferInstanceAs ((𝟭 C).CommShift ℤ)
  letI : F.functor.Additive := inferInstanceAs (𝟭 C).Additive
  have hF : letI : (parentDuality D).functor.CommShift ℤ := D.commShift
      (parentFunctor F).Exact := by
    letI : (parentDuality D).functor.CommShift ℤ := D.commShift
    letI : (Submission.Lib.HS304CategoricalForms.DualityFunctor.identity
        (parentDuality D)).functor.CommShift ℤ := inferInstanceAs ((𝟭 C).CommShift ℤ)
    change (Submission.Lib.HS304CategoricalForms.DualityFunctor.identity
      (parentDuality D)).Exact
    exact Submission.Lib.HS304CategoricalForms.DualityFunctor.identity_exact (parentDuality D)
  exact nativeExactOfCategoricalExact F hF

theorem nativeFunctor_cast_index {I : Type*} (A B : I → Duality C)
    {i j : I} (h : i = j) (F : ExactDualityFunctor (A i) (B i)) :
    (cast (congrArg (fun k => ExactDualityFunctor (A k) (B k)) h) F).functor =
      F.functor := by
  cases h
  rfl

namespace ExactDualityData

/-- The actual neighboring duality in degree r is exactly equivalent to
the selected degree r-1, through the identity on the carrier category. -/
def degreeNeighborFunctor (D : ExactDualityData C) : ∀ r : ℤ,
    ExactDualityFunctor (neighborDuality (D.degree r).duality (D.degree r).exact)
      (D.degree (r - 1)).duality
  | .ofNat 0 => identityNativeExact _
  | .ofNat (n + 1) => by
      have hr : (Int.ofNat (n + 1) - 1) = Int.ofNat n := by
        change (n : ℤ) + 1 - 1 = (n : ℤ)
        omega
      rw [hr]
      exact backwardNeighborCancellation (D.backwardIterate n).duality
        (D.backwardIterate n).exact
  | .negSucc n => by
      have hr : Int.negSucc n - 1 = Int.negSucc (n + 1) := by omega
      rw [hr]
      exact identityNativeExact _

theorem degreeNeighborFunctor_underlying (D : ExactDualityData C) (r : ℤ) :
    (D.degreeNeighborFunctor r).functor = 𝟭 C := by
  cases r with
  | ofNat n =>
      cases n with
      | zero => rfl
      | succ n =>
          simp only [degreeNeighborFunctor]
          have hr : (Int.ofNat (n + 1) - 1) = Int.ofNat n := by
            change (n : ℤ) + 1 - 1 = (n : ℤ)
            omega
          simpa only [eq_mpr_eq_cast, backwardNeighborCancellation_underlying] using
            nativeFunctor_cast_index
              (fun _ : ℤ => neighborDuality (D.degree (Int.ofNat (n + 1))).duality
                (D.degree (Int.ofNat (n + 1))).exact)
              (fun r : ℤ => (D.degree r).duality) hr.symm
              (backwardNeighborCancellation (D.backwardIterate n).duality
                (D.backwardIterate n).exact)
  | negSucc n => rfl

variable [HasBinaryBiproducts C]

/-- Integral degree reindexing for the native localization boundary. -/
def degreeNeighborWittEquivalence (D : ExactDualityData C) (r : ℤ) :
    WittGroup (neighborDuality (D.degree r).duality (D.degree r).exact) ≃+
      WittGroup (D.degree (r - 1)).duality := by
  letI : (D.degreeNeighborFunctor r).functor.IsEquivalence := by
    rw [D.degreeNeighborFunctor_underlying]
    infer_instance
  exact nativeWittEquivalence (D.degreeNeighborFunctor r)

end ExactDualityData

end

end Submission.Obl.hs304_translated_region_contraction
