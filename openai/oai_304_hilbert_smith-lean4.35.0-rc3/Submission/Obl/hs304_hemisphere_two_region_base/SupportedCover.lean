-- Copied for o258 from this LOT tree, obligation o252 (hs304_reduced_stage_chain),
-- branch x1223 (sessions x1223/x1298 and, for the files it merged, x1218), file
-- Submission/Obl/hs304_reduced_stage_chain/SupportedCover.lean; only the namespace is renamed.
import Submission.Obl.hs304_hemisphere_two_region_base.Native
import Submission.Obl.hs304_hemisphere_two_region_base.NativeCoverSquare
import Submission.Obl.hs304_hemisphere_two_region_base.SphereCofinalityBridge

set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_hemisphere_two_region_base

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs
open Submission.Lib.HS304PoleRowInputs Submission.Lib.HS304SemialgebraicWitt
open Submission.Lib.HS304CharacterLattice

noncomputable section

local instance supportedCoverTests (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X

variable {j : ℕ} (T : Geometry j) (hT : SemialgebraicDuality T)

/-- Exactness of the specified restricted native degree duality. -/
theorem nativeDuality_exact (s : Bool) (W : Set (TestSpace.sphere (2 * j + 3)).top) (m : ℕ) :
    (nativeDuality T hT s W m).IsExact := by
  let I := nativeInclusion T hT s W m
  letI : I.functor.Full := inferInstanceAs (nativeProp (2 * j + 3) s W).ι.Full
  letI : I.functor.Faithful := inferInstanceAs (nativeProp (2 * j + 3) s W).ι.Faithful
  exact native_exact_of_full_faithful I (degreeDuality_exact T m _)

/-- An additional ambient support condition inside a fixed supported native category. -/
def furtherNativeSupport (s : Bool) (W U : Set (TestSpace.sphere (2 * j + 3)).top) :
    ObjectProperty (NativeCat j s W) := fun A => CompactSupportIn U A.obj.obj

local instance furtherNativeSupportTriangulated (s : Bool)
    (W U : Set (TestSpace.sphere (2 * j + 3)).top) :
    (furtherNativeSupport (j := j) s W U).IsTriangulated :=
  cofinalCoreFurtherTriangulated _ _ _ _

local instance furtherNativeSupportIso (s : Bool)
    (W U : Set (TestSpace.sphere (2 * j + 3)).top) :
    (furtherNativeSupport (j := j) s W U).IsClosedUnderIsomorphisms := by
  change (cofinalCoreFurther (2 * j + 3) s W U).IsClosedUnderIsomorphisms
  letI : (CompactSupportIn U).IsStableUnderRetracts := cofinalSupportRetracts _ U
  exact coreFurtherSupport_iso _ _ _ _

/-- Every neighboring native duality preserves the additional support. -/
theorem furtherNativeSupport_dual (s : Bool)
    (W U : Set (TestSpace.sphere (2 * j + 3)).top) (m : ℕ)
    (A : NativeCat j s W) (hA : furtherNativeSupport (j := j) s W U A) :
    furtherNativeSupport (j := j) s W U ((nativeDuality T hT s W m).obj A) :=
  (nativeProp_dual T hT s U m A.obj ⟨A.property.1, hA⟩).2

/-- The actual semialgebraic-to-continuous exact inclusion on a supported native category. -/
def supportedNativeFunctor (W : Set (TestSpace.sphere (2 * j + 3)).top) (m : ℕ) :
    ExactDualityFunctor (nativeDuality T hT true W m) (nativeDuality T hT false W m) :=
  nativeNested T hT (nativeProp_mono (sphereObjects_true_le_false _) (Set.Subset.refl W)) m

/-- The actual supported comparison, before reducing by its point augmentation. -/
def supportedNativeComparison (W : Set (TestSpace.sphere (2 * j + 3)).top) (m : ℕ) : Comparison.{1} :=
  nativeComparison (supportedNativeFunctor T hT W m)

/-- Apply frozen cofinality to the canonical cover functor of the actual
supported native categories in any neighboring degree. -/
theorem supportedNativeCoverCofinality (cofinality : NativeOpenCoverCofinality)
    (s : Bool) (U V W : TopologicalSpace.Opens (TestSpace.sphere (2 * j + 3)).top)
    (hcover : U ⊔ V = W) (m : ℕ) :
    let G := Verdier.nativeCoverFunctor (nativeDuality T hT s W m)
      (nativeDuality_exact T hT s W m) (furtherNativeSupport (j := j) s W U) (furtherNativeSupport (j := j) s W V)
      (furtherNativeSupport_dual T hT s W U m) (furtherNativeSupport_dual T hT s W V m)
    G.functor.Full ∧ G.functor.Faithful ∧
      ∀ Y, ∃ X, Nonempty (Retract Y (G.functor.obj X)) := by
  let D := nativeDuality T hT s W m
  let P := furtherNativeSupport (j := j) s W U
  let Q := furtherNativeSupport (j := j) s W V
  let hP := furtherNativeSupport_dual T hT s W U m
  let hQ := furtherNativeSupport_dual T hT s W V m
  let G := Verdier.nativeCoverFunctor D (nativeDuality_exact T hT s W m) P Q hP hQ
  have hcof : CoverCofinal (NativeCat j s W) P Q :=
    sphereCoreCoverCofinal cofinality (2 * j + 3) s U V W hcover
  exact hcof
    (P.inverseImage Q.ι).trW.Localization P.trW.Localization
    (P.inverseImage Q.ι).trW.Q P.trW.Q G.functor inferInstance inferInstance
    ⟨Verdier.nativeCoverFunctorFac D (nativeDuality_exact T hT s W m) P Q hP hQ⟩

/-- The genuine dense comparison square for a cover of a supported stage.
All four quotient groups and functors are fixed before doubling is used. -/
def supportedNativeCoverDenseSquare (cofinality : NativeOpenCoverCofinality)
    (doubling : DenseDoubling)
    (U V W : TopologicalSpace.Opens (TestSpace.sphere (2 * j + 3)).top)
    (hcover : U ⊔ V = W) (m : ℕ) :
    DenseSquare
      (nativeComparison (coverSourceComparisonFunctor
        (nativeDuality T hT true W m) (nativeDuality_exact T hT true W m)
        (nativeDuality T hT false W m) (nativeDuality_exact T hT false W m)
        (furtherNativeSupport (j := j) true W U) (furtherNativeSupport (j := j) true W V)
        (furtherNativeSupport (j := j) false W U) (furtherNativeSupport (j := j) false W V)
        (furtherNativeSupport_dual T hT true W U m) (furtherNativeSupport_dual T hT true W V m)
        (furtherNativeSupport_dual T hT false W U m) (furtherNativeSupport_dual T hT false W V m)
        (supportedNativeFunctor T hT W m) (fun _ h => h) (fun _ h => h)))
      (nativeComparison (Verdier.nativeQuotientMap
        (furtherNativeSupport (j := j) true W U) (furtherNativeSupport (j := j) false W U)
        (nativeDuality T hT true W m) (nativeDuality_exact T hT true W m)
        (furtherNativeSupport_dual T hT true W U m)
        (nativeDuality T hT false W m) (nativeDuality_exact T hT false W m)
        (furtherNativeSupport_dual T hT false W U m)
        (supportedNativeFunctor T hT W m) (fun _ h => h))) :=
  nativeCoverDenseSquare
    (nativeDuality T hT true W m) (nativeDuality_exact T hT true W m)
    (nativeDuality T hT false W m) (nativeDuality_exact T hT false W m)
    (furtherNativeSupport (j := j) true W U) (furtherNativeSupport (j := j) true W V)
    (furtherNativeSupport (j := j) false W U) (furtherNativeSupport (j := j) false W V)
    (furtherNativeSupport_dual T hT true W U m) (furtherNativeSupport_dual T hT true W V m)
    (furtherNativeSupport_dual T hT false W U m) (furtherNativeSupport_dual T hT false W V m)
    (supportedNativeFunctor T hT W m) (fun _ h => h) (fun _ h => h) doubling
    (supportedNativeCoverCofinality T hT cofinality true U V W hcover m)
    (supportedNativeCoverCofinality T hT cofinality false U V W hcover m)

end
end Submission.Obl.hs304_hemisphere_two_region_base
