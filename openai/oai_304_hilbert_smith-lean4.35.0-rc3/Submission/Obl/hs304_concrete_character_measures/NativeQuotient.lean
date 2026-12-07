-- Reused from LOT o166, session x0614, commit e93eb20, Submission/Obl/hs304_concrete_character_measures/NativeQuotient.lean.
import Submission.Obl.hs304_concrete_character_measures.VerdierQuotientDuality
import Submission.Lib.HS304WittBridge
import Submission.Obl.hs304_concrete_character_measures.DualSupport

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

/-!
# The native quotient of a geometric test category

For a geometric theory `T`, a test space `X` and an open `U ⊆ X`, the Verdier quotient of
the actual test category by `supportIn T X U` carries the duality induced from `T.duality X`
(`Submission.Obl.hs304_concrete_character_measures.VerdierWitt.quotDuality`), recorded here in the `HS304SheafWitt`
format, together with the quotient functor as an exact duality functor and the induced map
on the integral Witt groups. Only the bijectivity of that map is not asserted.
-/

namespace Submission.Obl.hs304_concrete_character_measures

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TopologicalSpace
open CategoryTheory.Pretriangulated.Opposite
open Submission.Lib.HS304SheafWitt
open scoped Submission.Lib.HS304CategoricalForms.Duality
open scoped Submission.Obl.hs304_concrete_character_measures.VerdierWitt
open scoped Submission.Lib.HS304WittBridge.Witt.SharedBridge

noncomputable section

local instance nativeQuotientLocal1 (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance nativeQuotientLocal2 (X : TopCat.{0}) : (testObjects X).IsTriangulated := testObjects_triangulated X

variable {j : ℕ} (T : Geometry j) (X : TestSpace) (U : Opens X.top)

local instance nativeSupportTriangulated : (supportIn T X U).IsTriangulated :=
  supportIn_isTriangulated T X U

/-- The geometric duality in the categorical-forms format. -/
abbrev catDuality : Submission.Lib.HS304CategoricalForms.Duality (TestCategory X.top) :=
  Submission.Lib.HS304WittBridge.Witt.SharedBridge.parentDuality (T.duality X)

local instance catDuality_exact : (catDuality T X).Exact :=
  Submission.Lib.HS304WittBridge.Witt.SharedBridge.parentDuality_exact (T.duality X) (T.exact X)

theorem supportIn_dual' : ∀ A, supportIn T X U A → supportIn T X U ((catDuality T X).obj A) :=
  fun _ hA => supportIn_dual T X U hA

/-- The induced duality on the Verdier quotient, categorical-forms format. -/
abbrev nativeCatDuality :=
  Submission.Obl.hs304_concrete_character_measures.VerdierWitt.quotDuality (supportIn T X U) (catDuality T X)
    (supportIn_dual' T X U)

/-- The induced duality on the Verdier quotient, in the shared sheaf/Witt format. -/
def nativeDuality : Submission.Lib.HS304SheafWitt.Duality (supportIn T X U).trW.Localization where
  functor := (nativeCatDuality T X U).functor
  bidual := (nativeCatDuality T X U).bidual
  coherence := (nativeCatDuality T X U).coherence
  additive := inferInstanceAs (nativeCatDuality T X U).functor.Additive
  commShift := inferInstanceAs ((nativeCatDuality T X U).functor.CommShift ℤ)

theorem nativeDuality_isExact : (nativeDuality T X U).IsExact := by
  have hE : (nativeCatDuality T X U).Exact := inferInstance
  refine ⟨fun Tr hTr => ?_, fun Tr => ?_⟩
  · exact (nativeCatDuality T X U).dualTriangle_distinguished Tr hTr
  · exact hE.bidual Tr

/-- The quotient functor as an exact duality-preserving functor. -/
abbrev nativeProjection : ExactDualityFunctor (T.duality X) (nativeDuality T X U) where
  functor := (supportIn T X U).trW.Q
  comparison := (Submission.Obl.hs304_concrete_character_measures.VerdierWitt.quotFunctor (supportIn T X U) (catDuality T X)
    (supportIn_dual' T X U)).comparison
  coherent := (Submission.Obl.hs304_concrete_character_measures.VerdierWitt.quotFunctor (supportIn T X U) (catDuality T X)
    (supportIn_dual' T X U)).coherent
  additive := inferInstance
  commShift := inferInstance
  distinguished := fun Tr hTr => (supportIn T X U).trW.Q.map_distinguished Tr hTr
  comparisonShift := by
    change NatTrans.CommShift (Submission.Obl.hs304_concrete_character_measures.VerdierWitt.quotDualFac (supportIn T X U)
      (catDuality T X) (supportIn_dual' T X U)).inv ℤ
    infer_instance

theorem nativeProjection_functor :
    (nativeProjection T X U).functor = (supportIn T X U).trW.Q := rfl

/-- The induced map on the integral Witt groups. -/
def nativeWittMap : WittGroup (T.duality X) →+ WittGroup (nativeDuality T X U) :=
  Submission.Lib.HS304WittBridge.Witt.SharedBridge.mapSharedWittGroup (T.exact X)
    (nativeDuality_isExact T X U) (nativeProjection T X U)

theorem nativeWittMap_class (A : (T.duality X).Form) :
    nativeWittMap T X U (wittClass (T.duality X) A) =
      wittClass (nativeDuality T X U) ((nativeProjection T X U).toDualityFunctor.mapForm A) :=
  Submission.Lib.HS304WittBridge.Witt.SharedBridge.mapSharedWittGroup_wittClass _ _ _ A

/-- The native quotient functor is a localization at the accepted one-sided support. -/
theorem nativeProjection_isLocalization :
    (nativeProjection T X U).functor.IsLocalization
      (Submission.Lib.HS304SphereWittInputs.openSupport X (openTestSpace X U)
        (openTestInclusion X U)).trW := by
  rw [nativeProjection_functor, ← supportIn_trW_eq T X U]
  infer_instance

/-- Given the shared Witt localization theorem, the native class map is bijective for a
nonempty contractible open set. -/
theorem nativeWittMap_bijective
    (hW : Submission.Lib.HS304SphereWittInputs.OpenWittLocalization T)
    (hne : (U : Set X.top).Nonempty) (hc : ContractibleSpace U) :
    Function.Bijective (nativeWittMap T X U) :=
  (hW X (openTestSpace X U) (openTestInclusion X U) (openTestInclusion_isOpenEmbedding X U)
    (supportIn T X U).trW.Localization (nativeDuality T X U) (nativeDuality_isExact T X U)
    (nativeProjection T X U) (nativeProjection_isLocalization T X U) (nativeWittMap T X U)
    (nativeWittMap_class T X U)).2 hne.to_subtype hc

end

end Submission.Obl.hs304_concrete_character_measures
