-- Adapted from this LOT tree, o176, x0641, f7086f16, NativeQuotient.lean;
-- that file credits o166/x0614, 0f25791, NativeQuotient.lean. The current
-- version imports accepted support and Witt APIs and uses the literal openSupport.
import Submission.Obl.hs304_sphere_unit_degree.VerdierWitt
import Submission.Obl.hs304_sphere_unit_degree.SupportTopology
import Submission.Lib.HS304WittBridge
import Submission.Lib.HS304SemialgebraicWitt.NativeWitt
import Submission.Obl.hs304_open_support_localization_kernel.Support

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_sphere_unit_degree

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TopologicalSpace
open CategoryTheory.Pretriangulated.Opposite
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs
open Submission.Lib.HS304CharacterGeometry Submission.Lib.HS304SemialgebraicWitt
open Submission.Lib.HS304WittBridge.Witt.SharedBridge
open scoped Submission.Lib.HS304CategoricalForms.Duality
open scoped Submission.Obl.hs304_sphere_unit_degree.VerdierWitt
open scoped Submission.Lib.HS304WittBridge.Witt.SharedBridge

noncomputable section

local instance nativeQuotientDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance nativeQuotientTestTriangulated (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X

/-- The frozen one-sided support, with its literal open-subspace inclusion. -/
abbrev nativeSupport (X : TestSpace) (U : Opens X.top) :=
  openSupport X (openSpace X U) (openSpaceInclusion X U)

theorem nativeSupport_isTriangulated (X : TestSpace) (U : Opens X.top) :
    (nativeSupport X U).IsTriangulated :=
  Submission.Obl.hs304_open_support_localization_kernel.openSupport_triangulated
    X (openSpace X U) (openSpaceInclusion X U) (openSpaceInclusion_open X U)

local instance nativeSupportTriangulated (X : TestSpace) (U : Opens X.top) :
    (nativeSupport X U).IsTriangulated := nativeSupport_isTriangulated X U

private theorem injective_of_exact_of_zero {A B C : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (p : A →+ B) (q : B →+ C) (hE : Function.Exact p q) (hz : p = 0) :
    Function.Injective q := by
  intro x y hxy
  apply sub_eq_zero.mp
  have hker : q (x - y) = 0 := by
    rw [map_sub, hxy, sub_self]
  obtain ⟨z, hzx⟩ := (hE (x - y)).mp hker
  rw [← hzx, hz]
  rfl

variable {j : ℕ} (T : Geometry j) (X : TestSpace) (U : Opens X.top)

abbrev catDuality : Submission.Lib.HS304CategoricalForms.Duality (TestCategory X.top) :=
  parentDuality (T.duality X)

local instance nativeCatDualityExact : (catDuality T X).Exact :=
  parentDuality_exact (T.duality X) (T.exact X)

theorem nativeSupport_dual : ∀ A, nativeSupport X U A →
    nativeSupport X U ((catDuality T X).obj A) := by
  intro A hA
  dsimp only [nativeSupport] at hA ⊢
  rw [Submission.Obl.hs304_open_support_localization_kernel.openSupport_eq_coreSupportIn
    X (openSpace X U) (openSpaceInclusion X U) (openSpaceInclusion_open X U).isEmbedding] at hA ⊢
  exact Submission.Obl.hs304_open_core_image_duality.coreSupportIn_dual
    T.localTheory T.duality T.inclusionDuality T.inclusionUnderlying
    X (Set.range (openSpaceInclusion X U)) A hA

abbrev nativeCatDuality :=
  VerdierWitt.quotDuality (nativeSupport X U) (catDuality T X) (nativeSupport_dual T X U)

/-- The actual Verdier quotient carries the induced fixed duality. -/
def nativeDuality : Duality (nativeSupport X U).trW.Localization where
  functor := (nativeCatDuality T X U).functor
  bidual := (nativeCatDuality T X U).bidual
  coherence := (nativeCatDuality T X U).coherence
  additive := inferInstanceAs (nativeCatDuality T X U).functor.Additive
  commShift := inferInstanceAs ((nativeCatDuality T X U).functor.CommShift ℤ)

theorem nativeDuality_isExact : (nativeDuality T X U).IsExact := by
  have hE : (nativeCatDuality T X U).Exact := inferInstance
  exact ⟨fun Tr hTr => (nativeCatDuality T X U).dualTriangle_distinguished Tr hTr,
    fun Tr => hE.bidual Tr⟩

def nativeProjection : ExactDualityFunctor (T.duality X) (nativeDuality T X U) where
  functor := (nativeSupport X U).trW.Q
  comparison := (VerdierWitt.quotFunctor (nativeSupport X U) (catDuality T X)
    (nativeSupport_dual T X U)).comparison
  coherent := (VerdierWitt.quotFunctor (nativeSupport X U) (catDuality T X)
    (nativeSupport_dual T X U)).coherent
  additive := inferInstance
  commShift := inferInstance
  distinguished := fun Tr hTr => (nativeSupport X U).trW.Q.map_distinguished Tr hTr
  comparisonShift := by
    change NatTrans.CommShift (VerdierWitt.quotDualFac (nativeSupport X U)
      (catDuality T X) (nativeSupport_dual T X U)).inv ℤ
    infer_instance

def nativeWittMap : WittGroup (T.duality X) →+ WittGroup (nativeDuality T X U) :=
  nativeMapWittGroup (nativeProjection T X U)

theorem nativeWittMap_class (A : (T.duality X).Form) :
    nativeWittMap T X U (wittClass (T.duality X) A) =
      wittClass (nativeDuality T X U) ((nativeProjection T X U).toDualityFunctor.mapForm A) := rfl

theorem nativeProjection_isLocalization :
    (nativeProjection T X U).functor.IsLocalization (nativeSupport X U).trW := by
  change (nativeSupport X U).trW.Q.IsLocalization (nativeSupport X U).trW
  infer_instance

theorem nativeWittMap_bijective (hW : OpenWittLocalization T)
    (hne : (U : Set X.top).Nonempty) (hc : ContractibleSpace U) :
    Function.Bijective (nativeWittMap T X U) :=
  (hW X (openSpace X U) (openSpaceInclusion X U) (openSpaceInclusion_open X U)
    (nativeSupport X U).trW.Localization (nativeDuality T X U) (nativeDuality_isExact T X U)
    (nativeProjection T X U) (nativeProjection_isLocalization T X U) (nativeWittMap T X U)
    (nativeWittMap_class T X U)).2 hne.to_subtype hc

/-- Detection needs only the kernel half of localization. If the open-source
pushforward vanishes, exactness makes this particular native quotient map
injective, without any assertion about surjectivity. -/
theorem nativeWittMap_injective_of_exact
    (hE : Function.Exact (T.wittPush (openSpace X U) X (openSpaceInclusion X U))
      (nativeWittMap T X U))
    (hz : T.wittPush (openSpace X U) X (openSpaceInclusion X U) = 0) :
    Function.Injective (nativeWittMap T X U) :=
  injective_of_exact_of_zero _ _ hE hz

end

end Submission.Obl.hs304_sphere_unit_degree
