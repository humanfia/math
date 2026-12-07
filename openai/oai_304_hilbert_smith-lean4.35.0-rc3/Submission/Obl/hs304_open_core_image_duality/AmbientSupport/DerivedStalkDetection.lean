-- Adapted from this LOT tree, obligation o169, session x0622, commit 0da4e964171f6b588d2d6abfda488f2485bcc19b;
-- Original source: Submission/Obl/hs304_compact_support_image_duality/AmbientSupport/DerivedStalkDetection.lean. Earlier source credits are retained below.
-- Adapted from this LOT tree, obligation o004, session x0100, commit a4ecfb7d85c4c44649e83bb53e994b929b651e9f;
-- Submission/Lib/HS304ProperSheaves/DerivedStalkDetection.lean. The unadmitted ProperSheaves candidate is copied pending accepted imports.
-- Adapted from: here:o004
import Submission.Obl.hs304_open_core_image_duality.AmbientSupport.CompactCohomologySupport

/-! Actual total derived stalks jointly detect zero objects and isomorphisms. -/

namespace Submission.Obl.hs304_open_core_image_duality.AmbientSupport

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Submission.Lib.HS304SheafCharacters
open scoped Submission.Lib.HS304SheafCharacters
open scoped ZeroObject

section General

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]

/-- Cohomology objects jointly detect zero objects in the actual D+ category. -/
theorem derivedPlus_isZero_iff_homology_isZero (A : DerivedCategory.Plus C) :
    IsZero A ↔ ∀ n : ℤ, IsZero ((DerivedCategory.Plus.homologyFunctor C n).obj A) := by
  refine ⟨fun h n => (DerivedCategory.Plus.homologyFunctor C n).map_isZero h, fun h => ?_⟩
  have : IsIso (0 : A ⟶ 0) := by
    rw [DerivedCategory.Plus.isIso_iff]
    intro n
    exact (h n).isIso
      ((DerivedCategory.Plus.homologyFunctor C n).map_isZero (isZero_zero _)) _
  exact (isZero_zero _).of_iso (asIso (0 : A ⟶ 0))

/-- An exact derived image vanishes exactly when its ordinary exact image
of every cohomology object vanishes. -/
theorem exactDerived_isZero_iff_image_homology
    {D : Type*} [Category* D] [Abelian D] [HasDerivedCategory D] [EnoughInjectives C]
    (F : C ⥤ D) [F.Additive] [F.PreservesHomology] (A : DerivedCategory.Plus C) :
    IsZero (F.rightDerivedFunctorPlus.obj A) ↔
      ∀ n : ℤ, IsZero (F.obj ((DerivedCategory.Plus.homologyFunctor C n).obj A)) := by
  refine ⟨fun h n => exact_image_homology_isZero_of_derived_isZero F A h n, fun h => ?_⟩
  apply (derivedPlus_isZero_iff_homology_isZero (F.rightDerivedFunctorPlus.obj A)).mpr
  intro n
  exact (h n).of_iso (exactDerivedHomologyObjIso F A n).symm

end General

variable {K : Type} [Field K] {X : TopCat.{0}}
    [HasDerivedCategory (TopCat.Sheaf (ModuleCat.{0} K) X)]
    [HasDerivedCategory (ModuleCat.{0} K)]

/-- A bounded-below derived sheaf object is zero exactly when all its actual
total derived stalks are zero; no separation assumption is needed. -/
theorem derivedSheaf_isZero_iff_derivedStalks
    (A : DerivedCategory.Plus (TopCat.Sheaf (ModuleCat.{0} K) X)) :
    IsZero A ↔ ∀ x : X, IsZero ((sheafStalk (K := K) x).rightDerivedFunctorPlus.obj A) := by
  refine ⟨fun h x => (sheafStalk x).rightDerivedFunctorPlus.map_isZero h, fun h => ?_⟩
  apply (derivedPlus_isZero_iff_homology_isZero A).mpr
  intro n
  rw [TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero]
  intro x
  exact exact_image_homology_isZero_of_derived_isZero (sheafStalk (K := K) x) A (h x) n

/-- A morphism in actual D+ sheaves is invertible exactly when all its actual
total derived stalk morphisms are invertible. -/
theorem derivedSheaf_isIso_iff_derivedStalks
    {A B : DerivedCategory.Plus (TopCat.Sheaf (ModuleCat.{0} K) X)} (f : A ⟶ B) :
    IsIso f ↔ ∀ x : X, IsIso ((sheafStalk (K := K) x).rightDerivedFunctorPlus.map f) := by
  refine ⟨fun _ x => by infer_instance, fun h => ?_⟩
  obtain ⟨Z, g, k, hT⟩ := distinguished_cocone_triangle f
  let T := Triangle.mk f g k
  change T ∈ distTriang _ at hT
  have hZ : IsZero Z := by
    apply (derivedSheaf_isZero_iff_derivedStalks Z).mpr
    intro x
    let L := (sheafStalk (K := K) x).rightDerivedFunctorPlus
    exact Triangle.isZero₃_of_isIso₁ (L.mapTriangle.obj T) (L.map_distinguished T hT) (h x)
  exact (T.isZero₃_iff_isIso₁ hT).mp hZ

/-- Compact derived stalk support is exactly a single compact bound for
the stalks of all actual cohomology sheaves. -/
theorem compactDerivedSupport_iff_cohomology_stalks
    (A : DerivedCategory.Plus (TopCat.Sheaf (ModuleCat.{0} K) X)) :
    HasCompactDerivedStalkSupport A ↔
      ∃ C : Set X, IsCompact C ∧ ∀ x : X, x ∉ C → ∀ n : ℤ,
        IsZero ((sheafStalk (K := K) x).obj
          ((DerivedCategory.Plus.homologyFunctor (TopCat.Sheaf (ModuleCat.{0} K) X) n).obj A)) := by
  refine ⟨compactDerivedSupport_cohomology_stalks A, fun h => ?_⟩
  obtain ⟨C, hC, hA⟩ := h
  exact ⟨C, hC, fun x hx =>
    (exactDerived_isZero_iff_image_homology (sheafStalk (K := K) x) A).mpr (hA x hx)⟩

end

end Submission.Obl.hs304_open_core_image_duality.AmbientSupport
