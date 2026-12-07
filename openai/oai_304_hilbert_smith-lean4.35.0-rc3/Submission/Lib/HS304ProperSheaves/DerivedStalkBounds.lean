-- Adapted from: here:o004
import Submission.Lib.HS304ProperSheaves.DerivedStalkDetection

/-! Cohomological bounds are detected by actual derived stalks. -/

namespace Submission.Lib.HS304ProperSheaves

noncomputable section

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafCharacters
open scoped Submission.Lib.HS304SheafCharacters

section General

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]

/-- The lower cohomological bound in D+ is vanishing below that bound. -/
theorem derivedPlus_isGE_iff_homology_isZero (A : DerivedCategory.Plus C) (a : ℤ) :
    A.IsGE a ↔ ∀ n : ℤ, n < a → IsZero ((DerivedCategory.Plus.homologyFunctor C n).obj A) := by
  rw [← DerivedCategory.Plus.isGE_ι_obj_iff, DerivedCategory.isGE_iff]
  rfl

/-- The upper cohomological bound in D+ is vanishing above that bound. -/
theorem derivedPlus_isLE_iff_homology_isZero (A : DerivedCategory.Plus C) (b : ℤ) :
    A.IsLE b ↔ ∀ n : ℤ, b < n → IsZero ((DerivedCategory.Plus.homologyFunctor C n).obj A) := by
  rw [← DerivedCategory.Plus.isLE_ι_obj_iff, DerivedCategory.isLE_iff]
  rfl

variable {D : Type*} [Category* D] [Abelian D] [HasDerivedCategory D] [EnoughInjectives C]
    (F : C ⥤ D) [F.Additive] [F.PreservesHomology]

/-- The actual derived functor of an exact functor preserves every lower bound. -/
theorem exactDerived_preserves_isGE (A : DerivedCategory.Plus C) (a : ℤ) (hA : A.IsGE a) :
    (F.rightDerivedFunctorPlus.obj A).IsGE a := by
  apply (derivedPlus_isGE_iff_homology_isZero _ a).mpr
  intro n hn
  exact (F.map_isZero ((derivedPlus_isGE_iff_homology_isZero A a).mp hA n hn)).of_iso
    (exactDerivedHomologyObjIso F A n).symm

/-- The actual derived functor of an exact functor preserves every upper bound. -/
theorem exactDerived_preserves_isLE (A : DerivedCategory.Plus C) (b : ℤ) (hA : A.IsLE b) :
    (F.rightDerivedFunctorPlus.obj A).IsLE b := by
  apply (derivedPlus_isLE_iff_homology_isZero _ b).mpr
  intro n hn
  exact (F.map_isZero ((derivedPlus_isLE_iff_homology_isZero A b).mp hA n hn)).of_iso
    (exactDerivedHomologyObjIso F A n).symm

end General

variable {K : Type} [Field K] {X : TopCat.{0}}
    [HasDerivedCategory (TopCat.Sheaf (ModuleCat.{0} K) X)]
    [HasDerivedCategory (ModuleCat.{0} K)]

/-- A lower bound on derived sheaves is exactly that same bound on all actual
derived stalks. The common bound is fixed before the point is chosen. -/
theorem derivedSheaf_isGE_iff_derivedStalks
    (A : DerivedCategory.Plus (TopCat.Sheaf (ModuleCat.{0} K) X)) (a : ℤ) :
    A.IsGE a ↔ ∀ x : X, ((sheafStalk (K := K) x).rightDerivedFunctorPlus.obj A).IsGE a := by
  refine ⟨fun h x => exactDerived_preserves_isGE (sheafStalk x) A a h, fun h => ?_⟩
  apply (derivedPlus_isGE_iff_homology_isZero A a).mpr
  intro n hn
  rw [TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero]
  intro x
  exact ((derivedPlus_isGE_iff_homology_isZero _ a).mp (h x) n hn).of_iso
    (exactDerivedHomologyObjIso (sheafStalk (K := K) x) A n)

/-- An upper bound on derived sheaves is exactly that same bound on all actual
derived stalks, without a separation assumption on the space. -/
theorem derivedSheaf_isLE_iff_derivedStalks
    (A : DerivedCategory.Plus (TopCat.Sheaf (ModuleCat.{0} K) X)) (b : ℤ) :
    A.IsLE b ↔ ∀ x : X, ((sheafStalk (K := K) x).rightDerivedFunctorPlus.obj A).IsLE b := by
  refine ⟨fun h x => exactDerived_preserves_isLE (sheafStalk x) A b h, fun h => ?_⟩
  apply (derivedPlus_isLE_iff_homology_isZero A b).mpr
  intro n hn
  rw [TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero]
  intro x
  exact ((derivedPlus_isLE_iff_homology_isZero _ b).mp (h x) n hn).of_iso
    (exactDerivedHomologyObjIso (sheafStalk (K := K) x) A n)

end

end Submission.Lib.HS304ProperSheaves
