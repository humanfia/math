-- Adapted from this LOT tree, o180, session x0660, commit
-- 14b55e2317c5203dac93e6e253d5756baf8bd198,
-- Submission/Obl/hs304_local_verdier_construction/DerivedFlabbyPush.lean.
import Submission.Obl.hs304_local_verdier_theory_exists.OrdinarySectionAcyclicity
import Mathlib.Algebra.Homology.DerivedCategory.DerivabilityStructureInjectives
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus

/-! Compute actual derived direct image on unbounded flabby models.

The native-model transport is adapted from this LOT tree, o164, session x0609,
commit d26ea03f58e5c0d6100ef0096b3420323e028436,
Submission/Obl/hs304_compact_source_duality/CompactDual/CovariantUnbounded.lean.
Here the geometric quasi-isomorphism preservation hypothesis is discharged
by OrdinarySectionAcyclicity; it is not an assumption of the endpoint.
-/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt

noncomputable section

local instance flabbyPushDerivedChoice (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X

local instance flabbyPushAdditive {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) f).Additive where
  map_add := by intros; rfl

/-- A lower cohomology bound suffices to view any cochain model in D^+;
its terms need not be bounded below. -/
def derivedPlusOfCohomModel {X : TopCat.{0}}
    (L : CochainComplex (RealSheaf X) ℤ) (a : ℤ) [L.IsGE a] : Ambient X :=
  ⟨DerivedCategory.Q.obj L, a, inferInstance⟩

/-- Actual derived direct image is computed by ordinary termwise direct
image on ANY cohomologically bounded-below flabby complex on a finite-dimensional
source. Neither the input terms nor their image are assumed bounded below. -/
theorem nonempty_derivedPushOnCohomFlabbyIso
    {X Y : TopCat.{0}} [LocallyCompactSpace X] [SecondCountableTopology X]
    (N : ℕ) (φ : X → (Fin N → ℝ)) (hφ : Continuous φ) (hinj : Function.Injective φ)
    (f : X ⟶ Y) (L : CochainComplex (RealSheaf X) ℤ) (a : ℤ) [L.IsGE a]
    (hL : ∀ n : ℤ, (L.X n).IsFlasque) :
    Nonempty (((derivedPush f).obj (derivedPlusOfCohomModel L a)).obj ≅
      DerivedCategory.Q.obj
        (((TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) f).mapHomologicalComplex (.up ℤ)).obj L)) := by
  let C := RealSheaf X
  let F := TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) f
  let T : CochainComplex.Plus C := ⟨L.truncGE a, a, inferInstance⟩
  obtain ⟨I, hI, i, hi⟩ := CochainComplex.Plus.exists_quasiIso_injective T a
  let J := (InjectiveObject.ι C).mapCochainComplexPlus.obj I
  have hJinj (n : ℤ) : Injective (J.obj.X n) := by
    change Injective ((InjectiveObject.ι C).obj (I.obj.X n))
    exact (I.obj.X n).property
  have hJ (n : ℤ) : (J.obj.X n).IsFlasque :=
    Submission.Obl.hs304_compact_source_bounded.injective_moduleSheaf_isFlasque _
  letI : QuasiIso i.hom := hi
  let g : L ⟶ J.obj := L.πTruncGE a ≫ i.hom
  letI : QuasiIso g := by dsimp [g]; infer_instance
  letI : QuasiIso ((F.mapHomologicalComplex (.up ℤ)).map g) :=
    pushforward_complex_map_quasiIso N φ hφ hinj f g hL hJ
  let e : derivedPlusOfCohomModel L a ≅ DerivedCategory.Plus.Q.obj J :=
    ObjectProperty.isoMk _ (asIso (DerivedCategory.Q.map g))
  have : IsIso (F.rightDerivedFunctorPlusUnit.app J) := by
    simp only [Functor.rightDerivedFunctorPlusUnit_app]
    infer_instance
  exact ⟨DerivedCategory.Plus.ι.mapIso (F.rightDerivedFunctorPlus.mapIso e) ≪≫
    DerivedCategory.Plus.ι.mapIso (asIso (F.rightDerivedFunctorPlusUnit.app J)).symm ≪≫
    (DerivedCategory.Plus.QCompιIso (RealSheaf Y)).app (F.mapCochainComplexPlus.obj J) ≪≫
    (asIso (DerivedCategory.Q.map ((F.mapHomologicalComplex (.up ℤ)).map g))).symm⟩

/-- A chosen native computation isomorphism for the same derivedPush. -/
def derivedPushOnCohomFlabbyIso
    {X Y : TopCat.{0}} [LocallyCompactSpace X] [SecondCountableTopology X]
    (N : ℕ) (φ : X → (Fin N → ℝ)) (hφ : Continuous φ) (hinj : Function.Injective φ)
    (f : X ⟶ Y) (L : CochainComplex (RealSheaf X) ℤ) (a : ℤ) [L.IsGE a]
    (hL : ∀ n : ℤ, (L.X n).IsFlasque) :
    ((derivedPush f).obj (derivedPlusOfCohomModel L a)).obj ≅
      DerivedCategory.Q.obj
        (((TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) f).mapHomologicalComplex (.up ℤ)).obj L) :=
  Classical.choice (nonempty_derivedPushOnCohomFlabbyIso N φ hφ hinj f L a hL)

end
end Submission.Obl.hs304_local_verdier_theory_exists
