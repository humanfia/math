-- Adapted from: here:o004
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Topology.Sheaves.Functors
import Mathlib.Topology.Sheaves.Sheafify
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

/-!
# Bounded-below derived direct images of module-valued sheaves

The categories and functors here are Mathlib's sheaf and derived categories.
This supplies derived direct image and its triangulated structure. It makes
no assertion about proper base change or Verdier duality.
-/

namespace Submission.Lib.HS304DerivedSheaves

open scoped Submission.Lib.HS304DerivedSheaves

open CategoryTheory CategoryTheory.Limits

variable (R : Type) [Ring R]

abbrev CoeffSheaf (X : TopCat.{0}) := TopCat.Sheaf (ModuleCat.{0} R) X

theorem sheaf_grothendieck (X : TopCat.{0}) : IsGrothendieckAbelian.{0} (CoeffSheaf R X) :=
  inferInstance

theorem sheaf_enoughInjectives (X : TopCat.{0}) : EnoughInjectives (CoeffSheaf R X) := inferInstance

/-- A concrete choice of the derived category always exists. Clients may
instead use any other compatible choice, as in Mathlib's derived API. -/
@[instance_reducible] noncomputable def standardDerivedCategory (X : TopCat.{0}) :
    HasDerivedCategory.{1} (CoeffSheaf R X) :=
  HasDerivedCategory.standard _

variable {R}

scoped instance pushforward_additive {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (TopCat.Sheaf.pushforward (ModuleCat.{0} R) f).Additive where
  map_add := by intros; rfl

noncomputable scoped instance pullback_preservesFiniteLimits {X Y : TopCat.{0}} (f : X ⟶ Y) :
    PreservesFiniteLimits (TopCat.Sheaf.pullback (ModuleCat.{0} R) f) := by
  exact Functor.SmallCategories.instPreservesFiniteLimitsSheafSheafPullbackOfRepresentablyFlat
    (TopologicalSpace.Opens.map f) (ModuleCat.{0} R)
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)
    (FA := fun A B => A →ₗ[R] B) (CA := fun A => A)

/-- The exact inverse image is left adjoint to direct image, so direct
image preserves injectives. No properness hypothesis is needed. -/
scoped instance pushforward_preservesInjectives {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (TopCat.Sheaf.pushforward (ModuleCat.{0} R) f).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} R) f)

abbrev DerivedSheaves (X : TopCat.{0}) [HasDerivedCategory.{1} (CoeffSheaf R X)] :=
  DerivedCategory.Plus (CoeffSheaf R X)

variable {X Y : TopCat.{0}}
  [HasDerivedCategory.{1} (CoeffSheaf R X)] [HasDerivedCategory.{1} (CoeffSheaf R Y)]

/-- Actual bounded-below derived direct image. -/
noncomputable def derivedPushforward (f : X ⟶ Y) : DerivedSheaves (R := R) X ⥤
    DerivedSheaves (R := R) Y :=
  (TopCat.Sheaf.pushforward (ModuleCat.{0} R) f).rightDerivedFunctorPlus

noncomputable scoped instance derivedPushforward_commShift (f : X ⟶ Y) :
    (derivedPushforward (R := R) f).CommShift ℤ := by
  dsimp [derivedPushforward]
  infer_instance

scoped instance derivedPushforward_triangulated (f : X ⟶ Y) :
    (derivedPushforward (R := R) f).IsTriangulated := by
  dsimp [derivedPushforward]
  infer_instance

scoped instance derivedPushforward_additive (f : X ⟶ Y) :
    (derivedPushforward (R := R) f).Additive := by
  dsimp [derivedPushforward]
  infer_instance

/-- The comparison from the degreewise direct image of a complex to its
derived direct image. -/
noncomputable def derivedPushforwardUnit (f : X ⟶ Y) :
    (TopCat.Sheaf.pushforward (ModuleCat.{0} R) f).mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q ⟶
      DerivedCategory.Plus.Q ⋙ derivedPushforward (R := R) f :=
  (TopCat.Sheaf.pushforward (ModuleCat.{0} R) f).rightDerivedFunctorPlusUnit

theorem derivedPushforwardUnit_isIso (f : X ⟶ Y)
    (K : CochainComplex.Plus (InjectiveObject (CoeffSheaf R X))) :
    IsIso ((derivedPushforwardUnit (R := R) f).app
      ((InjectiveObject.ι (CoeffSheaf R X)).mapCochainComplexPlus.obj K)) := by
  change IsIso ((TopCat.Sheaf.pushforward (ModuleCat.{0} R) f).rightDerivedFunctorPlusUnit.app
    ((InjectiveObject.ι (CoeffSheaf R X)).mapCochainComplexPlus.obj K))
  infer_instance

end Submission.Lib.HS304DerivedSheaves
