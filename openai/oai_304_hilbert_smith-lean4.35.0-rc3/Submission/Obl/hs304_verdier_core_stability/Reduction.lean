import Submission.Lib.HS304SheafWitt
import Submission.Lib.HS304CompactSourceFunctors.TestPush
import Submission.Lib.HS304CompactSourceFunctors.TestTopology
import Mathlib.CategoryTheory.Triangulated.Opposite.Subcategory

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_verdier_core_stability

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open CategoryTheory.Pretriangulated.Opposite
open Submission.Lib.HS304SheafWitt

noncomputable section

local instance reductionDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance reductionTestTriangulated (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X
local instance reductionTestRetracts (X : TopCat.{0}) : (testObjects X).IsStableUnderRetracts := by
  dsimp [testObjects]
  infer_instance
local instance reductionLocalTriangulated {X : TestSpace} (L : LocalCategoryData X) : L.objects.IsTriangulated :=
  L.triangulated
local instance reductionLocalRetracts {X : TestSpace} (L : LocalCategoryData X) : L.objects.IsStableUnderRetracts :=
  L.retracts

/-- The exactness field also gives Mathlib's triangulated-functor structure. -/
theorem duality_isTriangulated {C : Type*} [Category C] [Preadditive C]
    [HasShift C ℤ] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C] (D : Duality C) (hD : D.IsExact) :
    letI := D.commShift
    D.functor.IsTriangulated := by
  letI := D.commShift
  constructor
  intro T hT
  obtain ⟨S, hS, ⟨e⟩⟩ := (mem_distTriang_op_iff' T).mp hT
  exact isomorphic_distinguished _ (hD.1 S hS) _ (D.functor.mapTriangle.mapIso e)

/-- The local objects whose duals lie in the fixed compact-source category. -/
def dualCoreObjects {X : TestSpace} (L : LocalCategoryData X)
    (D : Duality (LocalCategory L)) : ObjectProperty (LocalCategory L) :=
  ((testObjects X.top).inverseImage (D.functor ⋙ localInclusion L)).unop

/-- Returning to the ambient category includes the original local-object condition. -/
def ambientDualCoreObjects {X : TestSpace} (L : LocalCategoryData X)
    (D : Duality (LocalCategory L)) : ObjectProperty (Ambient X.top) :=
  (dualCoreObjects L D).map (localInclusion L)

theorem dualCoreObjects_triangulated {X : TestSpace} (L : LocalCategoryData X)
    (D : Duality (LocalCategory L)) (hD : D.IsExact) :
    (dualCoreObjects L D).IsTriangulated := by
  letI := D.commShift
  letI := duality_isTriangulated D hD
  dsimp [dualCoreObjects]
  infer_instance

local instance dualCoreObjects_retracts {X : TestSpace} (L : LocalCategoryData X)
    (D : Duality (LocalCategory L)) : (dualCoreObjects L D).IsStableUnderRetracts where
  of_retract r h :=
    (testObjects X.top).prop_of_retract ((r.op.map D.functor).map (localInclusion L)) h

theorem ambientDualCoreObjects_triangulated {X : TestSpace} (L : LocalCategoryData X)
    (D : Duality (LocalCategory L)) (hD : D.IsExact) :
    (ambientDualCoreObjects L D).IsTriangulated := by
  letI := dualCoreObjects_triangulated L D hD
  dsimp [ambientDualCoreObjects]
  infer_instance

local instance ambientDualCoreObjects_retracts {X : TestSpace} (L : LocalCategoryData X)
    (D : Duality (LocalCategory L)) :
    (ambientDualCoreObjects L D).IsStableUnderRetracts where
  of_retract := by
    rintro A B r ⟨B', hB', ⟨e⟩⟩
    have hB : L.objects B := L.objects.prop_of_iso e B'.property
    have hA : L.objects A := L.objects.prop_of_retract r hB
    let A' : LocalCategory L := ⟨A, hA⟩
    let r' : Retract A' B' :=
      { i := ObjectProperty.homMk (r.i ≫ e.inv)
        r := ObjectProperty.homMk (e.hom ≫ r.r)
        retract := by apply ObjectProperty.hom_ext; simp }
    exact ⟨A', (dualCoreObjects L D).prop_of_retract r' hB', ⟨Iso.refl _⟩⟩

/-- For a local object the ambient property has exactly its intended meaning. -/
theorem ambientDualCoreObjects_iff {X : TestSpace} (L : LocalCategoryData X)
    (D : Duality (LocalCategory L)) (A : LocalCategory L) :
    ambientDualCoreObjects L D A.obj ↔ testObjects X.top (D.obj A).obj := by
  constructor
  · rintro ⟨B, hB, ⟨e⟩⟩
    let e' : B ≅ A := ObjectProperty.isoMk L.objects e
    exact (testObjects X.top).prop_of_iso
      ((localInclusion L).mapIso (D.functor.mapIso e'.op)).symm hB
  · intro hA
    exact ⟨A, hA, ⟨Iso.refl _⟩⟩

/-- Exact duality stability is a condition on the literal generators only. -/
theorem core_stability_of_generators {X : TestSpace} (L : LocalCategoryData X)
    (D : Duality (LocalCategory L)) (hD : D.IsExact)
    (hgen : ∀ A : LocalCategory L, generators X.top A.obj →
      testObjects X.top (D.obj A).obj) (A : TestCategory X.top) :
    testObjects X.top (D.obj ((coreToLocal L).obj A)).obj := by
  letI := ambientDualCoreObjects_triangulated L D hD
  apply (ambientDualCoreObjects_iff L D ((coreToLocal L).obj A)).mp
  apply (ObjectProperty.triangEnvelope_le_iff (generators X.top)).mpr _ A.obj A.property
  intro B hB
  let B' : LocalCategory L :=
    ⟨B, L.containsTest B ((generators X.top).le_triangEnvelope B hB)⟩
  exact ⟨B', hgen B' hB, ⟨Iso.refl _⟩⟩

end

end Submission.Obl.hs304_verdier_core_stability
