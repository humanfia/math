import Submission.Lib.HS304SheafWitt.Basic
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE

/-!
Boundedness in the fixed compact-source category reduces to upper bounds
for its literal derived direct-image generators. The lower bound already
belongs to every object of the bounded-below ambient derived category.
-/

set_option autoImplicit false

namespace Submission.Obl.hs304_compact_source_bounded

open CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated
open Submission.Lib.HS304SheafWitt

noncomputable section

local instance (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X

/-- The canonical upper-boundedness property in the fixed ambient category. -/
def boundedAbove (X : TopCat.{0}) : ObjectProperty (Ambient X) :=
  DerivedCategory.Plus.TStructure.t.minus

local instance boundedAbove_triangulated (X : TopCat.{0}) :
    (boundedAbove X).IsTriangulated := by
  dsimp [boundedAbove]
  infer_instance

/-- Upper bounds survive retracts, by the orthogonality of the canonical t-structure. -/
local instance boundedAbove_retracts (X : TopCat.{0}) :
    (boundedAbove X).IsStableUnderRetracts where
  of_retract := by
    intro A B h
    rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [DerivedCategory.Plus.TStructure.t.isLE_iff_orthogonal n (n + 1) rfl]
    intro Z f hZ
    have hz : h.r ≫ f = 0 :=
      DerivedCategory.Plus.TStructure.t.zero _ n (n + 1) (by omega)
    calc
      f = h.i ≫ (h.r ≫ f) := by simp
      _ = 0 := by rw [hz, comp_zero]

/-- Upper bounds are exactly eventual vanishing of the actual cohomology sheaves. -/
theorem boundedAbove_iff (X : TopCat.{0}) (A : Ambient X) :
    boundedAbove X A ↔
      ∃ b : ℤ, ∀ r : ℤ, b < r → IsZero (cohomologySheaf X A r) := by
  change (∃ b : ℤ, A.IsLE b) ↔ _
  simp only [← DerivedCategory.Plus.isLE_ι_obj_iff, DerivedCategory.isLE_iff]
  rfl

/-- An upper bound combines with the ambient lower bound to give a bounded interval. -/
theorem cohomology_bounded_of_boundedAbove (X : TopCat.{0}) (A : Ambient X)
    (hA : boundedAbove X A) :
    ∃ a b : ℤ, ∀ r : ℤ, r < a ∨ b < r → IsZero (cohomologySheaf X A r) := by
  obtain ⟨b, hb⟩ := (boundedAbove_iff X A).mp hA
  obtain ⟨a, ha⟩ := A.property
  refine ⟨a, b, fun r hr ↦ ?_⟩
  rcases hr with hr | hr
  · exact @DerivedCategory.isZero_of_isGE (RealSheaf X) _ _ _ A.obj a r hr ha
  · exact hb r hr

/-- The smallest thick property containing the generators is upper bounded
whenever its generators are upper bounded. -/
theorem testObjects_boundedAbove_of_generators (X : TopCat.{0})
    (h : generators X ≤ boundedAbove X) : testObjects X ≤ boundedAbove X :=
  (ObjectProperty.triangEnvelope_le_iff (generators X)).mpr h

/-- The fixed test objects are bounded once the actual source images are bounded. -/
theorem test_bounded_of_sourceImages (X : TopCat.{0})
    (h : ∀ (N : ℕ) (K : Geometry.SimplicialComplex ℝ (Fin N → ℝ))
      (_hK : Set.Finite K.faces) (f : C(↥K.space, X)),
      boundedAbove X ((derivedPush (TopCat.ofHom f)).obj
        (realConstantComplex (TopCat.of ↥K.space))))
    (A : TestCategory X) :
    ∃ a b : ℤ, ∀ r : ℤ, r < a ∨ b < r → IsZero (cohomologySheaf X A.obj r) := by
  apply cohomology_bounded_of_boundedAbove
  apply testObjects_boundedAbove_of_generators X _ A.obj A.property
  intro B hB
  rcases hB with rfl | ⟨N, K, hK, f, ⟨e⟩⟩
  · exact ⟨0, inferInstance⟩
  · exact (boundedAbove X).prop_of_iso e.symm (h N K hK f)

end

end Submission.Obl.hs304_compact_source_bounded
