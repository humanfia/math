-- Adapted from this LOT tree, obligation o169, session x0622, commit 0da4e964171f6b588d2d6abfda488f2485bcc19b;
-- Original source: Submission/Obl/hs304_compact_support_image_duality/AmbientSupport/SupportReconstruction.lean. Earlier source credits are retained below.
-- Adapted from this LOT tree, obligation o004, session x0605, commit 3a2c572faf9891ff4215f301304d2208190d9389;
-- Submission/Obl/hs304_local_exclusion/SupportReconstruction.lean. Uses the attributed x0100 dependencies beside this file.
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms

set_option autoImplicit false

/-! Reflective reconstruction from a family of functors detecting isomorphisms. -/

namespace Submission.Obl.hs304_open_core_image_duality.AmbientSupport.SupportReconstruction

open CategoryTheory CategoryTheory.Limits

variable {C B D : Type*} [Category* C] [Category* B] [Category* D]
  [HasZeroMorphisms D] {L : C ⥤ B} {R : B ⥤ C} (adj : L ⊣ R)
  [IsIso adj.counit] {ι κ : Type*} (i : ι → κ) (S : κ → C ⥤ D) (P : ι → B ⥤ D)

/-- Restriction detects the unit on the image; zero stalks detect it off the image.
The conclusion concerns the specified adjunction unit. -/
theorem unit_isIso_of_detection
    (hdetect : ∀ {X Y : C} (f : X ⟶ Y), (∀ y, IsIso ((S y).map f)) → IsIso f)
    (e : ∀ x, S (i x) ≅ L ⋙ P x)
    (hR : ∀ y, y ∉ Set.range i → ∀ X : B, IsZero ((S y).obj (R.obj X)))
    (A : C) (hA : ∀ y, y ∉ Set.range i → IsZero ((S y).obj A)) :
    IsIso (adj.unit.app A) := by
  have hcomp : IsIso (L.map (adj.unit.app A) ≫ adj.counit.app (L.obj A)) := by
    rw [adj.left_triangle_components A]
    exact (Iso.refl (L.obj A)).isIso_hom
  have hL : IsIso (L.map (adj.unit.app A)) :=
    IsIso.of_isIso_comp_right _ (adj.counit.app (L.obj A))
  apply hdetect
  intro y
  by_cases hy : y ∈ Set.range i
  · obtain ⟨x, rfl⟩ := hy
    apply (NatIso.isIso_map_iff (e x) (adj.unit.app A)).mpr
    change IsIso ((P x).map (L.map (adj.unit.app A)))
    infer_instance
  · exact (hA y hy).isIso (hR y hy (L.obj A)) ((S y).map (adj.unit.app A))

end Submission.Obl.hs304_open_core_image_duality.AmbientSupport.SupportReconstruction
