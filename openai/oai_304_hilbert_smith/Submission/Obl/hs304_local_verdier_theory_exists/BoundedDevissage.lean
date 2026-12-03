-- Adapted from this LOT tree, o180, session x0660, commit
-- 14b55e2317c5203dac93e6e253d5756baf8bd198,
-- Submission/Obl/hs304_local_verdier_construction/BoundedDevissage.lean.
import Mathlib.Algebra.Homology.DerivedCategory.Plus
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE

/-! Finite truncation dévissage of bounded objects. -/

set_option autoImplicit false

namespace Submission.Obl.hs304_local_verdier_theory_exists

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
  CategoryTheory.Triangulated

universe v u

section General

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [IsTriangulated C]
  (t : TStructure C) (P : ObjectProperty C) [P.IsTriangulated]
  [P.IsClosedUnderIsomorphisms]

/-- A triangulated property containing every object concentrated in one
cohomological degree contains every bounded object. -/
theorem bounded_mem_of_pure
    (hpure : ∀ (X : C) (n : ℤ), t.IsGE X n → t.IsLE X n → P X)
    (X : C) (hX : t.bounded X) : P X := by
  have hwidth : ∀ (w : ℕ) (X : C) (a : ℤ),
      t.IsGE X a → t.IsLE X (a + w) → P X := by
    intro w
    induction w with
    | zero =>
      intro X a hge hle
      exact hpure X a hge (by simpa using hle)
    | succ w ih =>
      intro X a hge hle
      let b : ℤ := a + (w + 1 : ℕ)
      have : t.IsGE X a := hge
      have : t.IsLE X b := hle
      apply P.ext_of_isTriangulatedClosed₂ _ (t.triangleLTGE_distinguished b X)
      · change P ((t.truncLT b).obj X)
        apply ih _ a
        · infer_instance
        · exact t.isLE_truncLT_obj X b (a + w) (by dsimp [b]; omega)
      · change P ((t.truncGE b).obj X)
        exact hpure _ b (by infer_instance) (by infer_instance)
  obtain ⟨⟨a, hge⟩, ⟨b, hle⟩⟩ := hX
  by_cases hab : a ≤ b
  · have he : a + (b - a).toNat = b := by omega
    exact hwidth (b - a).toNat X a hge (by simpa only [he] using hle)
  · have : t.IsGE X a := hge
    have : t.IsLE X b := hle
    exact P.prop_of_isZero (t.isZero X b a (by omega))

end General

section Derived

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory A]
  (P : ObjectProperty (DerivedCategory.Plus A)) [P.IsTriangulated]
  [P.IsClosedUnderIsomorphisms]

/-- Bounded-below derived objects with an upper bound are generated, using
finite truncation triangles, by the actual single-sheaf objects. -/
theorem boundedPlus_mem_of_singles
    (h : ∀ (Y : A) (n : ℤ), P ((DerivedCategory.Plus.singleFunctor A n).obj Y))
    (X : DerivedCategory.Plus A) (b : ℤ) (hb : X.IsLE b) : P X := by
  refine bounded_mem_of_pure DerivedCategory.Plus.TStructure.t P ?_ X ?_
  · intro Y n hge hle
    have : Y.obj.IsGE n := (DerivedCategory.Plus.isGE_ι_obj_iff Y n).mpr hge
    have : Y.obj.IsLE n := (DerivedCategory.Plus.isLE_ι_obj_iff Y n).mpr hle
    obtain ⟨Z, ⟨e⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE Y.obj n
    let e' : Y ≅ (DerivedCategory.Plus.singleFunctor A n).obj Z :=
      DerivedCategory.Plus.ι.preimageIso e
    exact P.prop_of_iso e'.symm (h Z n)
  · obtain ⟨a, ha⟩ := X.property
    exact ⟨⟨a, (DerivedCategory.Plus.isGE_ι_obj_iff X a).mp ha⟩, b, hb⟩

end Derived

end Submission.Obl.hs304_local_verdier_theory_exists
