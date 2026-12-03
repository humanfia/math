-- Adapted from this LOT tree, obligation o169, session x0622, commit 0da4e964171f6b588d2d6abfda488f2485bcc19b;
-- Original source: Submission/Obl/hs304_compact_support_image_duality/AmbientSupport/CompactDerivedSupport.lean. Earlier source credits are retained below.
-- Adapted from this LOT tree, obligation o004, session x0100, commit a4ecfb7d85c4c44649e83bb53e994b929b651e9f;
-- Submission/Lib/HS304ProperSheaves/CompactDerivedSupport.lean. The unadmitted ProperSheaves candidate is copied pending accepted imports.
-- Adapted from: here:o004
import Submission.Obl.hs304_open_core_image_duality.AmbientSupport.DerivedPushforwardSupport
import Mathlib.CategoryTheory.Triangulated.Subcategory
import Mathlib.CategoryTheory.ObjectProperty.Retract

/-!
# Compact stalk support for generated test objects

Support is measured by the actual total derived stalk functors. Compact
source images have compact support, and this property passes through
isomorphisms, shifts, distinguished triangles and retracts.
-/

namespace Submission.Obl.hs304_open_core_image_duality.AmbientSupport

open Submission.Lib.HS304SheafCharacters
open scoped Submission.Lib.HS304SheafCharacters

open scoped Submission.Obl.hs304_open_core_image_duality.AmbientSupport
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Set
open scoped ZeroObject

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {K : Type} [Field K] {X : TopCat.{0}}

local instance supportSheafEnoughInjectives (Z : TopCat.{0}) :
    EnoughInjectives (TopCat.Sheaf (ModuleCat.{0} K) Z) :=
  Submission.Lib.HS304DerivedSheaves.sheaf_enoughInjectives K Z

variable [HasDerivedCategory (TopCat.Sheaf (ModuleCat.{0} K) X)]
    [HasDerivedCategory (ModuleCat.{0} K)]

/-- All actual derived stalks vanish outside one compact subset. -/
def HasCompactDerivedStalkSupport
    (A : DerivedCategory.Plus (TopCat.Sheaf (ModuleCat.{0} K) X)) : Prop :=
  ∃ C : Set X, IsCompact C ∧ ∀ x : X, x ∉ C →
    IsZero ((sheafStalk x).rightDerivedFunctorPlus.obj A)

/-- Compact derived support is invariant under isomorphisms. -/
theorem compactDerivedSupport_of_iso
    {A B : DerivedCategory.Plus (TopCat.Sheaf (ModuleCat.{0} K) X)}
    (e : A ≅ B) (hA : HasCompactDerivedStalkSupport A) : HasCompactDerivedStalkSupport B := by
  obtain ⟨C, hC, hA⟩ := hA
  exact ⟨C, hC, fun x hx => IsZero.of_iso (hA x hx)
    ((sheafStalk x).rightDerivedFunctorPlus.mapIso e.symm)⟩

/-- Zero objects have empty derived support. -/
theorem compactDerivedSupport_of_isZero
    (A : DerivedCategory.Plus (TopCat.Sheaf (ModuleCat.{0} K) X)) (hA : IsZero A) :
    HasCompactDerivedStalkSupport A :=
  ⟨∅, isCompact_empty, fun x _ => (sheafStalk x).rightDerivedFunctorPlus.map_isZero hA⟩

/-- Shifting a complex preserves its compact derived support bound. -/
theorem compactDerivedSupport_shift
    {A : DerivedCategory.Plus (TopCat.Sheaf (ModuleCat.{0} K) X)}
    (hA : HasCompactDerivedStalkSupport A) (n : ℤ) : HasCompactDerivedStalkSupport (A⟦n⟧) := by
  obtain ⟨C, hC, hA⟩ := hA
  refine ⟨C, hC, fun x hx => ?_⟩
  exact IsZero.of_iso ((shiftFunctor _ n).map_isZero (hA x hx))
    (((sheafStalk x).rightDerivedFunctorPlus.commShiftIso n).app A)

/-- A retract has the same compact support bound as its ambient object. -/
theorem compactDerivedSupport_of_retract
    {A B : DerivedCategory.Plus (TopCat.Sheaf (ModuleCat.{0} K) X)}
    (i : A ⟶ B) (r : B ⟶ A) (hir : i ≫ r = 𝟙 A)
    (hB : HasCompactDerivedStalkSupport B) : HasCompactDerivedStalkSupport A := by
  obtain ⟨C, hC, hB⟩ := hB
  refine ⟨C, hC, fun x hx => ?_⟩
  let L := (sheafStalk (K := K) x).rightDerivedFunctorPlus
  have hi : L.map i ≫ L.map r = 𝟙 (L.obj A) := by
    rw [← L.map_comp, hir, L.map_id]
  rw [IsZero.iff_id_eq_zero, ← hi, (hB x hx).eq_of_src (L.map r) 0, comp_zero]

/-- The third object of a distinguished triangle is compactly supported
when its first two objects are, using the union of their support bounds. -/
theorem compactDerivedSupport_triangle
    (T : Triangle (DerivedCategory.Plus (TopCat.Sheaf (ModuleCat.{0} K) X)))
    (hT : T ∈ distTriang _) (h₁ : HasCompactDerivedStalkSupport T.obj₁)
    (h₂ : HasCompactDerivedStalkSupport T.obj₂) : HasCompactDerivedStalkSupport T.obj₃ := by
  obtain ⟨C₁, hC₁, h₁⟩ := h₁
  obtain ⟨C₂, hC₂, h₂⟩ := h₂
  refine ⟨C₁ ∪ C₂, hC₁.union hC₂, fun x hx => ?_⟩
  let L := (sheafStalk (K := K) x).rightDerivedFunctorPlus
  exact Triangle.isZero₃_of_isZero₁₂ (L.mapTriangle.obj T) (L.map_distinguished T hT)
    (h₁ x (fun hx₁ => hx (Or.inl hx₁))) (h₂ x (fun hx₂ => hx (Or.inr hx₂)))

/-- Every derived image from a compact source has compact derived stalk
support, including all compact-polyhedron test generators. -/
theorem compactSource_derivedPushforward_hasCompactDerivedStalkSupport
    [T2Space X] {B : TopCat.{0}} [CompactSpace B]
    [HasDerivedCategory (TopCat.Sheaf (ModuleCat.{0} K) B)]
    (q : B ⟶ X) (A : DerivedCategory.Plus (TopCat.Sheaf (ModuleCat.{0} K) B)) :
    HasCompactDerivedStalkSupport
      ((TopCat.Sheaf.pushforward (ModuleCat.{0} K) q).rightDerivedFunctorPlus.obj A) :=
  ⟨range q, isCompact_range q.hom.continuous,
    fun x hx => compact_source_derivedPushforward_stalk_isZero q A x hx⟩

/-- Compact derived support is a retract-stable object property. -/
scoped instance compactDerivedSupport_stableUnderRetracts :
    ObjectProperty.IsStableUnderRetracts
      (HasCompactDerivedStalkSupport (K := K) (X := X)) where
  of_retract h hB := compactDerivedSupport_of_retract h.i h.r h.retract hB

/-- Compact derived support is a triangulated object property. -/
scoped instance compactDerivedSupport_isTriangulated :
    ObjectProperty.IsTriangulated
      (HasCompactDerivedStalkSupport (K := K) (X := X)) where
  exists_zero := ⟨0, isZero_zero _, compactDerivedSupport_of_isZero _ (isZero_zero _)⟩
  isStableUnderShiftBy n := ⟨fun _ hA => compactDerivedSupport_shift hA n⟩
  ext₂' T hT h₁ h₃ := by
    obtain ⟨C₁, hC₁, h₁⟩ := h₁
    obtain ⟨C₃, hC₃, h₃⟩ := h₃
    refine ⟨T.obj₂, ⟨C₁ ∪ C₃, hC₁.union hC₃, fun x hx => ?_⟩, ⟨Iso.refl _⟩⟩
    let L := (sheafStalk (K := K) x).rightDerivedFunctorPlus
    exact Triangle.isZero₂_of_isZero₁₃ (L.mapTriangle.obj T) (L.map_distinguished T hT)
      (h₁ x (fun hx₁ => hx (Or.inl hx₁))) (h₃ x (fun hx₃ => hx (Or.inr hx₃)))

end

end Submission.Obl.hs304_open_core_image_duality.AmbientSupport
