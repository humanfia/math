-- Adapted from this LOT tree, obligation o237, session x0850,
-- commit be8f73a5c5bfd73435b5b07da65fce22f4a45079, file Submission/Obl/hs304_localization_neutral_form_lift/FormsBridge.lean.
-- Original provenance comments are retained below.
-- Adapted from this LOT tree, o185, session x0669, commit 2cb23d3.
-- Source: Submission/Obl/hs304_open_support_witt_exactness/FormsBridge.lean.
-- This helper was unaccepted when adapted; imports are accepted libraries and local helpers.
import Submission.Lib.HS304WittBridge
import Submission.Lib.HS304CategoricalForms.NeutralForms
import Submission.Lib.HS304CategoricalForms.SymmetricTriangle

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_localization_witt_kernel_forms.NeutralLift

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open CategoryTheory.Pretriangulated.Opposite
open Submission.Lib.HS304SheafWitt
open scoped ZeroObject

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  (D : Duality C)

/-- The fixed duality, viewed through the general categorical forms API. -/
abbrev categoricalDuality : Submission.Lib.HS304CategoricalForms.Duality C :=
  Submission.Lib.HS304WittBridge.Witt.SharedBridge.parentDuality D

local instance : (categoricalDuality D).functor.Additive := D.additive
local instance : (categoricalDuality D).functor.CommShift ℤ := D.commShift

/-- Only the record packaging changes; objects and pairings are retained. -/
abbrev categoricalForm (A : D.Form) : (categoricalDuality D).Form :=
  Submission.Lib.HS304WittBridge.Witt.SharedBridge.parentForm D A

abbrev sheafForm (A : (categoricalDuality D).Form) : D.Form :=
  Submission.Lib.HS304WittBridge.Witt.SharedBridge.sharedForm D A

theorem sheaf_categorical_form (A : D.Form) : sheafForm D (categoricalForm D A) = A := rfl

theorem categorical_sheaf_form (A : (categoricalDuality D).Form) :
    categoricalForm D (sheafForm D A) = A := rfl

def categoricalIsometry {A B : D.Form} (e : A.Isometry B) :
    (categoricalForm D A).Isometry (categoricalForm D B) where
  iso := e.iso
  preserves := e.preserves

def sheafIsometry {A B : (categoricalDuality D).Form} (e : A.Isometry B) :
    (sheafForm D A).Isometry (sheafForm D B) where
  iso := e.iso
  preserves := e.preserves

noncomputable def negativeForm (A : D.Form) : D.Form :=
  sheafForm D (categoricalForm D A).neg

theorem negativeForm_opposite (A : D.Form) : A.IsOpposite (negativeForm D A) := by
  refine ⟨Iso.refl _, ?_⟩
  change 𝟙 _ ≫ (-A.pairing.hom) ≫ D.map (𝟙 _) = -A.pairing.hom
  simp

variable [HasBinaryBiproducts C]

noncomputable def sumForm (A B : D.Form) : D.Form :=
  sheafForm D ((categoricalForm D A).orthogonalSum (categoricalForm D B))

theorem sumForm_orthogonal (A B : D.Form) : A.IsOrthogonalSum B (sumForm D A B) := by
  refine ⟨Iso.refl _, ?_⟩
  change 𝟙 _ ≫ _ ≫ D.map (𝟙 _) = _
  simp only [D.map_id, Category.id_comp, Category.comp_id]
  rfl

noncomputable def categoricalSumIsometry {A B E : D.Form}
    (hE : A.IsOrthogonalSum B E) :
    (categoricalForm D E).Isometry
      ((categoricalForm D A).orthogonalSum (categoricalForm D B)) := by
  exact ⟨hE.choose, hE.choose_spec⟩

noncomputable def categoricalOppositeIsometry {A B : D.Form}
    (hB : A.IsOpposite B) :
    (categoricalForm D A).Isometry (categoricalForm D B).neg := by
  let e := hB.choose
  have he := hB.choose_spec
  refine ⟨e, ?_⟩
  change e.hom ≫ (-B.pairing.hom) ≫ D.map e.hom = A.pairing.hom
  simpa only [Preadditive.comp_neg, Preadditive.neg_comp, neg_neg] using congrArg Neg.neg he

section Triangulated

variable [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C]

theorem categoricalExact (hD : D.IsExact) : (categoricalDuality D).Exact :=
  Submission.Lib.HS304WittBridge.Witt.SharedBridge.parentDuality_exact D hD

abbrev categoricalLagrangian {A : D.Form} (L : A.Lagrangian) :
    (categoricalForm D A).Lagrangian :=
  Submission.Lib.HS304WittBridge.Witt.SharedBridge.parentLagrangian D L

abbrev sheafLagrangian {A : (categoricalDuality D).Form} (L : A.Lagrangian) :
    (sheafForm D A).Lagrangian :=
  Submission.Lib.HS304WittBridge.Witt.SharedBridge.sharedLagrangian D L

theorem categorical_neutral_iff (A : D.Form) :
    (categoricalForm D A).IsNeutral ↔ A.IsNeutral :=
  ⟨fun ⟨L⟩ => ⟨sheafLagrangian D L⟩, fun ⟨L⟩ => ⟨categoricalLagrangian D L⟩⟩

theorem sheaf_neutral_iff (A : (categoricalDuality D).Form) :
    (sheafForm D A).IsNeutral ↔ A.IsNeutral :=
  (categorical_neutral_iff D (sheafForm D A)).symm

end Triangulated

end Submission.Obl.hs304_localization_witt_kernel_forms.NeutralLift
