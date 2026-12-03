-- Adapted from: here:o004 (same-obligation session x0605, commit 492b9a0).
-- Adapted from same-obligation session x0605, commit 492b9a0.
import Submission.Lib.HS304CategoricalForms.TriangularComposition
import Submission.Lib.HS304CategoricalForms.ScalarForms

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-!
# From neutral interval endpoint forms to equality of Witt homomorphisms

This is the algebraic conclusion of the cylinder proof. Its geometric
input is an actual neutral endpoint form, with a common nonzero real
coefficient allowed to depend on the source form.
-/

namespace Submission.Lib.HS304CategoricalForms

open scoped Submission.Lib.HS304CategoricalForms.Duality
  Submission.Lib.HS304CategoricalForms.DualityFunctor

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated.Opposite

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {C : Type u₁} [Category.{v₁} C] [HasShift C ℤ]
  [HasZeroObject C] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [HasBinaryBiproducts C]
  {B : Type u₂} [Category.{v₂} B] [HasShift B ℤ]
  [HasZeroObject B] [Preadditive B] [∀ n : ℤ, (shiftFunctor B n).Additive]
  [Pretriangulated B] [HasBinaryBiproducts B] [CategoryTheory.Linear ℝ B]
  {D : Duality C} {E : Duality B}
  [D.functor.Additive] [E.functor.Additive]
  [D.functor.CommShift ℤ] [E.functor.CommShift ℤ] [D.Exact] [E.Exact] [E.IsLinear ℝ]

namespace DualityFunctor

variable (F₀ F₁ : DualityFunctor D E)
  [F₀.functor.CommShift ℤ] [F₁.functor.CommShift ℤ]
  [F₀.functor.Additive] [F₁.functor.Additive] [F₀.Exact] [F₁.Exact]

/-- The precise neutral endpoint input. It contains no equality of Witt
classes or homomorphisms as an assumption. -/
def NeutralEndpoints : Prop :=
  ∀ M : D.Form, ∃ (r : ℝ) (hr : r ≠ 0),
    (((F₀.mapForm M).scale r hr).orthogonalSum
      ((F₁.mapForm M).scale (-r) (neg_ne_zero.mpr hr))).IsNeutral

/-- Neutral interval endpoint forms identify the induced integral
homomorphisms, before any rational coefficients are introduced. -/
theorem mapWittGroup_eq_of_neutral_endpoints (h : F₀.NeutralEndpoints F₁) :
    F₀.mapWittGroup = F₁.mapWittGroup := by
  apply wittGroup_hom_ext D
  intro M
  rw [mapWittGroup_wittClass, mapWittGroup_wittClass]
  obtain ⟨r, hr, hN⟩ := h M
  exact (F₀.mapForm M).wittClass_eq_of_neutral_scaled_sum (F₁.mapForm M) r hr hN

variable {A : Type u₃} [Category.{v₃} A] [HasShift A ℤ]
  [HasZeroObject A] [Preadditive A] [∀ n : ℤ, (shiftFunctor A n).Additive]
  [Pretriangulated A] [HasBinaryBiproducts A]
  {H : Duality A} [H.functor.Additive] [H.functor.CommShift ℤ] [H.Exact]
  (G : DualityFunctor E H) [G.functor.Additive] [G.functor.CommShift ℤ] [G.Exact]

/-- Pushing the endpoint relation along the homotopy identifies its two
composite maps. Exact composition includes every connecting-square sign. -/
theorem mapWittGroup_postcomp_eq_of_neutral_endpoints (h : F₀.NeutralEndpoints F₁) :
    (F₀.comp G).mapWittGroup = (F₁.comp G).mapWittGroup := by
  rw [mapWittGroup_composition, mapWittGroup_composition,
    F₀.mapWittGroup_eq_of_neutral_endpoints F₁ h]

end DualityFunctor
end Submission.Lib.HS304CategoricalForms
