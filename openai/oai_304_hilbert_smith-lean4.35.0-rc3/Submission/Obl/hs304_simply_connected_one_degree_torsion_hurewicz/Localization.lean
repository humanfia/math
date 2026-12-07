import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.Data.Rat.Encodable
import Mathlib.Data.Rat.Cast.CharZero

set_option autoImplicit false

noncomputable section

namespace Submission.Obl.hs304_simply_connected_one_degree_torsion_hurewicz

open scoped TensorProduct

universe u

/-- An integral class vanishes on rationalization exactly when it has finite additive order. -/
theorem tmul_one_eq_zero_iff {A : Type u} [AddCommGroup A] [Module ℤ A] (a : A) :
    (1 : ℚ) ⊗ₜ[ℤ] a = 0 ↔ IsOfFinAddOrder a := by
  have hmod : (inferInstance : Module ℤ A) = AddCommGroup.toIntModule A :=
    Subsingleton.elim _ _
  cases hmod
  rw [isOfFinAddOrder_iff_zsmul_eq_zero]
  change (TensorProduct.mk ℤ ℚ A 1) a = 0 ↔ _
  rw [IsLocalizedModule.eq_zero_iff (nonZeroDivisors ℤ)]
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨s.val, mem_nonZeroDivisors_iff_ne_zero.mp s.property, hs⟩
  · rintro ⟨s, hs, ha⟩
    exact ⟨⟨s, mem_nonZeroDivisors_iff_ne_zero.mpr hs⟩, ha⟩

/-- Rationalization vanishes exactly for torsion abelian groups. -/
theorem rationalization_subsingleton_iff {A : Type u} [AddCommGroup A] [Module ℤ A] :
    Subsingleton (ℚ ⊗[ℤ] A) ↔ ∀ a : A, IsOfFinAddOrder a := by
  constructor
  · intro h a
    exact (tmul_one_eq_zero_iff a).mp (h.elim _ _)
  · intro h
    apply subsingleton_of_forall_eq 0
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul q a =>
        have ha := (tmul_one_eq_zero_iff a).mpr (h a)
        have hz := congrArg (fun t : ℚ ⊗[ℤ] A => q • t) ha
        simpa only [TensorProduct.smul_tmul', smul_eq_mul, mul_one, smul_zero] using hz
    | add s t hs ht => simp only [hs, ht, add_zero]

/-- The multiplicative convention used for homotopy groups has the same criterion. -/
theorem homotopy_rationalization_subsingleton_iff {G : Type u} [CommGroup G] :
    Subsingleton (ℚ ⊗[ℤ] Additive G) ↔ ∀ a : G, IsOfFinOrder a := by
  exact rationalization_subsingleton_iff

end Submission.Obl.hs304_simply_connected_one_degree_torsion_hurewicz
