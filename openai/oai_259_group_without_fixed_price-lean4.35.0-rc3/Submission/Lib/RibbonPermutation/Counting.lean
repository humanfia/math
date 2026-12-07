import Submission.Lib.RibbonPermutation.Bypass
import Mathlib.Data.Fintype.Sum

/-!
Generic cycle, component and genus-zero permutation bookkeeping.
Adapted from: here:o023
Original proofs written in this workspace by session x0081.
-/


set_option autoImplicit false

namespace Submission.Lib.RibbonPermutation

open Equiv

variable {D : Type*}

/-- An involution has only singleton and two-point cycles. -/
theorem sameCycle_involution (α : Perm D) (hα : Function.Involutive α) (x y : D) :
    α.SameCycle x y ↔ y = x ∨ y = α x := by
  constructor
  · rintro ⟨k, hk⟩
    simpa only [hk] using Perm.zpow_apply_eq_of_apply_apply_eq_self (hα x) k
  · rintro (rfl | rfl)
    · exact Perm.SameCycle.rfl
    · exact Perm.sameCycle_apply_right.mpr Perm.SameCycle.rfl

/-- A fixed-point-free involution has exactly half as many cycles as points. -/
theorem card_eq_two_mul_cycles [Fintype D] (α : Perm D) (hα : Function.Involutive α)
    (hn : ∀ x, α x ≠ x) : Fintype.card D = 2 * Nat.card (CycleClasses α) := by
  classical
  let q : D → CycleClasses α := Quotient.mk _
  have hf (c : CycleClasses α) : Fintype.card {x : D // q x = c} = 2 := by
    induction c using Quotient.inductionOn with
    | h a =>
      have he (x : D) : q x = Quotient.mk _ a ↔ x = a ∨ x = α a := by
        change Quotient.mk _ x = Quotient.mk _ a ↔ _
        rw [Quotient.eq]
        change α.SameCycle x a ↔ _
        rw [Perm.sameCycle_comm, sameCycle_involution α hα]
      rw [Fintype.card_congr (Equiv.subtypeEquivRight he)]
      exact Fintype.card_subtype_eq_or_eq_of_ne (Ne.symm (hn a))
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv q), Fintype.card_sigma]
  simp only [hf, Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
  exact Nat.mul_comm _ _

/-- In the fixed-point-free convention, the generalized identity is the usual Euler identity. -/
theorem spherical_iff_euler [Fintype D] (α ρ : Perm D)
    (hα : Function.Involutive α) (hn : ∀ x, α x ≠ x)
    (V E : ℕ) (hv : Nat.card (CycleClasses ρ) = V) (he : Fintype.card D = 2 * E) :
    Spherical α ρ ↔ V + Nat.card (CycleClasses (α * ρ)) =
      E + 2 * Nat.card (Components α ρ) := by
  have hc := card_eq_two_mul_cycles α hα hn
  unfold Spherical
  omega

end Submission.Lib.RibbonPermutation
