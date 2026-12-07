import Submission.Lib.RibbonPermutation.Components
import Submission.Lib.RibbonPermutation.SwapCycles

/-!
Generic cycle, component and genus-zero permutation bookkeeping.
Adapted from: here:o023
Original proofs written in this workspace by session x0081.
-/


set_option autoImplicit false

namespace Submission.Lib.RibbonPermutation

open Equiv

variable {D : Type*}

/-- The identity permutation has one singleton cycle for each point. -/
theorem card_cycles_one : Nat.card (CycleClasses (1 : Perm D)) = Nat.card D := by
  let e : CycleClasses (1 : Perm D) ≃ D :=
    { toFun := Quotient.lift id (fun _ _ h => Perm.sameCycle_one.mp h)
      invFun := Quotient.mk _
      left_inv := by intro q; induction q using Quotient.inductionOn; rfl
      right_inv := fun _ => rfl }
  exact Nat.card_congr e

/-- Euler's inequality for an involutive edge pairing, allowing unpaired fixed darts. -/
theorem euler_bound [Fintype D] [DecidableEq D] (α ρ : Perm D)
    (hα : Function.Involutive α) :
    Nat.card (CycleClasses α) + Nat.card (CycleClasses ρ) +
      Nat.card (CycleClasses (α * ρ)) ≤ Fintype.card D + 2 * Nat.card (Components α ρ) := by
  classical
  by_cases hid : α = 1
  · subst α
    rw [card_cycles_one]
    simp only [one_mul, Components, componentSetoid_one, CycleClasses,
      Nat.card_eq_fintype_card]
    omega
  · have hex : ∃ a, α a ≠ a := by
      by_contra! h
      apply hid
      ext a
      exact h a
    obtain ⟨a, ha⟩ := hex
    let b := α a
    have hab : a ≠ b := Ne.symm ha
    have hb : α b = a := hα a
    let β := swap a b * α
    have hβa : β a = a := by simp [β, Perm.mul_apply, b]
    have hβb : β b = b := by simp [β, Perm.mul_apply, hb]
    have hβ : Function.Involutive β := by
      intro x
      by_cases hxa : x = a
      · subst x; rw [hβa, hβa]
      · by_cases hxb : x = b
        · subst x; rw [hβb, hβb]
        · have hya : α x ≠ a := fun h => hxb ((hα x).symm.trans ((congrArg α h).trans rfl))
          have hyb : α x ≠ b := fun h => hxa (α.injective h)
          change (swap a b) (α ((swap a b) (α x))) = x
          rw [swap_apply_of_ne_of_ne hya hyb, hα x,
            swap_apply_of_ne_of_ne hxa hxb]
    have hlt : β.support.card < α.support.card := Perm.card_support_swap_mul ha
    have ih := euler_bound β ρ hβ
    have hrecover : swap a b * β = α := by simp [β]
    have hpair : α.SameCycle a b :=
      Perm.sameCycle_apply_right.mpr Perm.SameCycle.rfl
    have hcount := card_cycles_swap_mul_of_same α a b hab hpair
    change Nat.card (CycleClasses β) = Nat.card (CycleClasses α) + 1 at hcount
    by_cases hconn : componentSetoid β ρ a b
    · have hc := card_components_swap_of_related β ρ a b hβa hβb hconn
      rw [hrecover] at hc
      have hf := card_cycles_swap_mul (β * ρ) a b hab
      rw [← mul_assoc, hrecover] at hf
      by_cases hs : (β * ρ).SameCycle a b <;>
        simp only [hs, reduceIte] at hf <;> omega
    · have hs : ¬ (β * ρ).SameCycle a b := fun h =>
        hconn (sameCycle_face_component β ρ h)
      have hc := card_components_swap_of_not_related β ρ a b hβa hβb hconn
      rw [hrecover] at hc
      have hf := card_cycles_swap_mul_of_not_same (β * ρ) a b hs
      rw [← mul_assoc, hrecover] at hf
      omega
termination_by α.support.card

/-- A rotation system is spherical when it achieves Euler's inequality. -/
def Spherical [Fintype D] (α ρ : Perm D) : Prop :=
  Nat.card (CycleClasses α) + Nat.card (CycleClasses ρ) +
    Nat.card (CycleClasses (α * ρ)) = Fintype.card D + 2 * Nat.card (Components α ρ)

/-- Deleting one edge from a spherical map preserves sphericity, even at a bridge.
The deleted pair is represented by two fixed darts. -/
theorem spherical_erase_pair [Fintype D] [DecidableEq D] (β ρ : Perm D)
    (hβ : Function.Involutive β) (a b : D) (hab : a ≠ b)
    (ha : β a = a) (hb : β b = b)
    (hsphere : Spherical (swap a b * β) ρ) : Spherical β ρ := by
  classical
  have hcycles : ¬ β.SameCycle a b := fun h => hab (h.eq_of_left ha)
  have hcount := card_cycles_swap_mul_of_not_same β a b hcycles
  have hbound := euler_bound β ρ hβ
  unfold Spherical at hsphere ⊢
  by_cases hconn : componentSetoid β ρ a b
  · have hc := card_components_swap_of_related β ρ a b ha hb hconn
    have hf := card_cycles_swap_mul (β * ρ) a b hab
    rw [← mul_assoc] at hf
    by_cases hs : (β * ρ).SameCycle a b <;>
      simp only [hs, reduceIte] at hf <;> omega
  · have hs : ¬ (β * ρ).SameCycle a b := fun h => hconn (sameCycle_face_component β ρ h)
    have hc := card_components_swap_of_not_related β ρ a b ha hb hconn
    have hf := card_cycles_swap_mul_of_not_same (β * ρ) a b hs
    rw [← mul_assoc] at hf
    omega

end Submission.Lib.RibbonPermutation
