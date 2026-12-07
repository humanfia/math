import Submission.Lib.RibbonPermutation.Counting

/-!
Generic cycle, component and genus-zero permutation bookkeeping.
Adapted from: here:o023
Original proofs written in this workspace by session x0081.
-/


set_option autoImplicit false

namespace Submission.Lib.RibbonPermutation

open Equiv

variable {D : Type*}

/-- Removing the transposition of one edge leaves an involutive pairing. -/
theorem unpair_involutive [DecidableEq D] (α : Perm D) (hα : Function.Involutive α) (a : D) :
    Function.Involutive (swap a (α a) * α) := by
  let b := α a
  have hb : α b = a := hα a
  have hsq : α * α = 1 := by ext x; exact hα x
  have hc : α * swap a b = swap a b * α := by
    rw [mul_swap_eq_swap_mul, hb, swap_comm b a]
  have he : (swap a b * α) * (swap a b * α) = 1 := by
    calc
      (swap a b * α) * (swap a b * α) = swap a b * (α * swap a b) * α := by
        simp only [mul_assoc]
      _ = swap a b * (swap a b * α) * α := by rw [hc]
      _ = (swap a b * swap a b) * (α * α) := by simp only [mul_assoc]
      _ = 1 := by rw [hsq]; simp
  intro x
  exact congrArg (fun σ : Perm D => σ x) he

/-- Any subset of the paired edges of a spherical map is spherical.
Unselected darts are kept as fixed points of the smaller pairing. -/
theorem spherical_subpairing [Fintype D] [DecidableEq D] (α β ρ : Perm D)
    (hα : Function.Involutive α) (hβ : Function.Involutive β)
    (hsub : ∀ x, β x = x ∨ β x = α x) (hsphere : Spherical α ρ) : Spherical β ρ := by
  classical
  by_cases heq : β = α
  · simpa only [heq] using hsphere
  · have hex : ∃ a, β a ≠ α a := by
      by_contra! h
      apply heq
      ext a
      exact h a
    obtain ⟨a, ha⟩ := hex
    have hβa : β a = a := (hsub a).resolve_right ha
    have hmove : α a ≠ a := fun hm => ha (hβa.trans hm.symm)
    let b := α a
    have hab : a ≠ b := Ne.symm hmove
    have hb : α b = a := hα a
    have hβb : β b = b := by
      rcases hsub b with h | h
      · exact h
      · have hba : b = a := β.injective (h.trans (hb.trans hβa.symm))
        exact (hmove hba).elim
    let γ := swap a b * α
    have hγ : Function.Involutive γ := unpair_involutive α hα a
    have hγa : γ a = a := by simp [γ, b, Perm.mul_apply]
    have hγb : γ b = b := by simp [γ, hb, Perm.mul_apply]
    have hsmall : γ.support.card < α.support.card := Perm.card_support_swap_mul hmove
    have hγsphere : Spherical γ ρ :=
      spherical_erase_pair γ ρ hγ a b hab hγa hγb (by simpa [γ] using hsphere)
    have hsub' (x : D) : β x = x ∨ β x = γ x := by
      rcases hsub x with h | h
      · exact Or.inl h
      · by_cases hxa : x = a
        · exact Or.inl (hxa ▸ hβa)
        · by_cases hxb : x = b
          · exact Or.inl (hxb ▸ hβb)
          · have hya : α x ≠ a := fun he => hxb ((hα x).symm.trans (congrArg α he))
            have hyb : α x ≠ b := fun he => hxa (α.injective he)
            exact Or.inr (by simpa only [γ, Perm.mul_apply,
              swap_apply_of_ne_of_ne hya hyb] using h)
    exact spherical_subpairing γ β ρ hγ hβ hsub' hγsphere
termination_by α.support.card

end Submission.Lib.RibbonPermutation
