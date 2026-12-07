import Submission.Endpoint

set_option backward.isDefEq.respectTransparency false

namespace Submission.Parity

/-- For an involutive permutation, summing an invariant function over
`𝔽₂` only sees the fixed points. -/
theorem zmodTwo_sum_involution
    {X : Type*} [Fintype X] [DecidableEq X]
    (σ : X → X) (hσ : Function.Involutive σ)
    (v : X → ZMod 2) (hv : ∀ x, v (σ x) = v x) :
    (∑ x, v x) = ∑ x, if σ x = x then v x else 0 := by
  classical
  have hzero : (∑ x : X, if σ x = x then 0 else v x) = 0 := by
    have hsum := Finset.sum_involution
      (s := (Finset.univ : Finset X))
      (f := fun x ↦ if σ x = x then 0 else v x)
      (fun x _ ↦ σ x)
      (by
        intro x _
        by_cases hx : σ x = x
        · simp [hx]
        · have hσx : σ (σ x) ≠ σ x := by
            rw [hσ x]
            exact Ne.symm hx
          rw [if_neg hx, if_neg hσx, hv]
          exact CharTwo.add_self_eq_zero (v x))
      (by
        intro x _ hx
        by_contra hfix
        exact hx (by simp [hfix]))
      (by simp)
      (by
        intro x _
        exact hσ x)
    simpa using hsum
  calc
    (∑ x, v x) =
        ∑ x, ((if σ x = x then v x else 0) +
          (if σ x = x then 0 else v x)) := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : σ x = x <;> simp [hx]
    _ = (∑ x, if σ x = x then v x else 0) +
        (∑ x, if σ x = x then 0 else v x) :=
      Finset.sum_add_distrib
    _ = ∑ x, if σ x = x then v x else 0 := by
      rw [hzero, add_zero]

/-- An involutive automorphism of an odd finite group sends an odd number
of elements to their inverses. This is the fixed-point parity argument for
the involution `x ↦ α (x⁻¹)`. -/
theorem odd_natCard_eq_inv_of_involutive
    {H : Type*} [Group H] [Finite H]
    (α : MulAut H) (hα : α * α = 1)
    (hodd : Odd (Nat.card H)) :
    Odd (Nat.card {x : H // α x = x⁻¹}) := by
  classical
  letI : Fintype H := Fintype.ofFinite H
  let σ : H → H := fun x ↦ α (x⁻¹)
  have hσ : Function.Involutive σ := by
    intro x
    change α ((α (x⁻¹))⁻¹) = x
    have hinner : (α (x⁻¹))⁻¹ = α x := by
      rw [← map_inv, inv_inv]
    rw [hinner]
    change (α * α) x = x
    rw [hα]
    rfl
  have hfix (x : H) : σ x = x ↔ α x = x⁻¹ := by
    constructor
    · intro hx
      have := congrArg Inv.inv hx
      simpa [σ] using this
    · intro hx
      change α (x⁻¹) = x
      rw [map_inv, hx, inv_inv]
  have hsum := zmodTwo_sum_involution σ hσ (fun _ ↦ (1 : ZMod 2)) (by simp)
  rw [Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card,
    ← Nat.cast_smul_eq_nsmul (ZMod 2),
    hodd.natCast_zmod_two, one_smul] at hsum
  have hcast :
      (Nat.card {x : H // α x = x⁻¹} : ZMod 2) = 1 := by
    rw [Nat.subtype_card
      ((Finset.univ : Finset H).filter fun x ↦ α x = x⁻¹) (by simp)]
    simpa [hfix] using hsum.symm
  exact ZMod.natCast_eq_one_iff_odd.mp hcast

end Submission.Parity
