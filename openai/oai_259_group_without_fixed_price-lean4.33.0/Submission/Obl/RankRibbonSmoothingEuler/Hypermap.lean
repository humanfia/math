import Submission.Obl.RankRibbonSmoothingEuler.Noncrossing
import Submission.Lib.PermutationPotentials.CycleSwaps

set_option autoImplicit false

namespace Submission.Obl.RankRibbonSmoothingEuler

open Equiv Submission.Lib.RibbonPermutation

variable {D : Type*}

/-- Exchanging the two generators leaves their component relation unchanged. -/
theorem componentSetoid_comm (α ρ : Perm D) :
    componentSetoid α ρ = componentSetoid ρ α := by
  apply Setoid.ext
  intro x y
  constructor <;> intro h <;>
    exact Relation.EqvGen.mono (fun _ _ hxy => hxy.symm) _ _ h

/-- Euler's bound for two arbitrary permutation generators. -/
theorem hypermap_bound [Fintype D] [DecidableEq D] (α ρ : Perm D) :
    Nat.card (CycleClasses α) + Nat.card (CycleClasses ρ) +
      Nat.card (CycleClasses (α * ρ)) ≤ Fintype.card D + 2 * Nat.card (Components α ρ) := by
  classical
  by_cases hid : ρ = 1
  · subst ρ
    rw [card_cycles_one]
    simp only [mul_one, Components, componentSetoid_comm α 1, componentSetoid_one,
      CycleClasses, Nat.card_eq_fintype_card]
    omega
  · obtain ⟨a, ha⟩ : ∃ a, ρ a ≠ a := by
      by_contra! h
      exact hid (by apply Equiv.ext; intro x; exact h x)
    let b := ρ a
    let γ := swap a b * ρ
    have hab : a ≠ b := Ne.symm ha
    have hsmall : γ.support.card < ρ.support.card := Perm.card_support_swap_mul ha
    have hsame : ρ.SameCycle a b := Perm.sameCycle_apply_right.mpr Perm.SameCycle.rfl
    have hv : Nat.card (CycleClasses γ) = Nat.card (CycleClasses ρ) + 1 :=
      card_cycles_swap_mul_of_same ρ a b hab hsame
    have hc := card_mergeSetoid (componentSetoid α γ) a b
    rw [← components_split_merge α ρ a b hsame] at hc
    change Nat.card (Components α γ) = Nat.card (Components α ρ) +
      if componentSetoid α γ a b then 0 else 1 at hc
    have he : α * γ = swap (α a) (α b) * (α * ρ) := by
      dsimp only [γ]
      rw [← mul_assoc, mul_swap_eq_swap_mul, mul_assoc]
    have hf := card_cycles_swap_mul (α * ρ) (α a) (α b) (α.injective.ne hab)
    rw [← he] at hf
    have ih := hypermap_bound α γ
    by_cases hconn : componentSetoid α γ a b
    · rw [if_pos hconn] at hc
      by_cases hs : (α * ρ).SameCycle (α a) (α b) <;>
        simp only [hs, reduceIte] at hf <;> omega
    · rw [if_neg hconn] at hc
      have hface : ¬ (α * γ).SameCycle (α a) (α b) := by
        intro hh
        apply hconn
        exact (componentSetoid α γ).trans (component_left α γ a)
          ((componentSetoid α γ).trans (sameCycle_face_component α γ hh)
            ((componentSetoid α γ).symm (component_left α γ b)))
      have hback : swap (α a) (α b) * (α * γ) = α * ρ := by rw [he]; simp
      have hf' := card_cycles_swap_mul_of_not_same (α * γ) (α a) (α b) hface
      rw [hback] at hf'
      omega
termination_by ρ.support.card

/-- Splitting a vertex of a spherical map along its cyclic order preserves sphericity. -/
theorem spherical_split_vertex_general [Fintype D] [DecidableEq D]
    (β ρ : Perm D) (a b : D)
    (hab : a ≠ b) (h : ρ.SameCycle a b) (hs : Spherical β ρ) :
    Spherical β (swap a b * ρ) := by
  classical
  let ρ' := swap a b * ρ
  have hv : Nat.card (CycleClasses ρ') = Nat.card (CycleClasses ρ) + 1 :=
    card_cycles_swap_mul_of_same ρ a b hab h
  have hc := card_mergeSetoid (componentSetoid β ρ') a b
  rw [← components_split_merge β ρ a b h] at hc
  change Nat.card (Components β ρ') = Nat.card (Components β ρ) +
    if componentSetoid β ρ' a b then 0 else 1 at hc
  have he : β * ρ' = swap (β a) (β b) * (β * ρ) := by
    dsimp only [ρ']
    rw [← mul_assoc, mul_swap_eq_swap_mul, mul_assoc]
  have hf := card_cycles_swap_mul (β * ρ) (β a) (β b) (β.injective.ne hab)
  rw [← he] at hf
  have hbnd := hypermap_bound β ρ'
  unfold Spherical at hs ⊢
  change Nat.card (CycleClasses β) + Nat.card (CycleClasses ρ') +
    Nat.card (CycleClasses (β * ρ')) = Fintype.card D + 2 * Nat.card (Components β ρ')
  by_cases hconn : componentSetoid β ρ' a b
  · rw [if_pos hconn] at hc
    by_cases hsame : (β * ρ).SameCycle (β a) (β b) <;>
      simp only [hsame, reduceIte] at hf <;> omega
  · rw [if_neg hconn] at hc
    have hface : ¬ (β * ρ').SameCycle (β a) (β b) := by
      intro hh
      apply hconn
      exact (componentSetoid β ρ').trans (component_left β ρ' a)
        ((componentSetoid β ρ').trans (sameCycle_face_component β ρ' hh)
          ((componentSetoid β ρ').symm (component_left β ρ' b)))
    have hback : swap (β a) (β b) * (β * ρ') = β * ρ := by rw [he]; simp
    have hf' := card_cycles_swap_mul_of_not_same (β * ρ') (β a) (β b) hface
    rw [hback] at hf'
    omega


/-- Splitting one face of a spherical hypermap preserves its Euler identity. -/
theorem spherical_split_face [Fintype D] [DecidableEq D]
    (α ρ : Perm D) (a b : D) (hab : a ≠ b)
    (h : (α * ρ).SameCycle a b) (hs : Spherical α ρ) :
    Spherical (swap a b * α) ρ := by
  classical
  let γ := swap a b * α
  have hprod : γ * ρ = swap a b * (α * ρ) := by simp only [γ, mul_assoc]
  have hf := card_cycles_swap_mul_of_same (α * ρ) a b hab h
  rw [← hprod] at hf
  by_cases hsame : α.SameCycle a b
  · have hv : Nat.card (CycleClasses γ) = Nat.card (CycleClasses α) + 1 :=
      card_cycles_swap_mul_of_same α a b hab hsame
    have hc := card_mergeSetoid (componentSetoid ρ γ) a b
    rw [← components_split_merge ρ α a b hsame] at hc
    have hcomm₁ : Components ρ γ = Components γ ρ := by
      unfold Components; rw [componentSetoid_comm]
    have hcomm₂ : Components ρ α = Components α ρ := by
      unfold Components; rw [componentSetoid_comm]
    change Nat.card (Components ρ γ) = Nat.card (Components ρ α) + _ at hc
    rw [hcomm₁, hcomm₂] at hc
    have hbnd := hypermap_bound γ ρ
    unfold Spherical at hs ⊢
    change Nat.card (CycleClasses γ) + Nat.card (CycleClasses ρ) +
      Nat.card (CycleClasses (γ * ρ)) = Fintype.card D + 2 * Nat.card (Components γ ρ)
    split_ifs at hc <;> omega
  · have hv : Nat.card (CycleClasses α) = Nat.card (CycleClasses γ) + 1 :=
      card_cycles_swap_mul_of_not_same α a b hsame
    have hj : γ.SameCycle a b :=
      Submission.Lib.PermutationPotentials.CycleSwaps.sameCycle_swap_mul_of_not_sameCycle
        α a b hsame
    have hc := components_split_merge ρ γ a b hj
    have hrecover : swap a b * γ = α := by simp [γ]
    rw [hrecover, componentSetoid_comm ρ α, componentSetoid_comm ρ γ] at hc
    rw [mergeSetoid_eq_of_rel _ _ _ (sameCycle_face_component α ρ h)] at hc
    have hcc : Nat.card (Components γ ρ) = Nat.card (Components α ρ) := by
      unfold Components; rw [hc]
    unfold Spherical at hs ⊢
    change Nat.card (CycleClasses γ) + Nat.card (CycleClasses ρ) +
      Nat.card (CycleClasses (γ * ρ)) = Fintype.card D + 2 * Nat.card (Components γ ρ)
    omega

/-- Multiplying a vertex rotation by the other generator preserves components. -/
theorem componentSetoid_mul (α ρ : Perm D) :
    componentSetoid α (α * ρ) = componentSetoid α ρ := by
  apply Setoid.ext
  intro x y
  constructor <;> intro h
  · induction h with
    | rel x y hxy =>
      rcases hxy with rfl | rfl
      · exact component_left α ρ x
      · exact (componentSetoid α ρ).trans (component_right α ρ x) (component_left α ρ (ρ x))
    | refl => exact (componentSetoid α ρ).refl _
    | symm x y h ih => exact (componentSetoid α ρ).symm ih
    | trans x y z h₁ h₂ ih₁ ih₂ => exact (componentSetoid α ρ).trans ih₁ ih₂
  · induction h with
    | rel x y hxy =>
      rcases hxy with rfl | rfl
      · exact component_left α (α * ρ) x
      · exact (componentSetoid α (α * ρ)).trans (component_right α (α * ρ) x)
          ((componentSetoid α (α * ρ)).symm (component_left α (α * ρ) (ρ x)))
    | refl => exact (componentSetoid α (α * ρ)).refl _
    | symm x y h ih => exact (componentSetoid α (α * ρ)).symm ih
    | trans x y z h₁ h₂ ih₁ ih₂ => exact (componentSetoid α (α * ρ)).trans ih₁ ih₂

/-- Interchanging vertices and faces at an involutive pairing preserves sphericity. -/
theorem spherical_dual_involution [Fintype D] (α ρ : Perm D)
    (hα : Function.Involutive α) : Spherical α (α * ρ) ↔ Spherical α ρ := by
  have hsq : α * (α * ρ) = ρ := by
    apply Equiv.ext; intro x; exact hα (ρ x)
  unfold Spherical Components
  rw [hsq, componentSetoid_mul]
  omega

/-- Swapping the two factors does not change their cycle count. -/
theorem card_cycles_mul_comm (α ρ : Perm D) :
    Nat.card (CycleClasses (α * ρ)) = Nat.card (CycleClasses (ρ * α)) := by
  apply card_cycles_congr α.symm
  intro x
  simp only [Perm.mul_apply, Equiv.apply_symm_apply, Equiv.symm_apply_apply]

/-- The two generators have symmetric roles in the hypermap Euler identity. -/
theorem spherical_comm [Fintype D] (α ρ : Perm D) :
    Spherical α ρ ↔ Spherical ρ α := by
  unfold Spherical Components
  rw [card_cycles_mul_comm α ρ, componentSetoid_comm α ρ]
  omega

/-- Bypassing one incidence in both generators preserves a spherical hypermap. -/
theorem spherical_removeNone [Fintype D] (α ρ : Perm (Option D))
    (hs : Spherical α ρ) : Spherical α.removeNone ρ.removeNone := by
  classical
  let γ := swap none (α none) * α
  have hγ : γ none = none := by simp [γ, Perm.mul_apply]
  have hremove : γ.removeNone = α.removeNone := by
    apply Equiv.optionCongr_injective
    rw [optionCongr_removeNone_of_fixed γ hγ, map_equiv_removeNone]
  have hsγ : Spherical γ ρ := by
    by_cases hfix : α none = none
    · have hγeq : γ = α := by
        apply Equiv.ext
        intro x
        simp [γ, hfix, Perm.mul_apply]
      simpa only [hγeq] using hs
    · have hc := spherical_split_vertex_general ρ α none (α none) (Ne.symm hfix)
        (Perm.sameCycle_apply_right.mpr Perm.SameCycle.rfl) ((spherical_comm α ρ).mp hs)
      exact (spherical_comm ρ γ).mp hc
  rw [← hremove]
  exact spherical_removeNone_of_fixed γ ρ hγ hsγ

/-- The hypermap determined by two noncrossing involutions is spherical. -/
theorem spherical_noncrossing_hypermap {n : ℕ} (β τ : Perm (Fin n))
    (hβ : Function.Involutive β) (hτ : Function.Involutive τ)
    (hnβ : Noncrossing β) (hnτ : Noncrossing τ) :
    Spherical (β * τ) (τ * finRotate n) := by
  classical
  by_cases hid : β = 1
  · simp only [hid, one_mul]
    exact (spherical_dual_involution τ (finRotate n) hτ).mpr
      (spherical_noncrossing τ hτ hnτ)
  · have hex : ∃ a, a < β a := by
      have hm : ∃ x, β x ≠ x := by
        by_contra! h
        exact hid (by apply Equiv.ext; intro x; exact h x)
      obtain ⟨x, hx⟩ := hm
      rcases lt_or_gt_of_ne hx with hlt | hgt
      · exact ⟨β x, by simpa only [hβ x] using hlt⟩
      · exact ⟨x, hgt⟩
    obtain ⟨a, ha⟩ := hex
    let γ := swap a (β a) * β
    have hγ : Function.Involutive γ := unpair_involutive β hβ a
    have hsmall : γ.support.card < β.support.card :=
      Perm.card_support_swap_mul (ne_of_gt ha)
    have ih := spherical_noncrossing_hypermap γ τ hγ hτ
      (noncrossing_unpair β hβ hnβ a) hnτ
    have hprod : (γ * τ) * (τ * finRotate n) = γ * finRotate n := by
      have ht : τ * τ = 1 := by apply Equiv.ext; intro x; exact hτ x
      calc
        _ = γ * (τ * τ) * finRotate n := by simp only [mul_assoc]
        _ = _ := by rw [ht, mul_one]
    have hface : ((γ * τ) * (τ * finRotate n)).SameCycle a (β a) := by
      rw [hprod]
      exact sameCycle_unpair β hβ hnβ a ha
    have hc := spherical_split_face (γ * τ) (τ * finRotate n) a (β a)
      (ne_of_lt ha) hface ih
    simpa only [γ, ← mul_assoc, swap_mul_self, one_mul] using hc
termination_by β.support.card

end Submission.Obl.RankRibbonSmoothingEuler
