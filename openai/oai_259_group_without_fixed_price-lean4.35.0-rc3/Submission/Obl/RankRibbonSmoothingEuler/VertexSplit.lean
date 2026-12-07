import Submission.Lib.RibbonPermutation

set_option autoImplicit false

namespace Submission.Obl.RankRibbonSmoothingEuler

open Equiv Submission.Lib.RibbonPermutation

variable {D : Type*}

private theorem components_le (β ρ : Perm D) (r : Setoid D)
    (hβ : ∀ x, r x (β x)) (hρ : ∀ x, r x (ρ x))
    {x y : D} (h : componentSetoid β ρ x y) : r x y := by
  induction h with
  | rel x y hxy =>
    rcases hxy with rfl | rfl
    · exact hβ x
    · exact hρ x
  | refl => exact r.refl _
  | symm x y h ih => exact r.symm ih
  | trans x y z h₁ h₂ ih₁ ih₂ => exact r.trans ih₁ ih₂

private theorem related_swap [DecidableEq D] (r : Setoid D) {a b : D}
    (h : r a b) (z : D) : r z (swap a b z) := by
  by_cases ha : z = a
  · subst z; simpa only [swap_apply_left] using h
  · by_cases hb : z = b
    · subst z; simpa only [swap_apply_right] using r.symm h
    · rw [swap_apply_of_ne_of_ne ha hb]

/-- Cutting one vertex only separates the components at the two cut points. -/
theorem components_split_merge [DecidableEq D] (β ρ : Perm D) (a b : D)
    (h : ρ.SameCycle a b) :
    componentSetoid β ρ = mergeSetoid (componentSetoid β (swap a b * ρ)) a b := by
  let r := componentSetoid β ρ
  let s := componentSetoid β (swap a b * ρ)
  let t := mergeSetoid s a b
  have hab : r a b := sameCycle_right_component β ρ h
  have ht : t a b := mergeSetoid_pair s a b
  have hst : ∀ {x y}, s x y → t x y := fun h => mergeSetoid_of_rel s a b h
  have hrt : ∀ {x y}, r x y → t x y := by
    apply components_le β ρ t
    · intro x; exact hst (component_left β (swap a b * ρ) x)
    · intro x
      exact t.trans (hst (component_right β (swap a b * ρ) x))
        (t.symm (related_swap t ht (ρ x)))
  have hsr : ∀ {x y}, s x y → r x y := by
    apply components_le β (swap a b * ρ) r
    · exact component_left β ρ
    · intro x
      exact r.trans (component_right β ρ x) (related_swap r hab (ρ x))
  apply Setoid.ext
  intro x y
  constructor
  · exact hrt
  · intro hxy
    induction hxy with
    | rel x y hxy =>
      rcases hxy with hxy | ⟨rfl, rfl⟩
      · exact hsr hxy
      · exact hab
    | refl => exact r.refl _
    | symm x y h ih => exact r.symm ih
    | trans x y z h₁ h₂ ih₁ ih₂ => exact r.trans ih₁ ih₂

/-- Splitting a vertex of a spherical map along its cyclic order preserves sphericity. -/
theorem spherical_split_vertex [Fintype D] [DecidableEq D]
    (β ρ : Perm D) (hβ : Function.Involutive β) (a b : D)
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
  have hbnd := euler_bound β ρ' hβ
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

end Submission.Obl.RankRibbonSmoothingEuler
