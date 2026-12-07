import Submission.Lib.RibbonPermutation

set_option autoImplicit false

namespace Submission.Obl.RankRibbonSubmapEuler

open Equiv Submission.Lib.RibbonPermutation

variable {D T : Type*}

/-- An equivariant map takes ribbon components to ribbon components. -/
theorem component_map (α ρ : Perm D) (β σ : Perm T) (f : D → T)
    (ha : ∀ x, β (f x) = f (α x)) (hr : ∀ x, σ (f x) = f (ρ x))
    {x y : D} (h : componentSetoid α ρ x y) : componentSetoid β σ (f x) (f y) := by
  induction h with
  | rel x y h =>
    rcases h with rfl | rfl
    · rw [← ha]; exact component_left β σ _
    · rw [← hr]; exact component_right β σ _
  | refl => exact (componentSetoid β σ).refl _
  | symm x y h ih => exact (componentSetoid β σ).symm ih
  | trans x y z h₁ h₂ ih₁ ih₂ => exact (componentSetoid β σ).trans ih₁ ih₂

/-- Relabelling preserves the component relation. -/
theorem component_congr (α ρ : Perm D) (β σ : Perm T) (f : D ≃ T)
    (ha : ∀ x, β (f x) = f (α x)) (hr : ∀ x, σ (f x) = f (ρ x))
    (x y : D) : componentSetoid α ρ x y ↔ componentSetoid β σ (f x) (f y) := by
  constructor
  · exact component_map α ρ β σ f ha hr
  · have ha' (z : T) : α (f.symm z) = f.symm (β z) := by
      apply f.injective
      simpa using (ha (f.symm z)).symm
    have hr' (z : T) : ρ (f.symm z) = f.symm (σ z) := by
      apply f.injective
      simpa using (hr (f.symm z)).symm
    intro h
    simpa using component_map β σ α ρ f.symm ha' hr' h

/-- An equivariant relabelling preserves the spherical Euler identity. -/
theorem spherical_congr [Fintype D] [Fintype T]
    (α ρ : Perm D) (β σ : Perm T) (f : D ≃ T)
    (ha : ∀ x, β (f x) = f (α x)) (hr : ∀ x, σ (f x) = f (ρ x))
    (hs : Spherical α ρ) : Spherical β σ := by
  have hc := Nat.card_congr (Quotient.congr f (component_congr α ρ β σ f ha hr))
  have ha' := card_cycles_congr f α β ha
  have hr' := card_cycles_congr f ρ σ hr
  have hf := card_cycles_congr f (α * ρ) (β * σ) (fun x => by
    simp only [Perm.mul_apply, hr, ha])
  unfold Spherical at hs ⊢
  rw [← ha', ← hr', ← hf, ← hc, ← Fintype.card_congr f]
  exact hs

/-- Powers commute with relabelling. -/
theorem relabel_pow (f : D ≃ T) (ρ : Perm D) (n : ℕ) (x : D) :
    (f.permCongr ρ ^ n) (f x) = f ((ρ ^ n) x) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pow_succ', Perm.mul_apply, ih, permCongr_apply,
      symm_apply_apply]

end Submission.Obl.RankRibbonSubmapEuler
