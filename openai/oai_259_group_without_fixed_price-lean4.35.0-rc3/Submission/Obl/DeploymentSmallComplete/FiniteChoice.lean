import Mathlib
import Submission.Obl.FixedPriceModels.Counting

namespace Submission.Obl.DeploymentSmallComplete

open scoped BigOperators
open Submission.Obl.FixedPriceModels

variable {C : Type*} [Fintype C] [LinearOrder C]

/-- The atom selected by an ordering is the least atom met by the class. -/
def IsFirst (s : Finset C) (σ : Equiv.Perm C) (x : C) : Prop :=
  ∀ y ∈ s, σ x ≤ σ y

omit [Fintype C] in
lemma existsUnique_first (s : Finset C) (hs : s.Nonempty) (σ : Equiv.Perm C) :
    ∃! x, x ∈ s ∧ IsFirst s σ x := by
  obtain ⟨x, hx, hmin⟩ := s.exists_min_image σ hs
  refine ⟨x, ⟨hx, hmin⟩, ?_⟩
  rintro y ⟨hy, hfirst⟩
  exact σ.injective (le_antisymm (hfirst x hx) (hmin y hy))

lemma probability_first_eq (s : Finset C) {x y : C} (hx : x ∈ s) (hy : y ∈ s) :
    probability (fun σ : Equiv.Perm C => IsFirst s σ x) =
      probability (fun σ : Equiv.Perm C => IsFirst s σ y) := by
  classical
  let τ := Equiv.swap x y
  have hmem : ∀ z ∈ s, τ z ∈ s := by
    intro z hz
    by_cases hzx : z = x
    · subst z; simpa [τ] using hy
    by_cases hzy : z = y
    · subst z; simpa [τ] using hx
    simpa [τ, Equiv.swap_apply_of_ne_of_ne hzx hzy] using hz
  have he (σ : Equiv.Perm C) :
      IsFirst s (σ * τ) x ↔ IsFirst s σ y := by
    change (∀ z ∈ s, σ (τ x) ≤ σ (τ z)) ↔ _
    simp only [τ, Equiv.swap_apply_left]
    constructor
    · intro h z hz
      have := h (τ z) (hmem z hz)
      simpa [τ] using this
    · intro h z hz
      exact h (τ z) (hmem z hz)
  calc
    probability (fun σ : Equiv.Perm C => IsFirst s σ x) =
        probability (fun σ : Equiv.Perm C => IsFirst s (σ * τ) x) :=
      (probability_reindex (Equiv.mulRight τ) _).symm
    _ = _ := probability_congr he

lemma probability_first (s : Finset C) {x : C} (hx : x ∈ s) :
    probability (fun σ : Equiv.Perm C => IsFirst s σ x) = (s.card : ℝ)⁻¹ := by
  classical
  have hs : s.Nonempty := ⟨x, hx⟩
  have hsum (σ : Equiv.Perm C) :
      (∑ y ∈ s, if IsFirst s σ y then (1 : ℝ) else 0) = 1 := by
    obtain ⟨a, ha, huniq⟩ := existsUnique_first s hs σ
    rw [Finset.sum_eq_single a]
    · simp [ha.2]
    · intro b hb hba
      have hn : ¬ IsFirst s σ b := fun h => hba (huniq b ⟨hb, h⟩)
      simp [hn]
    · exact fun h => (h ha.1).elim
  have htotal : (∑ y ∈ s, probability (fun σ : Equiv.Perm C => IsFirst s σ y)) = 1 := by
    simp only [probability, Finset.expect_eq_sum_div_card]
    rw [← Finset.sum_div, Finset.sum_comm]
    simp_rw [hsum]
    simp
  have htotal' : (s.card : ℝ) * probability (fun σ : Equiv.Perm C => IsFirst s σ x) = 1 := by
    calc
      _ = ∑ y ∈ s, probability (fun σ : Equiv.Perm C => IsFirst s σ y) := by
        rw [Finset.sum_congr rfl (fun y hy => probability_first_eq s hy hx)]
        simp
      _ = 1 := htotal
  have hn : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_ne_zero
  rw [inv_eq_one_div]
  exact (eq_div_iff hn).mpr (by simpa [mul_comm] using htotal')

end Submission.Obl.DeploymentSmallComplete
