import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card.Arithmetic

/-! # Canonical rows and finite permutation model properties -/

namespace Submission.Obl.FixedPriceModels

/-- The row letters, including the identity in column zero. -/
def rowLetter (i : Fin 100) : FreeGroup (Fin 100) :=
  if i = 0 then 1 else FreeGroup.of i

@[simp] theorem rowLetter_zero : rowLetter 0 = 1 := by simp [rowLetter]

@[simp] theorem rowLetter_of_ne_zero {i : Fin 100} (hi : i ≠ 0) :
    rowLetter i = FreeGroup.of i := by simp [rowLetter, hi]

/-- The proportion of vertices fixed by one group element. -/
noncomputable def fixedFraction {n : ℕ} (σ : FreeGroup (Fin 100) →* Equiv.Perm (Fin n))
    (g : FreeGroup (Fin 100)) : ℝ :=
  (Set.ncard {v : Fin n | σ g v = v} : ℝ) / (n : ℝ)

theorem fixedFraction_nonneg {n : ℕ}
    (σ : FreeGroup (Fin 100) →* Equiv.Perm (Fin n)) (g : FreeGroup (Fin 100)) :
    0 ≤ fixedFraction σ g :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- The small-set expansion property used in the rank argument. -/
def Expands {n : ℕ} (α : ℝ) (σ : FreeGroup (Fin 100) →* Equiv.Perm (Fin n)) : Prop :=
  ∀ T : Finset (Fin n), 1 ≤ T.card → (T.card : ℝ) ≤ α * (n : ℝ) →
    96 * T.card < Set.ncard
      {v : Fin n | ∃ z ∈ T, ∃ i : Fin 100, σ ((rowLetter i)⁻¹) z = v}

end Submission.Obl.FixedPriceModels
