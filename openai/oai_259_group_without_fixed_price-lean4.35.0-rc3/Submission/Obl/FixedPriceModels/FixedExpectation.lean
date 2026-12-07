import Submission.Obl.FixedPriceModels.RandomModel

/-! # Averaging the fixed-point fraction -/

namespace Submission.Obl.FixedPriceModels

open scoped BigOperators Classical

/-- Expected fixed fraction is the average of the individual fixed probabilities. -/
theorem expected_fixedFraction_eq (n : ℕ) (g : FreeGroup (Fin 100)) :
    (𝔼 p : Fin 100 → Equiv.Perm (Fin n), fixedFraction (randomModel p) g) =
      (∑ v : Fin n, probability
        (fun p : Fin 100 → Equiv.Perm (Fin n) => randomModel p g v = v)) / n := by
  classical
  unfold fixedFraction
  rw [← Finset.expect_div]
  congr 1
  have hcard (p : Fin 100 → Equiv.Perm (Fin n)) :
      (Set.ncard {v : Fin n | randomModel p g v = v} : ℝ) =
        ∑ v : Fin n, if randomModel p g v = v then (1 : ℝ) else 0 := by
    simp [Set.ncard_eq_toFinset_card']
  simp_rw [hcard]
  rw [Finset.expect_sum_comm]
  apply Finset.sum_congr rfl
  intro v hv
  unfold probability
  apply Finset.expect_congr rfl
  intro p hp
  split_ifs <;> rfl

/-- Sampling the starting vertex independently gives the same expected fraction. -/
theorem probability_joint_fixed_eq (n : ℕ) (g : FreeGroup (Fin 100)) :
    probability (fun z : (Fin 100 → Equiv.Perm (Fin n)) × Fin n =>
      randomModel z.1 g z.2 = z.2) =
        𝔼 p : Fin 100 → Equiv.Perm (Fin n), fixedFraction (randomModel p) g := by
  rw [probability_prod_eq_expect
    (fun (p : Fin 100 → Equiv.Perm (Fin n)) (v : Fin n) => randomModel p g v = v)]
  apply Finset.expect_congr rfl
  intro p hp
  rw [probability_eq_card]
  simp only [Fintype.card_fin, fixedFraction]

/-- Any uniform bound on the one-vertex fixed probabilities bounds the expected fraction. -/
theorem expected_fixedFraction_le {n : ℕ} (hn : 0 < n)
    (g : FreeGroup (Fin 100)) (b : ℝ)
    (hb : ∀ v : Fin n, probability
      (fun p : Fin 100 → Equiv.Perm (Fin n) => randomModel p g v = v) ≤ b) :
    (𝔼 p : Fin 100 → Equiv.Perm (Fin n), fixedFraction (randomModel p) g) ≤ b := by
  rw [expected_fixedFraction_eq]
  apply (div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr
  calc
    _ ≤ ∑ _ : Fin n, b := Finset.sum_le_sum (fun v hv => hb v)
    _ = b * n := by simp [mul_comm]

end Submission.Obl.FixedPriceModels
