import Mathlib

/-! Original-mass budgets for overlapping integer windows in the initial atlas. -/

namespace Submission.Obl.k4_scalar_initial_true_horizon

open MeasureTheory Set
open scoped ENNReal BigOperators

/-- A fixed integer lies in at most `2R+1` windows of radius `R`. -/
theorem integer_windows_overlap (F : Finset ℤ) (R : ℕ) (b : ℤ) :
    ((F.filter (fun m : ℤ => b ∈ Icc (m - (R : ℤ)) (m + (R : ℤ)))).card) ≤ 2 * R + 1 := by
  classical
  have hsub : F.filter (fun m : ℤ => b ∈ Icc (m - (R : ℤ)) (m + (R : ℤ))) ⊆ Finset.Icc (b - (R : ℤ)) (b + (R : ℤ)) := by
    intro m hm
    have h := (Finset.mem_filter.mp hm).2
    simp only [mem_Icc] at h
    simp only [Finset.mem_Icc]
    omega
  have hc : (Finset.Icc (b - (R : ℤ)) (b + R)).card = 2 * R + 1 := by
    rw [Int.card_Icc]
    omega
  exact (Finset.card_le_card hsub).trans_eq hc

/-- Summing an arbitrary finite collection of hidden-bin windows charges each
original point at most `2R+1` times. -/
theorem integer_window_mass_le {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (b : α → ℤ) (hb : Measurable b) (F : Finset ℤ) (R : ℕ) :
    (∑ m ∈ F, μ {z | b z ∈ Icc (m - R) (m + R)}) ≤
      (2 * R + 1 : ℕ) * μ univ := by
  classical
  let S : ℤ → Set α := fun m => {z | b z ∈ Icc (m - R) (m + R)}
  have hS : ∀ m, MeasurableSet (S m) := fun m => hb measurableSet_Icc
  calc
    _ = ∫⁻ z, ∑ m ∈ F, (S m).indicator (fun _ => (1 : ℝ≥0∞)) z ∂μ := by
      rw [lintegral_finsetSum _ (fun m _ => measurable_const.indicator (hS m))]
      simp only [lintegral_indicator_const (hS _), one_mul, S]
    _ ≤ ∫⁻ _z, (2 * R + 1 : ℕ) ∂μ := by
      apply lintegral_mono
      intro z
      have heq : (∑ m ∈ F, (S m).indicator (fun _ => (1 : ℝ≥0∞)) z) =
          ((F.filter (fun m : ℤ => b z ∈ Icc (m - (R : ℤ)) (m + (R : ℤ)))).card : ℝ≥0∞) := by
        simp only [S, Finset.card_eq_sum_ones, Finset.sum_filter, Nat.cast_sum, Nat.cast_one]
        apply Finset.sum_congr rfl
        intro m _
        by_cases h : b z ∈ Icc (m - R) (m + R) <;>
          simp only [Set.indicator_apply, mem_ofPred_eq, h, ite_true, ite_false, Nat.cast_one, Nat.cast_zero]
      change (∑ m ∈ F, (S m).indicator (fun _ => (1 : ℝ≥0∞)) z) ≤ ((2 * R + 1 : ℕ) : ℝ≥0∞)
      rw [heq]
      exact_mod_cast integer_windows_overlap F R (b z)
    _ = _ := lintegral_const _

end Submission.Obl.k4_scalar_initial_true_horizon
