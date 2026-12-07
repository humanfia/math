/-
Signed finite subtree pruning and controlled branching profiles.

Adapted from: here:o192
Own session x0732 proofs in WeightedPruning.lean (commit2b85af5) and
BranchingSchedule.lean, prepared for the common slope-thinning step.
-/

import Submission.Lib.BR3TreePruning.Core

namespace Submission.Lib.BR3TreePruning

/-- Spend the available branching increments up to a prescribed cumulative
barrier. No future increment is used before it becomes available. -/
def clippedPrefix (b h : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => min (clippedPrefix b h k + b k) (h (k + 1))

theorem clippedPrefix_le (b h : ℕ → ℕ) (k : ℕ) : clippedPrefix b h k ≤ h k := by
  cases k with
  | zero => exact Nat.zero_le _
  | succ k => exact min_le_right _ _

theorem clippedPrefix_step_le (b h : ℕ → ℕ) (k : ℕ) :
    clippedPrefix b h (k + 1) ≤ clippedPrefix b h k + b k := min_le_left _ _

theorem clippedPrefix_step_ge (b h : ℕ → ℕ) (hh : Monotone h) (k : ℕ) :
    clippedPrefix b h k ≤ clippedPrefix b h (k + 1) := by
  apply le_min (Nat.le_add_right _ _)
  exact (clippedPrefix_le b h k).trans (hh (Nat.le_succ k))

theorem clippedPrefix_mono (b h : ℕ → ℕ) (hh : Monotone h) :
    Monotone (clippedPrefix b h) :=
  monotone_nat_of_le_succ (clippedPrefix_step_ge b h hh)

/-- The increment at each level is a legitimate smaller branching exponent. -/
theorem clippedPrefix_increment_le (b h : ℕ → ℕ) (k : ℕ) :
    clippedPrefix b h (k + 1) - clippedPrefix b h k ≤ b k := by
  have hh := clippedPrefix_step_le b h k
  omega

theorem sum_clippedPrefix_increments (b h : ℕ → ℕ) (hh : Monotone h) (k : ℕ) :
    (∑ i ∈ Finset.range k, (clippedPrefix b h (i + 1) - clippedPrefix b h i)) =
      clippedPrefix b h k := by
  induction k with
  | zero => simp [clippedPrefix]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have hm := clippedPrefix_step_ge b h hh k
    omega

/-- Some previous contact with the barrier explains the entire current
deficit. This prevents accumulation of the interval error over levels. -/
theorem clippedPrefix_contact (b h : ℕ → ℕ) (hh0 : h 0 = 0) (k : ℕ) :
    ∃ j ≤ k, clippedPrefix b h k + (∑ i ∈ Finset.range j, b i) =
      (∑ i ∈ Finset.range k, b i) + h j := by
  induction k with
  | zero => exact ⟨0, le_rfl, by simp [clippedPrefix, hh0]⟩
  | succ k ih =>
    by_cases hstep : clippedPrefix b h k + b k ≤ h (k + 1)
    · obtain ⟨j, hj, heq⟩ := ih
      refine ⟨j, by omega, ?_⟩
      simp only [clippedPrefix, min_eq_left hstep, Finset.sum_range_succ]
      omega
    · refine ⟨k + 1, le_rfl, ?_⟩
      rw [clippedPrefix, min_eq_right (le_of_not_ge hstep)]
      omega

/-- An interval capacity bound controls the loss at every prefix by the
same error, with no factor depending on the depth. -/
theorem clippedPrefix_lower (b h : ℕ → ℕ) (hh0 : h 0 = 0) (k E : ℕ)
    (hcapacity : ∀ j ≤ k, h k + (∑ i ∈ Finset.range j, b i) ≤
      h j + (∑ i ∈ Finset.range k, b i) + E) :
    h k ≤ clippedPrefix b h k + E := by
  obtain ⟨j, hj, heq⟩ := clippedPrefix_contact b h hh0 k
  have hh := hcapacity j hj
  omega

/-- Produce a smaller integral branching profile following any monotone
barrier whose interval deficits are uniformly bounded. -/
theorem exists_branching_schedule (b h : ℕ → ℕ) (hh : Monotone h) (hh0 : h 0 = 0)
    (n E : ℕ)
    (hcapacity : ∀ k ≤ n, ∀ j ≤ k,
      h k + (∑ i ∈ Finset.range j, b i) ≤
        h j + (∑ i ∈ Finset.range k, b i) + E) :
    ∃ a : ℕ → ℕ, (∀ k, a k ≤ b k) ∧
      ∀ k ≤ n, (∑ i ∈ Finset.range k, a i) ≤ h k ∧
        h k ≤ (∑ i ∈ Finset.range k, a i) + E := by
  let a := fun k => clippedPrefix b h (k + 1) - clippedPrefix b h k
  refine ⟨a, clippedPrefix_increment_le b h, ?_⟩
  intro k hk
  change (∑ i ∈ Finset.range k, (clippedPrefix b h (i + 1) - clippedPrefix b h i)) ≤ h k ∧
    h k ≤ (∑ i ∈ Finset.range k, (clippedPrefix b h (i + 1) - clippedPrefix b h i)) + E
  rw [sum_clippedPrefix_increments b h hh]
  exact ⟨clippedPrefix_le b h k, clippedPrefix_lower b h hh0 k E (hcapacity k hk)⟩

/-- A source profile within `E` of a line of slope `c` contains a smaller
integral profile within `2E+3` of any line of slope `s` between zero and `c`.
The error does not accumulate with the depth. -/
theorem exists_linear_schedule (b : ℕ → ℕ) (n : ℕ) {s c E : ℝ}
    (hs : 0 ≤ s) (hsc : s ≤ c) (hE : 0 ≤ E)
    (hprofile : ∀ k ≤ n,
      c * k - E ≤ ((∑ i ∈ Finset.range k, b i : ℕ) : ℝ) ∧
        ((∑ i ∈ Finset.range k, b i : ℕ) : ℝ) ≤ c * k + E) :
    ∃ a : ℕ → ℕ, (∀ k, a k ≤ b k) ∧
      ∀ k ≤ n,
        s * k - (2 * E + 3) ≤ ((∑ i ∈ Finset.range k, a i : ℕ) : ℝ) ∧
          ((∑ i ∈ Finset.range k, a i : ℕ) : ℝ) ≤ s * k := by
  let h : ℕ → ℕ := fun k => ⌊s * (k : ℝ)⌋₊
  have hh : Monotone h := by
    intro j k hjk
    exact Nat.floor_mono (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hjk) hs)
  have hh0 : h 0 = 0 := by simp [h]
  let E' : ℕ := ⌈2 * E + 1⌉₊
  have hcapacity : ∀ k ≤ n, ∀ j ≤ k,
      h k + (∑ i ∈ Finset.range j, b i) ≤
        h j + (∑ i ∈ Finset.range k, b i) + E' := by
    intro k hk j hjk
    have hpk := (hprofile k hk).1
    have hpj := (hprofile j (hjk.trans hk)).2
    have hhk : (h k : ℝ) ≤ s * k := Nat.floor_le (mul_nonneg hs (Nat.cast_nonneg k))
    have hhj : s * j < (h j : ℝ) + 1 := Nat.lt_floor_add_one _
    have hEE : 2 * E + 1 ≤ (E' : ℝ) := Nat.le_ceil _
    have horder : s * k + c * j ≤ s * j + c * k := by
      have hm := mul_nonneg (sub_nonneg.mpr hsc)
        (sub_nonneg.mpr (Nat.cast_le.mpr hjk : (j : ℝ) ≤ k))
      nlinarith only [hm]
    exact_mod_cast (show (h k : ℝ) + ((∑ i ∈ Finset.range j, b i : ℕ) : ℝ) ≤
      (h j : ℝ) + ((∑ i ∈ Finset.range k, b i : ℕ) : ℝ) + (E' : ℝ) by linarith)
  obtain ⟨a, hab, ha⟩ := exists_branching_schedule b h hh hh0 n E' hcapacity
  refine ⟨a, hab, ?_⟩
  intro k hk
  have hak := ha k hk
  have hlo : (h k : ℝ) ≤ ((∑ i ∈ Finset.range k, a i : ℕ) : ℝ) + E' := by
    exact_mod_cast hak.2
  have hhi : ((∑ i ∈ Finset.range k, a i : ℕ) : ℝ) ≤ (h k : ℝ) :=
    Nat.cast_le.mpr hak.1
  have hhk : (h k : ℝ) ≤ s * k := Nat.floor_le (mul_nonneg hs (Nat.cast_nonneg k))
  have hhkl : s * k < (h k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hEE : (E' : ℝ) < 2 * E + 2 := by
    simpa only [add_assoc, one_add_one_eq_two] using
      Nat.ceil_lt_add_one (by linarith : 0 ≤ 2 * E + 1)
  exact ⟨by linarith, hhi.trans hhk⟩

end Submission.Lib.BR3TreePruning
