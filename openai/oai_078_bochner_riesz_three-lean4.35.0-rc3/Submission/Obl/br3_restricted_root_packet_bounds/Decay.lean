import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Tactic

/-!
Adapted from session x0134, o016 branch x0134, LatticeDecay.lean
(commit 086aa55), developed in this LOT tree from pinned Mathlib.

Polynomial decay sums on finite populations with quadratic ball counts.
These are the lattice row and tail estimates used with the packet Gram
bounds in Lemma 9.2 of the supplied paper.
-/

namespace Submission.Obl.br3_restricted_root_packet_bounds

open Finset
open scoped BigOperators

/-- A quadratic ball-count bound gives a tail bound for every integer
power greater than the dimension. No bound on the population size enters. -/
theorem sum_inv_pow_le_of_quadratic_count {ι : Type*} (s : Finset ι) (d : ι → ℝ)
    {K R : ℝ} (hK : 0 ≤ K) (hR : 1 ≤ R)
    (hd : ∀ i ∈ s, R ≤ d i)
    (hcount : ∀ r : ℝ, 1 ≤ r →
      ((s.filter (fun i => d i ≤ r)).card : ℝ) ≤ K * r ^ 2)
    (m : ℕ) :
    ∑ i ∈ s, 1 / (d i) ^ (m + 3) ≤ 8 * K / R ^ (m + 1) := by
  classical
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hex (i : ι) : ∃ k : ℕ,
      (2 : ℝ) ^ k ≤ max 1 (d i / R) ∧ max 1 (d i / R) < 2 ^ (k + 1) :=
    exists_nat_pow_near (le_max_left _ _) (by norm_num)
  choose k hk using hex
  have hshell (i : ι) (hi : i ∈ s) :
      R * 2 ^ (k i) ≤ d i ∧ d i < R * 2 ^ (k i + 1) := by
    have hq : 1 ≤ d i / R := (one_le_div hRpos).2 (hd i hi)
    have H := hk i
    rw [max_eq_right hq] at H
    constructor
    · simpa only [mul_comm] using (le_div_iff₀ hRpos).1 H.1
    · have H' := (div_lt_iff₀ hRpos).1 H.2
      nlinarith
  let N := s.sup k + 1
  have hkN (i : ι) (hi : i ∈ s) : k i ∈ range N := by
    exact mem_range.mpr (Nat.lt_succ_of_le (le_sup hi))
  rw [← sum_fiberwise_of_maps_to hkN]
  have hcoef : 0 ≤ 4 * K / R ^ (m + 1) := by positivity
  have hbound (j : ℕ) :
      ∑ i ∈ s.filter (fun i => k i = j), 1 / (d i) ^ (m + 3) ≤
        (4 * K / R ^ (m + 1)) * (1 / 2 : ℝ) ^ j := by
    have h2j : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    have h2jp : (0 : ℝ) < 2 ^ j := by positivity
    have hc : ((s.filter (fun i => k i = j)).card : ℝ) ≤
        K * (R * 2 ^ (j + 1)) ^ 2 := by
      have hsub : s.filter (fun i => k i = j) ⊆
          s.filter (fun i => d i ≤ R * 2 ^ (j + 1)) := by
        intro i hi
        obtain ⟨hi, hij⟩ := mem_filter.mp hi
        apply mem_filter.mpr
        refine ⟨hi, ?_⟩
        simpa only [hij] using (hshell i hi).2.le
      exact (Nat.cast_le.mpr (card_le_card hsub)).trans
        (hcount _ (by nlinarith [one_le_pow₀ (a := (2 : ℝ)) (n := j + 1) (by norm_num)]))
    calc
      _ ≤ ∑ i ∈ s.filter (fun i => k i = j), 1 / (R * 2 ^ j) ^ (m + 3) := by
        apply sum_le_sum
        intro i hi
        obtain ⟨hi, hij⟩ := mem_filter.mp hi
        apply one_div_le_one_div_of_le (by positivity)
        apply pow_le_pow_left₀ (by positivity)
        simpa only [hij] using (hshell i hi).1
      _ = ((s.filter (fun i => k i = j)).card : ℝ) / (R * 2 ^ j) ^ (m + 3) := by
        simp [div_eq_mul_inv]
      _ ≤ (K * (R * 2 ^ (j + 1)) ^ 2) / (R * 2 ^ j) ^ (m + 3) := by
        exact div_le_div_of_nonneg_right hc (by positivity)
      _ = (4 * K / R ^ (m + 1)) * (1 / (2 ^ j) ^ (m + 1)) := by
        rw [show m + 3 = m + 1 + 2 by omega]
        simp only [pow_succ, mul_pow]
        field_simp
        ring
      _ ≤ (4 * K / R ^ (m + 1)) * (1 / 2 : ℝ) ^ j := by
        apply mul_le_mul_of_nonneg_left _ hcoef
        rw [div_pow, one_pow]
        apply one_div_le_one_div_of_le h2jp
        exact le_self_pow₀ h2j (by omega)
  calc
    _ ≤ ∑ j ∈ range N, (4 * K / R ^ (m + 1)) * (1 / 2 : ℝ) ^ j := by
      exact sum_le_sum fun j _ => hbound j
    _ = (4 * K / R ^ (m + 1)) * ∑ j ∈ range N, (1 / 2 : ℝ) ^ j := by
      rw [mul_sum]
    _ ≤ (4 * K / R ^ (m + 1)) * 2 :=
      mul_le_mul_of_nonneg_left (sum_geometric_two_le N) hcoef
    _ = _ := by ring

/-- A quadratic ball count controls the sum of a regularized decay kernel,
uniformly in the number of sites. -/
theorem sum_one_add_inv_pow_le {ι : Type*} (s : Finset ι) (d : ι → ℝ)
    {K : ℝ} (hK : 0 ≤ K) (hd : ∀ i ∈ s, 0 ≤ d i)
    (hcount : ∀ r : ℝ, 1 ≤ r →
      ((s.filter (fun i => d i ≤ r)).card : ℝ) ≤ K * r ^ 2)
    (m : ℕ) :
    ∑ i ∈ s, 1 / (1 + d i) ^ (m + 3) ≤ 8 * K := by
  classical
  simpa using sum_inv_pow_le_of_quadratic_count s (fun i => 1 + d i) hK le_rfl
    (fun i hi => by linarith [hd i hi])
    (fun r hr => (Nat.cast_le.mpr (card_le_card (by
      intro i hi
      obtain ⟨hi, hi'⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hi, by linarith⟩))).trans (hcount r hr)) m

/-- The far part of a regularized polynomial-decay row has the expected
two-dimensional tail power. -/
theorem sum_one_add_inv_pow_tail_le {ι : Type*} (s : Finset ι) (d : ι → ℝ)
    {K R : ℝ} (hK : 0 ≤ K) (hR : 1 ≤ R)
    (hcount : ∀ r : ℝ, 1 ≤ r →
      ((s.filter (fun i => d i ≤ r)).card : ℝ) ≤ K * r ^ 2)
    (m : ℕ) :
    ∑ i ∈ s.filter (fun i => R ≤ d i), 1 / (1 + d i) ^ (m + 3) ≤
      8 * K / R ^ (m + 1) := by
  classical
  apply sum_inv_pow_le_of_quadratic_count _ _ hK hR
  · intro i hi
    have H := (mem_filter.mp hi).2
    linarith
  · intro r hr
    apply le_trans (b := ((s.filter (fun i => d i ≤ r)).card : ℝ))
    · apply Nat.cast_le.mpr
      apply card_le_card
      intro i hi
      obtain ⟨hi, hi'⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨(mem_filter.mp hi).1, by linarith⟩
    · exact hcount r hr


end Submission.Obl.br3_restricted_root_packet_bounds
