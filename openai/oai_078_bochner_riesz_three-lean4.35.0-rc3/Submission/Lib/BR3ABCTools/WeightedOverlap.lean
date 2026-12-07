/- Adapted from: here:o088
 Independent weighted ABC and probability helpers. -/

import Mathlib

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Submission.Lib.BR3ABCTools

/-- A probability average above a threshold has a positive-mass witness above it. -/
theorem positive_weight_witness {I : Type*} (C : Finset I) (ω f : I → ℝ)
    (hω : ∀ i ∈ C, 0 ≤ ω i) (hprob : (∑ i ∈ C, ω i) = 1)
    {q : ℝ} (havg : q ≤ ∑ i ∈ C, ω i * f i) :
    ∃ i ∈ C, 0 < ω i ∧ q ≤ f i := by
  classical
  have hsome : ∃ i ∈ C, 0 < ω i := by
    by_contra h
    push Not at h
    have hz : ∑ i ∈ C, ω i ≤ 0 := Finset.sum_nonpos (fun i hi => h i hi)
    linarith
  obtain ⟨i₀, hi₀, hω₀⟩ := hsome
  by_contra h
  push Not at h
  have hle (i : I) (hi : i ∈ C) : ω i * f i ≤ ω i * q := by
    by_cases hz : ω i = 0
    · simp [hz]
    · have hp : 0 < ω i := lt_of_le_of_ne (hω i hi) (Ne.symm hz)
      exact mul_le_mul_of_nonneg_left (h i hi hp).le (hω i hi)
  have hstrict : ω i₀ * f i₀ < ω i₀ * q :=
    mul_lt_mul_of_pos_left (h i₀ hi₀ hω₀) hω₀
  have hsum := Finset.sum_lt_sum hle ⟨i₀, hi₀, hstrict⟩
  rw [← Finset.sum_mul, hprob, one_mul] at hsum
  exact (not_lt_of_ge havg) hsum

/-- A large average of values in `[0,1]` leaves a large mass of popular values. -/
theorem popular_weight_mass {I : Type*} (C : Finset I) (ω f : I → ℝ)
    (hω : ∀ i ∈ C, 0 ≤ ω i) (hprob : (∑ i ∈ C, ω i) = 1)
    {q : ℝ} (hq : 0 ≤ q) (hupper : ∀ i ∈ C, f i ≤ 1)
    (havg : q ≤ ∑ i ∈ C, ω i * f i) :
    q / 2 ≤ ∑ i ∈ C.filter (fun i => q / 2 ≤ f i), ω i := by
  classical
  have hpoint (i : I) (hi : i ∈ C) : ω i * f i ≤
      (if q / 2 ≤ f i then ω i else 0) + (q / 2) * ω i := by
    split_ifs with hp
    · have hh := mul_le_mul_of_nonneg_left (hupper i hi) (hω i hi)
      nlinarith [mul_nonneg (show 0 ≤ q / 2 by positivity) (hω i hi)]
    · have hh := mul_le_mul_of_nonneg_left (le_of_not_ge hp) (hω i hi)
      nlinarith
  have hsum := Finset.sum_le_sum hpoint
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.mul_sum, hprob, mul_one] at hsum
  linarith

/-- Weighted intersection energy. The functions may be soft membership weights;
indicator functions give the overlap masses of an incomplete incidence graph. -/
theorem weighted_overlap_energy {X I : Type*} (P : Finset X) (C : Finset I)
    (μ : X → ℝ) (ω : I → ℝ) (g : I → X → ℝ)
    (hμ : ∀ x ∈ P, 0 ≤ μ x) (hprob : (∑ x ∈ P, μ x) = 1)
    {q : ℝ} (hq : 0 ≤ q)
    (havg : q ≤ ∑ i ∈ C, ω i * (∑ x ∈ P, μ x * g i x)) :
    q ^ 2 ≤ ∑ i ∈ C, ∑ j ∈ C,
      ω i * ω j * (∑ x ∈ P, μ x * g i x * g j x) := by
  let D (x : X) := ∑ i ∈ C, ω i * g i x
  let Q := ∑ x ∈ P, μ x * D x
  have hmean : (∑ i ∈ C, ω i * (∑ x ∈ P, μ x * g i x)) = Q := by
    dsimp [Q, D]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x hx
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hQ : q ≤ Q := by simpa only [hmean] using havg
  have hvariance : 0 ≤ ∑ x ∈ P, μ x * (D x - Q) ^ 2 :=
    Finset.sum_nonneg (fun x hx => mul_nonneg (hμ x hx) (sq_nonneg _))
  have hexpand : (∑ x ∈ P, μ x * (D x - Q) ^ 2) =
      (∑ x ∈ P, μ x * (D x) ^ 2) - Q ^ 2 := by
    have hpoly (x : X) : μ x * (D x - Q) ^ 2 =
        μ x * (D x) ^ 2 - (2 * Q) * (μ x * D x) + Q ^ 2 * μ x := by ring
    simp_rw [hpoly, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [← Finset.mul_sum, ← Finset.mul_sum, hprob]
    change (∑ x ∈ P, μ x * (D x) ^ 2) - 2 * Q * Q + Q ^ 2 * 1 = _
    ring
  have henergy : (∑ x ∈ P, μ x * (D x) ^ 2) =
      ∑ i ∈ C, ∑ j ∈ C, ω i * ω j * (∑ x ∈ P, μ x * g i x * g j x) := by
    calc
      _ = ∑ x ∈ P, ∑ i ∈ C, ∑ j ∈ C,
          μ x * (ω i * g i x) * (ω j * g j x) := by
        apply Finset.sum_congr rfl
        intro x hx
        dsimp [D]
        rw [pow_two, Finset.sum_mul_sum]
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        ring
      _ = ∑ i ∈ C, ∑ x ∈ P, ∑ j ∈ C,
          μ x * (ω i * g i x) * (ω j * g j x) := Finset.sum_comm
      _ = ∑ i ∈ C, ∑ j ∈ C, ∑ x ∈ P,
          μ x * (ω i * g i x) * (ω j * g j x) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact Finset.sum_comm
      _ = _ := by
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        apply Finset.sum_congr rfl
        intro x hx
        ring
  rw [hexpand] at hvariance
  rw [← henergy]
  nlinarith

/-- A positive-mass anchor has large overlaps with a positive mass of the original
parameter population. No common neighbor set is assumed in this selection step. -/
theorem popular_weighted_overlaps {X I : Type*} (P : Finset X) (C : Finset I)
    (μ : X → ℝ) (ω : I → ℝ) (g : I → X → ℝ)
    (hμ : ∀ x ∈ P, 0 ≤ μ x) (hμprob : (∑ x ∈ P, μ x) = 1)
    (hω : ∀ i ∈ C, 0 ≤ ω i) (hωprob : (∑ i ∈ C, ω i) = 1)
    (hg : ∀ i ∈ C, ∀ x ∈ P, 0 ≤ g i x ∧ g i x ≤ 1)
    {q : ℝ} (hq : 0 ≤ q)
    (havg : q ≤ ∑ i ∈ C, ω i * (∑ x ∈ P, μ x * g i x)) :
    ∃ a ∈ C, 0 < ω a ∧ q ^ 2 / 2 ≤
      ∑ j ∈ C.filter (fun j => q ^ 2 / 2 ≤ ∑ x ∈ P, μ x * g a x * g j x), ω j := by
  have he := weighted_overlap_energy P C μ ω g hμ hμprob hq havg
  have he' : q ^ 2 ≤ ∑ i ∈ C, ω i *
      (∑ j ∈ C, ω j * (∑ x ∈ P, μ x * g i x * g j x)) := by
    simpa only [Finset.mul_sum, mul_assoc] using he
  obtain ⟨a, ha, hapos, harow⟩ := positive_weight_witness C ω
    (fun i => ∑ j ∈ C, ω j * (∑ x ∈ P, μ x * g i x * g j x)) hω hωprob he'
  refine ⟨a, ha, hapos, popular_weight_mass C ω _ hω hωprob (sq_nonneg q) ?_ harow⟩
  intro j hj
  calc
    (∑ x ∈ P, μ x * g a x * g j x) ≤ ∑ x ∈ P, μ x := by
      apply Finset.sum_le_sum
      intro x hx
      have hprod : g a x * g j x ≤ 1 :=
        (mul_le_mul (hg a ha x hx).2 (hg j hj x hx).2 (hg j hj x hx).1 (by norm_num)).trans
          (by norm_num)
      calc
        μ x * g a x * g j x = μ x * (g a x * g j x) := by ring
        _ ≤ μ x * 1 := mul_le_mul_of_nonneg_left hprod (hμ x hx)
        _ = μ x := mul_one _
    _ = 1 := hμprob

end Submission.Lib.BR3ABCTools
