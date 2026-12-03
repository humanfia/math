/-
Adapted from: here:o040
Source: Submission/Obl/br3_transport_of_cap_bounds/PointOnlyChanges.lean,
branch x0145 through eba1ea21. Earlier attributions are retained below.
-/

import Mathlib

namespace Submission.Lib.BR3OriginalMiddle

open Finset

/-- A point-only density change uses the same normalization in the
joint law and point marginal, so it preserves comparison with the
original free-label law with exactly the original constant. -/
theorem point_only_change_label_comparison {P Θ : Type*}
    (q : P → Θ → ℝ) (μ : P → ℝ) (ν : Θ → ℝ) (weight : P → ℝ)
    {K M : ℝ} (hw : ∀ x, 0 ≤ weight x) (hM : 0 < M)
    (hcomp : ∀ x θ, q x θ ≤ K * μ x * ν θ) (x : P) (θ : Θ) :
    weight x * q x θ / M ≤ K * (weight x * μ x / M) * ν θ := by
  calc
    _ ≤ (weight x * (K * μ x * ν θ)) / M :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hcomp x θ) (hw x)) hM.le
    _ = _ := by ring

/-- The actual row marginal undergoes the same point-only change. -/
theorem point_only_change_row {P Θ : Type*} [Fintype Θ]
    (q : P → Θ → ℝ) (μ weight : P → ℝ) (M : ℝ)
    (hrow : ∀ x, ∑ θ, q x θ = μ x) (x : P) :
    (∑ θ, weight x * q x θ / M) = weight x * μ x / M := by
  rw [← sum_div, ← mul_sum, hrow]

/-- Normalizing a point-only change produces a probability whenever
its actual retained point mass is positive. -/
theorem point_only_change_total {P Θ : Type*} [Fintype P] [Fintype Θ]
    (q : P → Θ → ℝ) (μ weight : P → ℝ)
    (hrow : ∀ x, ∑ θ, q x θ = μ x)
    (hM : 0 < ∑ x, weight x * μ x) :
    (∑ x, ∑ θ, weight x * q x θ / (∑ y, weight y * μ y)) = 1 := by
  simp_rw [point_only_change_row q μ weight _ hrow]
  rw [← sum_div, div_self hM.ne']

/-- Restriction to a set of points is the special case used for the
simultaneous tuple core and subsequent finite point slices. -/
theorem point_only_restriction_label_comparison {P Θ : Type*} [DecidableEq P]
    (q : P → Θ → ℝ) (μ : P → ℝ) (ν : Θ → ℝ) (E : Finset P)
    {K M : ℝ} (hM : 0 < M)
    (hcomp : ∀ x θ, q x θ ≤ K * μ x * ν θ) (x : P) (θ : Θ) :
    (if x ∈ E then q x θ else 0) / M ≤
      K * ((if x ∈ E then μ x else 0) / M) * ν θ := by
  have h := point_only_change_label_comparison q μ ν
    (fun x => if x ∈ E then (1 : ℝ) else 0)
    (by intro x; split_ifs <;> norm_num) hM hcomp x θ
  by_cases hx : x ∈ E <;> simpa only [hx, ite_true, ite_false, one_mul, zero_mul] using h

end Submission.Lib.BR3OriginalMiddle
