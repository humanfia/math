/-
Adapted from: here:o044

Finite packet preparation, session x0225, branch x0225.
Source: Submission/Obl/br3_endpoint_packet_moment_of_positive_transport/Prediction.lean (commits 8b1788e and 0e2356f).
-/

import Mathlib

/-!
Deterministic prediction from two copies independent conditional on a coarse
cell. This is the final finite selection step in Section 11's prediction
lemma. The relation may be angle proximity of aperture normals; no metric
or symmetry assumption is needed for the selection itself.
-/

namespace Submission.Lib.BR3PacketPreparation

open scoped BigOperators

/-- Choosing, in each cell, a center with largest nearby mass retains at
least the probability that two conditionally independent samples are near.
The whole coarse marginal is kept, and zero-mass cells are allowed. -/
theorem exists_predictor_of_conditional_copies
    {P D : Type*} [Fintype P] [Fintype D] [Nonempty D]
    (p : P → D → ℝ) (hp : ∀ i j, 0 ≤ p i j)
    (near : D → D → Prop) [DecidableRel near] :
    ∃ predict : P → D,
      (∑ i, ∑ j, ∑ k, if near j k then
        p i j * p i k / (∑ l, p i l) else 0) ≤
      ∑ i, ∑ k, if near (predict i) k then p i k else 0 := by
  classical
  let mass (i : P) (j : D) : ℝ := ∑ k, if near j k then p i k else 0
  have hmax (i : P) : ∃ j : D, ∀ k : D, mass i k ≤ mass i j := by
    obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (mass i)
      Finset.univ_nonempty
    exact ⟨j, fun k => hj k (Finset.mem_univ k)⟩
  choose predict hpred using hmax
  refine ⟨predict, Finset.sum_le_sum fun i _ => ?_⟩
  change (∑ j, ∑ k, if near j k then p i j * p i k / (∑ l, p i l) else 0) ≤
    mass i (predict i)
  by_cases hzero : (∑ l, p i l) = 0
  · simp only [hzero, div_zero, ite_self, Finset.sum_const_zero]
    exact Finset.sum_nonneg fun k _ => by
      split_ifs <;> first | exact hp i k | exact le_refl 0
  · have hrow : 0 ≤ ∑ l, p i l := Finset.sum_nonneg fun l _ => hp i l
    calc
      _ = ∑ j, (p i j / (∑ l, p i l)) * mass i j := by
        apply Finset.sum_congr rfl
        intro j _
        dsimp only [mass]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        split_ifs <;> ring
      _ ≤ ∑ j, (p i j / (∑ l, p i l)) * mass i (predict i) := by
        apply Finset.sum_le_sum
        intro j _
        exact mul_le_mul_of_nonneg_left (hpred i j) (div_nonneg (hp i j) hrow)
      _ = mass i (predict i) := by
        rw [← Finset.sum_mul, ← Finset.sum_div, div_self hzero, one_mul]

end Submission.Lib.BR3PacketPreparation
