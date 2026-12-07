import Submission.Lib.BR3ApertureCoherence.FiniteConditioning

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut

open scoped BigOperators Classical
open Submission.Lib.BR3PacketFinite.Information

/-- A mixture of uniform laws on sets lying in distinct tag fibers has
exactly its mixing weights as its tag marginal. Zero-weight empty sets
require no artificial physical observations. -/
theorem fiberMass_uniform_tagged_rows {O J : Type*} [Fintype O] [Fintype J]
    [DecidableEq O] [DecidableEq J]
    (p : O → ℝ) (tag : O → J) (weight : J → ℝ) (cls : J → Finset O)
    (hne : ∀ j, weight j ≠ 0 → (cls j).Nonempty)
    (hpure : ∀ j o, o ∈ cls j → tag o = j)
    (hrow : ∀ o, p o = ∑ j, weight j *
      (if o ∈ cls j then 1 / ((cls j).card : ℝ) else 0)) (j : J) :
    fiberMass p tag j = weight j := by
  classical
  have hsplit : fiberMass p tag j =
      ∑ z, weight z * (((cls z).filter (fun o => tag o = j)).card : ℝ) /
        ((cls z).card : ℝ) := by
    unfold fiberMass
    calc _ = ∑ o, ∑ z, weight z / ((cls z).card : ℝ) *
            (if o ∈ cls z ∧ tag o = j then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro o _
          by_cases ht : tag o = j
          · rw [if_pos ht, hrow]
            apply Finset.sum_congr rfl
            intro z _
            by_cases ho : o ∈ cls z <;> simp [ht, ho, div_eq_mul_inv]
          · rw [if_neg ht]
            simp only [ht, and_false, if_false, mul_zero, Finset.sum_const_zero]
      _ = ∑ z, ∑ o, weight z / ((cls z).card : ℝ) *
            (if o ∈ cls z ∧ tag o = j then 1 else 0) := Finset.sum_comm
      _ = _ := by
          apply Finset.sum_congr rfl
          intro z _
          rw [← Finset.mul_sum, Finset.sum_boole]
          have hs : (Finset.univ.filter (fun o => o ∈ cls z ∧ tag o = j)) =
              (cls z).filter (fun o => tag o = j) := by
            ext o
            simp
          rw [hs]
          ring
  rw [hsplit]
  rw [Finset.sum_eq_single j]
  · by_cases hj : weight j = 0
    · simp [hj]
    · have hcard : ((cls j).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hne j hj).card_pos.ne'
      have hf : (cls j).filter (fun o => tag o = j) = cls j := by
        apply Finset.filter_eq_self.mpr
        exact fun o ho => hpure j o ho
      rw [hf, mul_div_cancel_right₀ _ hcard]
  · intro z _ hz
    have hf : (cls z).filter (fun o => tag o = j) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro o ho
      obtain ⟨hc, ht⟩ := Finset.mem_filter.mp ho
      exact hz ((hpure z o hc).symm.trans ht)
    simp only [hf, Finset.card_empty, Nat.cast_zero, mul_zero, zero_div]
  · simp

/-- Every function of the class tag has exactly the prescribed average
under the actual physical row mixture. -/
theorem sum_uniform_tagged_rows {O J : Type*} [Fintype O] [Fintype J]
    [DecidableEq O] [DecidableEq J]
    (p : O → ℝ) (tag : O → J) (weight : J → ℝ) (cls : J → Finset O)
    (hne : ∀ j, weight j ≠ 0 → (cls j).Nonempty)
    (hpure : ∀ j o, o ∈ cls j → tag o = j)
    (hrow : ∀ o, p o = ∑ j, weight j *
      (if o ∈ cls j then 1 / ((cls j).card : ℝ) else 0)) (f : J → ℝ) :
    (∑ o, p o * f (tag o)) = ∑ j, weight j * f j := by
  rw [← fiber_sum_mul p tag f]
  simp_rw [fiberMass_uniform_tagged_rows p tag weight cls hne hpure hrow]

end Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut
