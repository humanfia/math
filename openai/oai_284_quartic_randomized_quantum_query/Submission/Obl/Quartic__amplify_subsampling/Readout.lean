import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace Submission.Obl.Quartic__amplify_subsampling

/-- Transport an event through a readout whose individual fibers have known masses. -/
theorem readout_event_mass {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β]
    (read : α → β) (v : α → ℝ) (z : β → ℝ)
    (hread : ∀ b, (∑ a, if read a = b then v a else 0) = z b)
    (P : β → Prop) [DecidablePred P] :
    (∑ a, if P (read a) then v a else 0) = ∑ b, if P b then z b else 0 := by
  classical
  calc
    _ = ∑ a, ∑ b, if read a = b then (if P b then v a else 0) else 0 := by simp
    _ = ∑ b, ∑ a, if read a = b then (if P b then v a else 0) else 0 :=
      Finset.sum_comm
    _ = ∑ b, if P b then z b else 0 := by
      apply Finset.sum_congr rfl
      intro b _
      by_cases hb : P b <;> simp [hb, hread]

/-- Each original joint successful label mass is dominated by the total successful mass. -/
theorem joint_mass_le_total {α ι : Type*} [Fintype α] [DecidableEq ι]
    (v : α → ℝ) (hv : ∀ a, 0 ≤ v a) (good : α → Bool) (label : α → ι) (i : ι) :
    0 ≤ (∑ a, if good a = true ∧ label a = i then v a else 0) ∧
      (∑ a, if good a = true ∧ label a = i then v a else 0) ≤
        ∑ a, if good a = true then v a else 0 := by
  constructor
  · exact Finset.sum_nonneg (fun a _ => by split_ifs <;> simp_all)
  · apply Finset.sum_le_sum
    intro a _
    split_ifs <;> simp_all

/-- The successful labels partition the successful measurement event. -/
theorem sum_joint_mass {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    (v : α → ℝ) (good : α → Bool) (label : α → ι) :
    (∑ i, ∑ a, if good a = true ∧ label a = i then v a else 0) =
      ∑ a, if good a = true then v a else 0 := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : good a = true <;> simp [h]

/-- Failure and the successful labels partition every measured outcome. -/
theorem option_mass_partition {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    (v : α → ℝ) (sample : α → Option ι) :
    (∑ a, if sample a = none then v a else 0) +
      (∑ i, ∑ a, if sample a = some i then v a else 0) = ∑ a, v a := by
  classical
  have h : (∑ o : Option ι, ∑ a, if sample a = o then v a else 0) = ∑ a, v a := by
    rw [Finset.sum_comm]
    simp
  simpa [Fintype.sum_option, add_comm] using h

end Submission.Obl.Quartic__amplify_subsampling
