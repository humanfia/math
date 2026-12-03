import Submission.Obl.br3_fixed_shape_cap_standardization.Information

namespace Submission.Obl.br3_fixed_shape_cap_standardization

open Finset
open Submission.Lib.BR3Transport

/-- A particle partition changes the raw information by its conditional
entropy given the column. -/
theorem logTransport_sum_row_partition {α β X Y : Type*}
    [Fintype α] [Fintype β] [DecidableEq X] [DecidableEq Y]
    (p : α → β → ℝ) (μ : α → ℝ) (ν : β → ℝ) (c : β → Y) (d : α → X)
    (hp : ∀ i j, 0 ≤ p i j) (hrow : ∀ i, μ i = ∑ j, p i j)
    (hcol : ∀ j, ν j = ∑ i, p i j) :
    (∑ x ∈ univ.image d,
      logTransport (fun i j => if d i = x then p i j else 0)
        (fun i => if d i = x then μ i else 0)
        (fun j => fiberMass (fun i => p i j) d x) c) =
      logTransport p μ ν c -
        ∑ i, ∑ j, p i j * Real.log (fiberMass (fun k => p k j) d (d i) / ν j) := by
  classical
  have hterm (x : X) (i : α) (j : β) :
      (if d i = x then p i j else 0) *
        (Real.log ((if d i = x then p i j else 0) /
          ((if d i = x then μ i else 0) * fiberMass (fun k => p k j) d x)) +
          2 * Real.log (fiberMass (fun k => if d i = x then p i k else 0) c (c j) /
            (if d i = x then μ i else 0))) =
      if d i = x then p i j * (Real.log (p i j / (μ i * fiberMass (fun k => p k j) d x)) +
        2 * Real.log (fiberMass (p i) c (c j) / μ i)) else 0 := by
    by_cases hi : d i = x <;> simp [hi, fiberMass]
  have hsum :
      (∑ x ∈ univ.image d,
        logTransport (fun i j => if d i = x then p i j else 0)
          (fun i => if d i = x then μ i else 0)
          (fun j => fiberMass (fun i => p i j) d x) c) =
      ∑ i, ∑ j, p i j * (Real.log (p i j / (μ i * fiberMass (fun k => p k j) d (d i))) +
        2 * Real.log (fiberMass (p i) c (c j) / μ i)) := by
    unfold logTransport
    simp_rw [hterm]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    simp [mem_image_of_mem d (mem_univ i)]
  have hpoint (i : α) (j : β) :
      p i j * (Real.log (p i j / (μ i * fiberMass (fun k => p k j) d (d i))) +
        2 * Real.log (fiberMass (p i) c (c j) / μ i)) =
      p i j * (Real.log (p i j / (μ i * ν j)) +
        2 * Real.log (fiberMass (p i) c (c j) / μ i)) -
        p i j * Real.log (fiberMass (fun k => p k j) d (d i) / ν j) := by
    by_cases hij : p i j = 0
    · simp [hij]
    have hpij : 0 < p i j := lt_of_le_of_ne (hp i j) (Ne.symm hij)
    have hμ : 0 < μ i := by
      rw [hrow]
      exact hpij.trans_le (single_le_sum (fun k _ => hp i k) (mem_univ j))
    have hν : 0 < ν j := by
      rw [hcol]
      exact hpij.trans_le (single_le_sum (fun k _ => hp k j) (mem_univ i))
    have hf : 0 < fiberMass (fun k => p k j) d (d i) :=
      hpij.trans_le (le_fiberMass (fun k => p k j) d (fun k => hp k j) i)
    rw [Real.log_div hij (mul_ne_zero hμ.ne' hf.ne'),
      Real.log_div hij (mul_ne_zero hμ.ne' hν.ne'), Real.log_div hf.ne' hν.ne',
      Real.log_mul hμ.ne' hf.ne', Real.log_mul hμ.ne' hν.ne']
    ring
  rw [hsum]
  simp_rw [hpoint]
  simp only [sum_sub_distrib, logTransport]

/-- Conditional entropy is bounded by any common upper bound for the
number of particle cells met by one column. -/
theorem row_partition_information_le {α β X Y : Type*}
    [Fintype α] [Fintype β] [DecidableEq X] [DecidableEq Y]
    (p : α → β → ℝ) (μ : α → ℝ) (ν : β → ℝ) (c : β → Y) (d : α → X)
    (hp : ∀ i j, 0 ≤ p i j) (hrow : ∀ i, μ i = ∑ j, p i j)
    (hcol : ∀ j, ν j = ∑ i, p i j) (menu : β → Finset X) (C : ℕ)
    (hmenu : ∀ j, (menu j).Nonempty ∧ (menu j).card ≤ C)
    (hsupport : ∀ i j, 0 < p i j → d i ∈ menu j) :
    (∑ x ∈ univ.image d,
      logTransport (fun i j => if d i = x then p i j else 0)
        (fun i => if d i = x then μ i else 0)
        (fun j => fiberMass (fun i => p i j) d x) c) ≤
      logTransport p μ ν c + (∑ i, ∑ j, p i j) * Real.log (C : ℝ) := by
  classical
  rw [logTransport_sum_row_partition p μ ν c d hp hrow hcol]
  have hcolumn (j : β) :
      -(∑ i, p i j * Real.log (fiberMass (fun k => p k j) d (d i) / ν j)) ≤
        ν j * Real.log (C : ℝ) := by
    have hh := conditional_label_entropy_le_menu (fun i => p i j) d (fun i => hp i j)
      (menu j) (hmenu j).1 (fun i hi => hsupport i j hi)
    rw [← hcol] at hh
    have hlog : Real.log ((menu j).card : ℝ) ≤ Real.log (C : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr (card_pos.mpr (hmenu j).1))
        (Nat.cast_le.mpr (hmenu j).2)
    have hν : 0 ≤ ν j := by rw [hcol]; exact sum_nonneg (fun i _ => hp i j)
    exact hh.trans (mul_le_mul_of_nonneg_left hlog hν)
  have hh := sum_le_sum (s := univ) (fun j _ => hcolumn j)
  rw [sum_neg_distrib, sum_comm, ← sum_mul] at hh
  have hmass : ∑ j, ν j = ∑ i, ∑ j, p i j := by simp_rw [hcol]; rw [sum_comm]
  rw [hmass] at hh
  linarith

end Submission.Obl.br3_fixed_shape_cap_standardization
