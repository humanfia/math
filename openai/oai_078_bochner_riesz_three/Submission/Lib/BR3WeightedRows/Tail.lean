-- Adapted from: here:o005
-- Source x0093 1415db7f526a5329ac8bc95dd61536b9c59dd15f, WeightedRowTail.lean.
import Submission.Lib.BR3WeightedRows.Core

namespace Submission.Lib.BR3WeightedRows

open scoped BigOperators Classical

/-! Adapted from this LOT tree, o164, x0608
a4a25db71c7c23fd0181eb3757d1158212d13a6c, MI/Robust.lean,
`exists_level` and `bad_mass_le`. The finite statement accepts any uniform
row-cardinality bound, so geometric packing remains outside this module. -/

private theorem exists_level {v : ℝ} (hv1 : v ≤ 1) {J : ℕ}
    (hJ : (1 / 2 : ℝ) ^ J < v) :
    ∃ j < J, (1 / 2 : ℝ) ^ (j + 1) < v ∧ v ≤ (1 / 2 : ℝ) ^ j := by
  have hJ0 : J ≠ 0 := by
    rintro rfl
    simp at hJ
    linarith
  have hex : ∃ i, (1 / 2 : ℝ) ^ (i + 1) < v := ⟨J - 1, by
    rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hJ0)]⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex, ?_⟩
  · have := Nat.find_min' hex (show (1 / 2 : ℝ) ^ (J - 1 + 1) < v by
      rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hJ0)])
    omega
  · rcases Nat.eq_zero_or_eq_succ_pred (Nat.find hex) with h0 | hk
    · rw [h0]; simpa using hv1
    · have hmin := Nat.find_min hex (show (Nat.find hex).pred < Nat.find hex by omega)
      push_neg at hmin
      rw [hk]
      simpa [Nat.succ_eq_add_one] using hmin

/-- Combine weighted dyadic level bounds with the finite light tail.
In particular, the level bounds may use the larger minimum row size from
`level_mass_le_of_large_row_bound`. -/
theorem bad_mass_le_of_level_bounds_and_row_card
    {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (P : Finset X) (Sp : X → Finset Y) (ν : X → Y → ℝ) (q : Y → ℝ)
    {θ δ : ℝ} (hθ : 0 < θ)
    (hν : ∀ x ∈ P, ∀ l ∈ Sp x, 0 ≤ ν x l)
    (htotal : ∀ x ∈ P, ∑ l ∈ Sp x, ν x l ≤ 1)
    (C : ℝ) (hcard : ∀ x ∈ P, ((Sp x).card : ℝ) ≤ C) (J : ℕ)
    (hlevels : ∀ j < J,
      (∑ x ∈ P, ∑ l ∈ (Sp x).filter (fun l =>
        (1 / 2 : ℝ) ^ (j + 1) < ν x l ∧ ν x l ≤ (1 / 2 : ℝ) ^ j ∧
          θ * (1 / 2 : ℝ) ^ (j + 1) < q l), ν x l) ≤ δ * P.card) :
    (∑ x ∈ P, ∑ l ∈ (Sp x).filter (fun l => θ * ν x l < q l), ν x l) ≤
      (J * δ + C * (1 / 2 : ℝ) ^ J) * P.card := by
  classical
  have hpt : ∀ x ∈ P, ∀ l ∈ Sp x,
      (if θ * ν x l < q l then ν x l else 0) ≤
        ∑ j ∈ Finset.range J, (if (1 / 2 : ℝ) ^ (j + 1) < ν x l ∧
          ν x l ≤ (1 / 2 : ℝ) ^ j ∧ θ * (1 / 2 : ℝ) ^ (j + 1) < q l
          then ν x l else 0) +
        (if ν x l ≤ (1 / 2 : ℝ) ^ J then ν x l else 0) := by
    intro x hx l hl
    have hν0 := hν x hx l hl
    have hsum0 : 0 ≤ ∑ j ∈ Finset.range J,
        (if (1 / 2 : ℝ) ^ (j + 1) < ν x l ∧ ν x l ≤ (1 / 2 : ℝ) ^ j ∧
          θ * (1 / 2 : ℝ) ^ (j + 1) < q l then ν x l else 0) :=
      Finset.sum_nonneg fun j _ => by split_ifs <;> simp [hν0]
    split_ifs with hbad htail
    · linarith
    · have hv1 : ν x l ≤ 1 :=
        (Finset.single_le_sum (fun l hl => hν x hx l hl) hl).trans (htotal x hx)
      obtain ⟨j, hjJ, hlo, hhi⟩ := exists_level hv1 (not_le.mp htail)
      have hheavy : θ * (1 / 2 : ℝ) ^ (j + 1) < q l :=
        lt_trans (mul_lt_mul_of_pos_left hlo hθ) hbad
      have hterm := Finset.single_le_sum
        (f := fun j => if (1 / 2 : ℝ) ^ (j + 1) < ν x l ∧
          ν x l ≤ (1 / 2 : ℝ) ^ j ∧ θ * (1 / 2 : ℝ) ^ (j + 1) < q l
          then ν x l else 0)
        (fun i _ => by split_ifs <;> simp [hν0]) (Finset.mem_range.mpr hjJ)
      simp only [hlo, hhi, hheavy, and_self, if_true] at hterm
      linarith
    · positivity
    · positivity
  have hrow : ∀ x ∈ P,
      ∑ l ∈ (Sp x).filter (fun l => θ * ν x l < q l), ν x l ≤
        ∑ j ∈ Finset.range J, ∑ l ∈ (Sp x).filter (fun l =>
          (1 / 2 : ℝ) ^ (j + 1) < ν x l ∧ ν x l ≤ (1 / 2 : ℝ) ^ j ∧
            θ * (1 / 2 : ℝ) ^ (j + 1) < q l), ν x l +
        C * (1 / 2 : ℝ) ^ J := by
    intro x hx
    have hsplit := Finset.sum_le_sum (fun l hl => hpt x hx l hl)
    rw [Finset.sum_add_distrib, Finset.sum_comm] at hsplit
    simp_rw [← Finset.sum_filter] at hsplit
    have htail : ∑ l ∈ (Sp x).filter (fun l => ν x l ≤ (1 / 2 : ℝ) ^ J), ν x l ≤
        C * (1 / 2 : ℝ) ^ J := by
      calc
        _ ≤ ∑ _l ∈ (Sp x).filter (fun l => ν x l ≤ (1 / 2 : ℝ) ^ J),
            (1 / 2 : ℝ) ^ J :=
          Finset.sum_le_sum fun l hl => (Finset.mem_filter.mp hl).2
        _ ≤ ∑ _l ∈ Sp x, (1 / 2 : ℝ) ^ J := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
        _ = (Sp x).card * (1 / 2 : ℝ) ^ J := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (hcard x hx) (by positivity)
    linarith
  calc
    _ ≤ ∑ x ∈ P, ((∑ j ∈ Finset.range J, ∑ l ∈ (Sp x).filter (fun l =>
        (1 / 2 : ℝ) ^ (j + 1) < ν x l ∧ ν x l ≤ (1 / 2 : ℝ) ^ j ∧
          θ * (1 / 2 : ℝ) ^ (j + 1) < q l), ν x l) +
        C * (1 / 2 : ℝ) ^ J) := Finset.sum_le_sum hrow
    _ = (∑ j ∈ Finset.range J, ∑ x ∈ P, ∑ l ∈ (Sp x).filter (fun l =>
        (1 / 2 : ℝ) ^ (j + 1) < ν x l ∧ ν x l ≤ (1 / 2 : ℝ) ^ j ∧
          θ * (1 / 2 : ℝ) ^ (j + 1) < q l), ν x l) +
        P.card * (C * (1 / 2 : ℝ) ^ J) := by
      rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (∑ _j ∈ Finset.range J, δ * P.card) +
        P.card * (C * (1 / 2 : ℝ) ^ J) := by
      gcongr with j hj
      exact hlevels j (Finset.mem_range.mp hj)
    _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- The finite global support always provides a row-cardinality bound. -/
theorem bad_mass_le_of_level_bounds
    {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (P : Finset X) (Sp : X → Finset Y) (ν : X → Y → ℝ) (q : Y → ℝ)
    {θ δ : ℝ} (hθ : 0 < θ)
    (hν : ∀ x ∈ P, ∀ l ∈ Sp x, 0 ≤ ν x l)
    (htotal : ∀ x ∈ P, ∑ l ∈ Sp x, ν x l ≤ 1) (J : ℕ)
    (hlevels : ∀ j < J,
      (∑ x ∈ P, ∑ l ∈ (Sp x).filter (fun l =>
        (1 / 2 : ℝ) ^ (j + 1) < ν x l ∧ ν x l ≤ (1 / 2 : ℝ) ^ j ∧
          θ * (1 / 2 : ℝ) ^ (j + 1) < q l), ν x l) ≤ δ * P.card) :
    (∑ x ∈ P, ∑ l ∈ (Sp x).filter (fun l => θ * ν x l < q l), ν x l) ≤
      (J * δ + (P.biUnion Sp).card * (1 / 2 : ℝ) ^ J) * P.card := by
  apply bad_mass_le_of_level_bounds_and_row_card P Sp ν q hθ hν htotal
    ((P.biUnion Sp).card : ℝ) _ J hlevels
  intro x hx
  exact Nat.cast_le.mpr (Finset.card_le_card (by
    intro l hl
    exact Finset.mem_biUnion.mpr ⟨x, hx, hl⟩))

end Submission.Lib.BR3WeightedRows
