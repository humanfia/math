/-
Adapted from: here:o044

Finite packet-score calculus of Sections 9-10, developed by x0159 on o044 branch x0159.
-/

import Mathlib
import Submission.Lib.BR3PacketScore.ScoreLogSum

/-!
# Splitting a packet score over a localizer label (Section 10)

Let `p` be a joint table of observations `O` and aperture labels `D`, and let
`J` be a label of the observation which, on the support of `p`, is also
determined by the aperture label (`J o = J₂ d` whenever `p o d ≠ 0`).  This is
the situation of the geometric localizer in (finite-packet-split): it is
determined by the endpoint observation and by its aperture.  Then the packet
score splits exactly:

  `ℓ P(p) = H(J) + ∑_j P(J = j) · ℓ P(p_j)`,

where `p_j` is the conditional table given `J = j` and `H(J)` is in natural
units.  The two entropy terms behave differently: `H(O) = H(J) + H(O | J)`
because `J` is a function of `O`, while `H(O | D) = H(O | D, J)` because `J` is
a function of `D`.  The mass and weight terms are linear in the law.
-/

namespace Submission.Lib.BR3PacketScore

open Finset

variable {O D ι : Type*} [Fintype O] [Fintype D] [Fintype ι] [DecidableEq ι]

/-- Probability of the label value `j`. -/
noncomputable def labelMass (p : O → D → ℝ) (J : O → ι) (j : ι) : ℝ :=
  ∑ o, ∑ d, if J o = j then p o d else 0

/-- The conditional table given the label value `j`. -/
noncomputable def condTable (p : O → D → ℝ) (J : O → ι) (j : ι) (o : O) (d : D) : ℝ :=
  if J o = j then p o d / labelMass p J j else 0

/-- Natural-unit entropy of the label. -/
noncomputable def labelEntropy (p : O → D → ℝ) (J : O → ι) : ℝ :=
  -∑ j, labelMass p J j * Real.log (labelMass p J j)

section

variable {p : O → D → ℝ} {J : O → ι}

theorem labelMass_nonneg (hp : ∀ o d, 0 ≤ p o d) (j : ι) : 0 ≤ labelMass p J j :=
  Finset.sum_nonneg fun o _ => Finset.sum_nonneg fun d _ => by
    split_ifs
    · exact hp o d
    · exact le_rfl

theorem le_labelMass (hp : ∀ o d, 0 ≤ p o d) (o : O) (d : D) :
    p o d ≤ labelMass p J (J o) := by
  unfold labelMass
  have h1 : p o d ≤ ∑ d', if J o = J o then p o d' else 0 := by
    simp only [ite_true]
    exact Finset.single_le_sum (fun d' _ => hp o d') (Finset.mem_univ d)
  refine h1.trans ?_
  exact Finset.single_le_sum (f := fun o' => ∑ d', if J o' = J o then p o' d' else 0)
    (fun o' _ => Finset.sum_nonneg fun d' _ => by split_ifs <;> simp [hp o' d'])
    (Finset.mem_univ o)

theorem labelMass_mul_condTable (hp : ∀ o d, 0 ≤ p o d) (j : ι) (o : O) (d : D) :
    labelMass p J j * condTable p J j o d = if J o = j then p o d else 0 := by
  unfold condTable
  split_ifs with h
  · rcases (labelMass_nonneg hp j).eq_or_lt with h0 | hpos
    · have : p o d = 0 := by
        have hle := le_labelMass (J := J) hp o d
        rw [h, ← h0] at hle
        exact le_antisymm hle (hp o d)
      rw [this, ← h0]
      simp
    · field_simp
  · simp

/-- Averaging a quantity of the conditional tables against the label law. -/
theorem sum_labelMass_mul_condTable (hp : ∀ o d, 0 ≤ p o d) (o : O) (d : D)
    (F : ι → ℝ) :
    ∑ j, labelMass p J j * (condTable p J j o d * F j) = p o d * F (J o) := by
  simp_rw [← mul_assoc, labelMass_mul_condTable hp, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp

theorem rowMass_condTable (j : ι) (o : O) :
    rowMass (condTable p J j) o = if J o = j then rowMass p o / labelMass p J j else 0 := by
  unfold rowMass condTable
  split_ifs
  · rw [Finset.sum_div]
  · simp

theorem colMass_condTable {J₂ : D → ι} (hsupp : ∀ o d, p o d ≠ 0 → J o = J₂ d)
    (j : ι) (d : D) :
    colMass (condTable p J j) d =
      if J₂ d = j then colMass p d / labelMass p J j else 0 := by
  unfold colMass condTable
  split_ifs with hd
  · rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro o _
    split_ifs with ho
    · rfl
    · by_cases hpo : p o d = 0
      · simp [hpo]
      · exact absurd ((hsupp o d hpo).trans hd) ho
  · apply Finset.sum_eq_zero
    intro o _
    split_ifs with ho
    · by_cases hpo : p o d = 0
      · simp [hpo]
      · exact absurd ((hsupp o d hpo).symm.trans ho) hd
    · rfl

/-- The label law integrates a function of the label. -/
theorem sum_table_mul_label (F : ι → ℝ) :
    ∑ o, ∑ d, p o d * F (J o) = ∑ j, labelMass p J j * F j := by
  unfold labelMass
  symm
  calc
    _ = ∑ j, ∑ o, ∑ d, (if J o = j then p o d * F j else 0) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro o _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro d _
      split_ifs <;> simp
    _ = ∑ o, ∑ d, ∑ j, (if J o = j then p o d * F j else 0) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro o _
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro o _
      apply Finset.sum_congr rfl
      intro d _
      rw [Finset.sum_ite_eq]
      simp

/-- Averaging a table expectation of the conditional tables against the label law. -/
theorem sum_label_avg (hp : ∀ o d, 0 ≤ p o d) (G : ι → O → D → ℝ) :
    ∑ j, labelMass p J j * (∑ o, ∑ d, condTable p J j o d * G j o d) =
      ∑ o, ∑ d, p o d * G (J o) o d := by
  calc
    _ = ∑ j, ∑ o, ∑ d, labelMass p J j * (condTable p J j o d * G j o d) := by
      simp_rw [Finset.mul_sum]
    _ = ∑ o, ∑ j, ∑ d, labelMass p J j * (condTable p J j o d * G j o d) :=
      Finset.sum_comm
    _ = ∑ o, ∑ d, ∑ j, labelMass p J j * (condTable p J j o d * G j o d) := by
      apply Finset.sum_congr rfl
      intro o _
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro o _
      apply Finset.sum_congr rfl
      intro d _
      exact sum_labelMass_mul_condTable hp o d (fun j => G j o d)

omit [Fintype ι] [DecidableEq ι] in
theorem obsLogSum_eq_sum (q : O → D → ℝ) (m : O → ℝ) :
    obsLogSum q m = ∑ o, ∑ d, q o d * (Real.log (m o) - Real.log (rowMass q o)) := by
  unfold obsLogSum
  apply Finset.sum_congr rfl
  intro o _
  exact Finset.sum_mul _ _ _

/-- **Exact score split over a localizer label** (finite-packet-split, with no
ambiguity): `ℓ P(p) = H(J) + ∑_j P(J = j) ℓ P(p_j)`. -/
theorem packetScoreNat_split (hp : ∀ o d, 0 ≤ p o d) {J₂ : D → ι}
    (hsupp : ∀ o d, p o d ≠ 0 → J o = J₂ d) (m : O → ℝ) (wt : D → ℝ) (ℓ : ℝ) :
    packetScoreNat p m wt ℓ =
      labelEntropy p J + ∑ j, labelMass p J j * packetScoreNat (condTable p J j) m wt ℓ := by
  -- positivity facts on the support
  have hlab : ∀ o d, p o d ≠ 0 → 0 < labelMass p J (J o) := fun o d hpo =>
    lt_of_lt_of_le (lt_of_le_of_ne (hp o d) (Ne.symm hpo)) (le_labelMass hp o d)
  -- (a) the weight term
  have hW : ∑ j, labelMass p J j * (∑ o, ∑ d, condTable p J j o d * wt d) =
      ∑ o, ∑ d, p o d * wt d :=
    sum_label_avg hp (fun _ _ d => wt d)
  -- (b) the unconditional term
  have hO : ∑ j, labelMass p J j * obsLogSum (condTable p J j) m =
      obsLogSum p m + ∑ j, labelMass p J j * Real.log (labelMass p J j) := by
    simp_rw [obsLogSum_eq_sum (condTable p J _) m]
    rw [sum_label_avg hp (fun j o _ => Real.log (m o) - Real.log (rowMass (condTable p J j) o)),
      obsLogSum_eq_sum p m,
      ← sum_table_mul_label (p := p) (J := J) (fun j => Real.log (labelMass p J j)),
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro o _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d _
    by_cases hpo : p o d = 0
    · simp [hpo]
    · have hL := hlab o d hpo
      have hr : 0 < rowMass p o :=
        lt_of_lt_of_le (lt_of_le_of_ne (hp o d) (Ne.symm hpo))
          (Finset.single_le_sum (fun d' _ => hp o d') (Finset.mem_univ d))
      have hrow : rowMass (condTable p J (J o)) o = rowMass p o / labelMass p J (J o) := by
        rw [rowMass_condTable]
        simp
      rw [hrow, Real.log_div hr.ne' hL.ne']
      ring
  -- (c) the conditional term
  have hC : ∑ j, labelMass p J j * condLogSum (condTable p J j) m = condLogSum p m := by
    unfold condLogSum
    rw [sum_label_avg hp (fun j o d => Real.log (m o) -
      Real.log (condTable p J j o d / colMass (condTable p J j) d))]
    apply Finset.sum_congr rfl
    intro o _
    apply Finset.sum_congr rfl
    intro d _
    by_cases hpo : p o d = 0
    · simp [hpo]
    · have hL := hlab o d hpo
      have hcol : colMass (condTable p J (J o)) d = colMass p d / labelMass p J (J o) := by
        rw [colMass_condTable hsupp, if_pos (hsupp o d hpo).symm]
      have hct : condTable p J (J o) o d = p o d / labelMass p J (J o) := by
        simp [condTable]
      show p o d * (Real.log (m o) - Real.log (condTable p J (J o) o d /
        colMass (condTable p J (J o)) d)) = _
      rw [hcol, hct, div_div_div_cancel_right₀ hL.ne']
  unfold packetScoreNat labelEntropy
  have hsplit : ∑ j, labelMass p J j * (obsLogSum (condTable p J j) m +
      (1 / 2 : ℝ) * condLogSum (condTable p J j) m +
      (ℓ / 2) * ∑ o, ∑ d, condTable p J j o d * wt d) =
      ∑ j, labelMass p J j * obsLogSum (condTable p J j) m +
      (1 / 2 : ℝ) * ∑ j, labelMass p J j * condLogSum (condTable p J j) m +
      (ℓ / 2) * ∑ j, labelMass p J j * (∑ o, ∑ d, condTable p J j o d * wt d) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hsplit, hO, hC, hW]
  ring

end

end Submission.Lib.BR3PacketScore
