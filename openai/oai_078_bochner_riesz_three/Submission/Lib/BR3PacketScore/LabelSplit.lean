/-
Adapted from: here:o044

Finite packet-score calculus of Sections 9-10, developed by x0159 on o044 branch x0159.
-/

import Mathlib
import Submission.Lib.BR3Packet.LogSum
import Submission.Lib.BR3PacketScore.ScoreLogSum

/-!
# Splitting a packet score along an arbitrary finite tag (Section 10)

"If a label `B` takes at most `S` values, the score of a law and the average
scores of its conditional laws differ by at most `(3/2) H(B)`."  Here `B` is any
function of the pair (observation, aperture label).  Exactly,

  `ℓ P(p) - ∑_b P(B = b) ℓ P(p_b) = I(O; B) + ½ H(B | D)`,

and both terms lie between `0` and `H(B)`.  We prove the two resulting bounds

  `∑_b P_b ℓ P(p_b) ≤ ℓ P(p) ≤ (3/2) H(B) + ∑_b P_b ℓ P(p_b)`

for joint tables, all entropies in natural units.
-/

namespace Submission.Lib.BR3PacketScore

open Finset

variable {O D ι : Type*} [Fintype O] [Fintype D] [Fintype ι] [DecidableEq ι]

/-- Probability of the tag value `j`. -/
noncomputable def tagMass (p : O → D → ℝ) (B : O → D → ι) (j : ι) : ℝ :=
  ∑ o, ∑ d, if B o d = j then p o d else 0

/-- The conditional table given the tag value `j`. -/
noncomputable def tagTable (p : O → D → ℝ) (B : O → D → ι) (j : ι) (o : O) (d : D) : ℝ :=
  if B o d = j then p o d / tagMass p B j else 0

/-- Natural-unit entropy of the tag. -/
noncomputable def tagEntropy (p : O → D → ℝ) (B : O → D → ι) : ℝ :=
  -∑ j, tagMass p B j * Real.log (tagMass p B j)

/-- Joint mass of an observation and a tag value. -/
noncomputable def rowTag (p : O → D → ℝ) (B : O → D → ι) (o : O) (j : ι) : ℝ :=
  ∑ d, if B o d = j then p o d else 0

/-- Joint mass of an aperture label and a tag value. -/
noncomputable def colTag (p : O → D → ℝ) (B : O → D → ι) (d : D) (j : ι) : ℝ :=
  ∑ o, if B o d = j then p o d else 0

section

variable {p : O → D → ℝ} {B : O → D → ι}

omit [Fintype ι] in
theorem tagMass_nonneg (hp : ∀ o d, 0 ≤ p o d) (j : ι) : 0 ≤ tagMass p B j :=
  Finset.sum_nonneg fun o _ => Finset.sum_nonneg fun d _ => by
    split_ifs
    · exact hp o d
    · exact le_rfl

omit [Fintype ι] in
theorem le_rowTag (hp : ∀ o d, 0 ≤ p o d) (o : O) (d : D) : p o d ≤ rowTag p B o (B o d) := by
  unfold rowTag
  calc
    p o d = if B o d = B o d then p o d else 0 := by simp
    _ ≤ _ := Finset.single_le_sum (f := fun d' => if B o d' = B o d then p o d' else 0)
      (fun d' _ => by split_ifs <;> simp [hp o d']) (Finset.mem_univ d)

omit [Fintype ι] in
theorem le_colTag (hp : ∀ o d, 0 ≤ p o d) (o : O) (d : D) : p o d ≤ colTag p B d (B o d) := by
  unfold colTag
  calc
    p o d = if B o d = B o d then p o d else 0 := by simp
    _ ≤ _ := Finset.single_le_sum (f := fun o' => if B o' d = B o d then p o' d else 0)
      (fun o' _ => by split_ifs <;> simp [hp o' d]) (Finset.mem_univ o)

omit [Fintype ι] in
theorem rowTag_le_rowMass (hp : ∀ o d, 0 ≤ p o d) (o : O) (j : ι) :
    rowTag p B o j ≤ rowMass p o :=
  Finset.sum_le_sum fun d _ => by split_ifs <;> simp [hp o d]

omit [Fintype ι] in
theorem colTag_le_colMass (hp : ∀ o d, 0 ≤ p o d) (d : D) (j : ι) :
    colTag p B d j ≤ colMass p d :=
  Finset.sum_le_sum fun o _ => by split_ifs <;> simp [hp o d]

omit [Fintype ι] in
theorem tagMass_eq_sum_rowTag (j : ι) : tagMass p B j = ∑ o, rowTag p B o j := rfl

theorem tagMass_eq_sum_colTag (j : ι) : tagMass p B j = ∑ d, colTag p B d j := by
  unfold tagMass colTag
  exact Finset.sum_comm

omit [Fintype ι] in
theorem le_tagMass (hp : ∀ o d, 0 ≤ p o d) (o : O) (d : D) : p o d ≤ tagMass p B (B o d) :=
  (le_rowTag hp o d).trans (by
    rw [tagMass_eq_sum_rowTag]
    exact Finset.single_le_sum (f := fun o' => rowTag p B o' (B o d))
      (fun o' _ => Finset.sum_nonneg fun d' _ => by split_ifs <;> simp [hp o' d'])
      (Finset.mem_univ o))

omit [Fintype ι] in
theorem tagMass_mul_tagTable (hp : ∀ o d, 0 ≤ p o d) (j : ι) (o : O) (d : D) :
    tagMass p B j * tagTable p B j o d = if B o d = j then p o d else 0 := by
  unfold tagTable
  split_ifs with h
  · rcases (tagMass_nonneg hp j).eq_or_lt with h0 | hpos
    · have : p o d = 0 := by
        have hle := le_tagMass (B := B) hp o d
        rw [h, ← h0] at hle
        exact le_antisymm hle (hp o d)
      rw [this, ← h0]
      simp
    · field_simp
  · simp

/-- Regrouping a table expectation by the tag, keeping the observation. -/
theorem sum_table_tag_row (F : O → ι → ℝ) :
    ∑ o, ∑ d, p o d * F o (B o d) = ∑ o, ∑ j, rowTag p B o j * F o j := by
  apply Finset.sum_congr rfl
  intro o _
  unfold rowTag
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.sum_ite_eq]
  simp

/-- Regrouping a table expectation by the tag, keeping the aperture label. -/
theorem sum_table_tag_col (G : D → ι → ℝ) :
    ∑ o, ∑ d, p o d * G d (B o d) = ∑ d, ∑ j, colTag p B d j * G d j := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  unfold colTag
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro o _
  rw [Finset.sum_ite_eq]
  simp

/-- Regrouping a table expectation of a function of the tag. -/
theorem sum_table_tag (H : ι → ℝ) :
    ∑ o, ∑ d, p o d * H (B o d) = ∑ j, tagMass p B j * H j := by
  rw [sum_table_tag_row (fun _ j => H j), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [tagMass_eq_sum_rowTag, Finset.sum_mul]

theorem sum_tagMass : ∑ j, tagMass p B j = ∑ o, ∑ d, p o d := by
  have h := sum_table_tag (p := p) (B := B) (fun _ => (1 : ℝ))
  simp only [mul_one] at h
  exact h.symm

/-- Averaging a table expectation of the conditional tables against the tag law. -/
theorem sum_tag_avg (hp : ∀ o d, 0 ≤ p o d) (G : ι → O → D → ℝ) :
    ∑ j, tagMass p B j * (∑ o, ∑ d, tagTable p B j o d * G j o d) =
      ∑ o, ∑ d, p o d * G (B o d) o d := by
  calc
    _ = ∑ j, ∑ o, ∑ d, tagMass p B j * (tagTable p B j o d * G j o d) := by
      simp_rw [Finset.mul_sum]
    _ = ∑ o, ∑ j, ∑ d, tagMass p B j * (tagTable p B j o d * G j o d) :=
      Finset.sum_comm
    _ = ∑ o, ∑ d, ∑ j, tagMass p B j * (tagTable p B j o d * G j o d) := by
      apply Finset.sum_congr rfl
      intro o _
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro o _
      apply Finset.sum_congr rfl
      intro d _
      simp_rw [← mul_assoc, tagMass_mul_tagTable hp, ite_mul, zero_mul]
      rw [Finset.sum_ite_eq]
      simp

omit [Fintype ι] in
theorem rowMass_tagTable (j : ι) (o : O) :
    rowMass (tagTable p B j) o = rowTag p B o j / tagMass p B j := by
  unfold rowMass tagTable rowTag
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro d _
  split_ifs <;> simp

omit [Fintype ι] in
theorem colMass_tagTable (j : ι) (d : D) :
    colMass (tagTable p B j) d = colTag p B d j / tagMass p B j := by
  unfold colMass tagTable colTag
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro o _
  split_ifs <;> simp

/-- The averaged unconditional term, regrouped on the support. -/
theorem sum_tag_obsLogSum (hp : ∀ o d, 0 ≤ p o d) (m : O → ℝ) :
    ∑ j, tagMass p B j * obsLogSum (tagTable p B j) m =
      ∑ o, ∑ d, p o d * (Real.log (m o) - Real.log (rowTag p B o (B o d)) +
        Real.log (tagMass p B (B o d))) := by
  have hexp : ∀ q : O → D → ℝ, obsLogSum q m =
      ∑ o, ∑ d, q o d * (Real.log (m o) - Real.log (rowMass q o)) := by
    intro q
    unfold obsLogSum
    apply Finset.sum_congr rfl
    intro o _
    exact Finset.sum_mul _ _ _
  simp_rw [hexp (tagTable p B _)]
  rw [sum_tag_avg hp (fun j o _ => Real.log (m o) - Real.log (rowMass (tagTable p B j) o))]
  apply Finset.sum_congr rfl
  intro o _
  apply Finset.sum_congr rfl
  intro d _
  by_cases hpo : p o d = 0
  · simp [hpo]
  · have hpos : 0 < p o d := lt_of_le_of_ne (hp o d) (Ne.symm hpo)
    have hR := lt_of_lt_of_le hpos (le_rowTag (B := B) hp o d)
    have hP := lt_of_lt_of_le hpos (le_tagMass (B := B) hp o d)
    rw [rowMass_tagTable, Real.log_div hR.ne' hP.ne']
    ring

/-- The averaged conditional term, regrouped on the support. -/
theorem sum_tag_condLogSum (hp : ∀ o d, 0 ≤ p o d) (m : O → ℝ) :
    ∑ j, tagMass p B j * condLogSum (tagTable p B j) m =
      ∑ o, ∑ d, p o d * (Real.log (m o) - Real.log (p o d) +
        Real.log (colTag p B d (B o d))) := by
  unfold condLogSum
  rw [sum_tag_avg hp (fun j o d => Real.log (m o) -
    Real.log (tagTable p B j o d / colMass (tagTable p B j) d))]
  apply Finset.sum_congr rfl
  intro o _
  apply Finset.sum_congr rfl
  intro d _
  by_cases hpo : p o d = 0
  · simp [hpo]
  · have hpos : 0 < p o d := lt_of_le_of_ne (hp o d) (Ne.symm hpo)
    have hC := lt_of_lt_of_le hpos (le_colTag (B := B) hp o d)
    have hP := lt_of_lt_of_le hpos (le_tagMass (B := B) hp o d)
    have hct : tagTable p B (B o d) o d = p o d / tagMass p B (B o d) := by
      simp [tagTable]
    show p o d * (Real.log (m o) - Real.log (tagTable p B (B o d) o d /
      colMass (tagTable p B (B o d)) d)) = _
    rw [colMass_tagTable, hct, div_div_div_cancel_right₀ hP.ne',
      Real.log_div hpos.ne' hC.ne']
    ring

omit [Fintype ι] in
/-- `condLogSum` expanded on the support. -/
theorem condLogSum_eq_sum (hp : ∀ o d, 0 ≤ p o d) (m : O → ℝ) :
    condLogSum p m = ∑ o, ∑ d, p o d * (Real.log (m o) - Real.log (p o d) +
      Real.log (colMass p d)) := by
  unfold condLogSum
  apply Finset.sum_congr rfl
  intro o _
  apply Finset.sum_congr rfl
  intro d _
  by_cases hpo : p o d = 0
  · simp [hpo]
  · have hpos : 0 < p o d := lt_of_le_of_ne (hp o d) (Ne.symm hpo)
    have hc : 0 < colMass p d :=
      lt_of_lt_of_le hpos (Finset.single_le_sum (fun o' _ => hp o' d) (Finset.mem_univ o))
    rw [Real.log_div hpos.ne' hc.ne']
    ring

omit [Fintype ι] in
/-- `obsLogSum` expanded on the support. -/
theorem obsLogSum_eq_sum' (m : O → ℝ) :
    obsLogSum p m = ∑ o, ∑ d, p o d * (Real.log (m o) - Real.log (rowMass p o)) := by
  unfold obsLogSum
  apply Finset.sum_congr rfl
  intro o _
  exact Finset.sum_mul _ _ _

/-- **Tag split, lower bound.** Conditioning on a tag never increases the score
on average. -/
theorem sum_tag_packetScoreNat_le (hp : ∀ o d, 0 ≤ p o d) (hpsum : ∑ o, ∑ d, p o d = 1)
    (m : O → ℝ) (wt : D → ℝ) (ℓ : ℝ) :
    ∑ j, tagMass p B j * packetScoreNat (tagTable p B j) m wt ℓ ≤
      packetScoreNat p m wt ℓ := by
  classical
  -- the weight terms agree
  have hW : ∑ j, tagMass p B j * (∑ o, ∑ d, tagTable p B j o d * wt d) =
      ∑ o, ∑ d, p o d * wt d := sum_tag_avg hp (fun _ _ d => wt d)
  -- the unconditional terms: `I(O;B) ≥ 0`
  have hO : ∑ j, tagMass p B j * obsLogSum (tagTable p B j) m ≤ obsLogSum p m := by
    rw [sum_tag_obsLogSum hp m, obsLogSum_eq_sum' m]
    -- regroup by (observation, tag)
    have hL : ∑ o, ∑ d, p o d * (Real.log (m o) - Real.log (rowTag p B o (B o d)) +
        Real.log (tagMass p B (B o d))) =
        ∑ o, ∑ d, p o d * (Real.log (m o) - Real.log (rowMass p o)) +
        ∑ o, ∑ j, rowTag p B o j * (Real.log (tagMass p B j) - Real.log (rowTag p B o j) +
          Real.log (rowMass p o)) := by
      rw [← sum_table_tag_row (fun o j => Real.log (tagMass p B j) -
        Real.log (rowTag p B o j) + Real.log (rowMass p o)), ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro o _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro d _
      ring
    rw [hL]
    -- the log-sum inequality on pairs `(o, j)` coarsened to `o`
    have hRnn : ∀ x : O × ι, 0 ≤ rowTag p B x.1 x.2 := fun x =>
      Finset.sum_nonneg fun d _ => by split_ifs <;> simp [hp x.1 d]
    have hRsum : ∑ x : O × ι, rowTag p B x.1 x.2 = 1 := by
      rw [← Finset.univ_product_univ, Finset.sum_product, Finset.sum_comm]
      simp_rw [← tagMass_eq_sum_rowTag]
      rw [sum_tagMass, hpsum]
    have hG := fiber_log_sum_le (Finset.univ : Finset (O × ι)) (fun x => rowTag p B x.1 x.2)
      (fun x => tagMass p B x.2) Prod.fst (fun x _ => hRnn x) hRsum
      (fun x _ => tagMass_nonneg hp x.2)
      (fun x _ hx => lt_of_lt_of_le hx (by
        rw [tagMass_eq_sum_rowTag]
        exact Finset.single_le_sum (f := fun o' => rowTag p B o' x.2)
          (fun o' _ => hRnn (o', x.2)) (Finset.mem_univ x.1)))
    have hfibM : ∀ o : O, fiberSum (Finset.univ : Finset (O × ι)) Prod.fst
        (fun x => tagMass p B x.2) o = 1 := by
      intro o
      unfold fiberSum
      rw [show (Finset.univ : Finset (O × ι)).filter (fun x => x.1 = o) =
          {o} ×ˢ (Finset.univ : Finset ι) by
        ext ⟨o', j⟩
        simp [eq_comm]]
      rw [Finset.sum_product, Finset.sum_singleton, sum_tagMass, hpsum]
    have hfibR : ∀ o : O, fiberSum (Finset.univ : Finset (O × ι)) Prod.fst
        (fun x => rowTag p B x.1 x.2) o = rowMass p o := by
      intro o
      unfold fiberSum
      rw [show (Finset.univ : Finset (O × ι)).filter (fun x => x.1 = o) =
          {o} ×ˢ (Finset.univ : Finset ι) by
        ext ⟨o', j⟩
        simp [eq_comm]]
      rw [Finset.sum_product, Finset.sum_singleton]
      show ∑ j, rowTag p B o j = rowMass p o
      unfold rowTag rowMass
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d _
      rw [Finset.sum_ite_eq]
      simp
    simp only [hfibM, hfibR, Real.log_one] at hG
    rw [← Finset.univ_product_univ] at hG
    simp only [Finset.sum_product] at hG
    have hI : ∑ o, ∑ j, rowTag p B o j * (Real.log (tagMass p B j) -
        Real.log (rowTag p B o j) + Real.log (rowMass p o)) ≤ 0 := by
      have : ∀ o, ∑ j, rowTag p B o j * (Real.log (tagMass p B j) -
          Real.log (rowTag p B o j) + Real.log (rowMass p o)) =
          ∑ j, rowTag p B o j * (Real.log (tagMass p B j) - Real.log (rowTag p B o j)) -
          ∑ j, rowTag p B o j * (0 - Real.log (rowMass p o)) := by
        intro o
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _
        ring
      simp_rw [this]
      rw [Finset.sum_sub_distrib]
      linarith
    linarith
  -- the conditional terms: `H(B|D) ≥ 0`, pointwise
  have hC : ∑ j, tagMass p B j * condLogSum (tagTable p B j) m ≤ condLogSum p m := by
    rw [sum_tag_condLogSum hp m, condLogSum_eq_sum hp m]
    apply Finset.sum_le_sum
    intro o _
    apply Finset.sum_le_sum
    intro d _
    by_cases hpo : p o d = 0
    · simp [hpo]
    · have hpos : 0 < p o d := lt_of_le_of_ne (hp o d) (Ne.symm hpo)
      have hC := lt_of_lt_of_le hpos (le_colTag (B := B) hp o d)
      have hle := Real.log_le_log hC (colTag_le_colMass (B := B) hp d (B o d))
      nlinarith
  have hsplit : ∑ j, tagMass p B j * packetScoreNat (tagTable p B j) m wt ℓ =
      ∑ j, tagMass p B j * obsLogSum (tagTable p B j) m +
      (1 / 2 : ℝ) * ∑ j, tagMass p B j * condLogSum (tagTable p B j) m +
      (ℓ / 2) * ∑ j, tagMass p B j * (∑ o, ∑ d, tagTable p B j o d * wt d) := by
    unfold packetScoreNat
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hsplit, hW]
  unfold packetScoreNat
  linarith

/-- **Tag split, upper bound.** The score exceeds the average conditional score
by at most `(3/2) H(B)`. -/
theorem packetScoreNat_le_tag_split (hp : ∀ o d, 0 ≤ p o d) (hpsum : ∑ o, ∑ d, p o d = 1)
    (m : O → ℝ) (wt : D → ℝ) (ℓ : ℝ) :
    packetScoreNat p m wt ℓ ≤
      (3 / 2 : ℝ) * tagEntropy p B + ∑ j, tagMass p B j * packetScoreNat (tagTable p B j) m wt ℓ := by
  classical
  have hW : ∑ j, tagMass p B j * (∑ o, ∑ d, tagTable p B j o d * wt d) =
      ∑ o, ∑ d, p o d * wt d := sum_tag_avg hp (fun _ _ d => wt d)
  have hHB : tagEntropy p B = ∑ o, ∑ d, p o d * (-Real.log (tagMass p B (B o d))) := by
    unfold tagEntropy
    rw [sum_table_tag (B := B) (fun j => -Real.log (tagMass p B j)), ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  -- unconditional part: `I(O;B) ≤ H(B)`, pointwise
  have hO : obsLogSum p m ≤ tagEntropy p B + ∑ j, tagMass p B j * obsLogSum (tagTable p B j) m := by
    rw [sum_tag_obsLogSum hp m, obsLogSum_eq_sum' m, hHB, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro o _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro d _
    by_cases hpo : p o d = 0
    · simp [hpo]
    · have hpos : 0 < p o d := lt_of_le_of_ne (hp o d) (Ne.symm hpo)
      have hR := lt_of_lt_of_le hpos (le_rowTag (B := B) hp o d)
      have hle := Real.log_le_log hR (rowTag_le_rowMass (B := B) hp o (B o d))
      nlinarith
  -- conditional part: `H(B|D) ≤ H(B)` by log-sum on pairs `(d, j)` coarsened to `j`
  have hC : condLogSum p m ≤ tagEntropy p B + ∑ j, tagMass p B j * condLogSum (tagTable p B j) m := by
    rw [sum_tag_condLogSum hp m, condLogSum_eq_sum hp m]
    have hdiff : ∑ o, ∑ d, p o d * (Real.log (m o) - Real.log (p o d) + Real.log (colMass p d)) =
        ∑ o, ∑ d, p o d * (Real.log (m o) - Real.log (p o d) + Real.log (colTag p B d (B o d))) +
        ∑ d, ∑ j, colTag p B d j * (Real.log (colMass p d) - Real.log (colTag p B d j)) := by
      rw [← sum_table_tag_col (fun d j => Real.log (colMass p d) - Real.log (colTag p B d j)),
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro o _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro d _
      ring
    have hHB' : tagEntropy p B = ∑ d, ∑ j, colTag p B d j * (-Real.log (tagMass p B j)) := by
      rw [hHB, sum_table_tag_col (fun _ j => -Real.log (tagMass p B j))]
    rw [hdiff, hHB']
    have hCnn : ∀ x : D × ι, 0 ≤ colTag p B x.1 x.2 := fun x =>
      Finset.sum_nonneg fun o _ => by split_ifs <;> simp [hp o x.1]
    have hCsum : ∑ x : D × ι, colTag p B x.1 x.2 = 1 := by
      rw [← Finset.univ_product_univ, Finset.sum_product, Finset.sum_comm]
      simp_rw [← tagMass_eq_sum_colTag]
      rw [sum_tagMass, hpsum]
    have hG := fiber_log_sum_le (Finset.univ : Finset (D × ι)) (fun x => colTag p B x.1 x.2)
      (fun x => colMass p x.1) Prod.snd (fun x _ => hCnn x) hCsum
      (fun x _ => Finset.sum_nonneg fun o _ => hp o x.1)
      (fun x _ hx => lt_of_lt_of_le hx (colTag_le_colMass hp x.1 x.2))
    have hfibM : ∀ j : ι, fiberSum (Finset.univ : Finset (D × ι)) Prod.snd
        (fun x => colMass p x.1) j = 1 := by
      intro j
      unfold fiberSum
      rw [show (Finset.univ : Finset (D × ι)).filter (fun x => x.2 = j) =
          (Finset.univ : Finset D) ×ˢ {j} by
        ext ⟨d, j'⟩
        simp [eq_comm]]
      rw [Finset.sum_product]
      simp only [Finset.sum_singleton]
      unfold colMass
      rw [Finset.sum_comm, hpsum]
    have hfibC : ∀ j : ι, fiberSum (Finset.univ : Finset (D × ι)) Prod.snd
        (fun x => colTag p B x.1 x.2) j = tagMass p B j := by
      intro j
      unfold fiberSum
      rw [show (Finset.univ : Finset (D × ι)).filter (fun x => x.2 = j) =
          (Finset.univ : Finset D) ×ˢ {j} by
        ext ⟨d, j'⟩
        simp [eq_comm]]
      rw [Finset.sum_product]
      simp only [Finset.sum_singleton]
      rw [tagMass_eq_sum_colTag]
    simp only [hfibM, hfibC, Real.log_one] at hG
    rw [← Finset.univ_product_univ] at hG
    simp only [Finset.sum_product] at hG
    have hfin : ∑ d, ∑ j, colTag p B d j * (Real.log (colMass p d) - Real.log (colTag p B d j)) ≤
        ∑ d, ∑ j, colTag p B d j * (-Real.log (tagMass p B j)) := by
      have h1 := hG
      simp only [zero_sub] at h1
      exact h1
    linarith
  have hsplit : ∑ j, tagMass p B j * packetScoreNat (tagTable p B j) m wt ℓ =
      ∑ j, tagMass p B j * obsLogSum (tagTable p B j) m +
      (1 / 2 : ℝ) * ∑ j, tagMass p B j * condLogSum (tagTable p B j) m +
      (ℓ / 2) * ∑ j, tagMass p B j * (∑ o, ∑ d, tagTable p B j o d * wt d) := by
    unfold packetScoreNat
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hsplit, hW]
  unfold packetScoreNat
  linarith


/-- A tag with at most `card ι` values has entropy at most `log (card ι)`; so a
split along it costs at most `(3/2) log (card ι)` in natural units. -/
theorem tagEntropy_le_log_card (hp : ∀ o d, 0 ≤ p o d) (hpsum : ∑ o, ∑ d, p o d = 1) :
    tagEntropy p B ≤ Real.log (Fintype.card ι) := by
  have h := Submission.Lib.BR3Packet.finite_log_sum_le_log_bound (Finset.univ : Finset ι)
    (tagMass p B) (fun _ => (1 : ℝ)) (fun j _ => tagMass_nonneg hp j)
    (by rw [sum_tagMass, hpsum]) (fun _ _ => zero_le_one) (fun _ _ _ => one_pos)
    (M := (Fintype.card ι : ℝ)) (by simp)
  simp only [Real.log_one, zero_sub, mul_neg] at h
  unfold tagEntropy
  rw [← Finset.sum_neg_distrib]
  exact h

end

end Submission.Lib.BR3PacketScore
