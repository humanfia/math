import Submission.Lib.BR3Transport
import Submission.Lib.BR3PacketFinite.Retained

/-!
Adapted from: here:o066

Conditional label entropy under arbitrary positive restrictions of a finite
probability table. The averaged loss is the global logarithmic retention,
with no lower bound on the retention of individual rows.
-/

namespace Submission.Lib.BR3RetainedEntropy

open Finset Submission.Lib.BR3Transport

/-- Conditional entropy of a finite label, with natural logarithms and without
normalizing the row mass. Repeated labels are aggregated. -/
noncomputable def labelEntropy {J X : Type*} [Fintype J] [DecidableEq X]
    (p : J → ℝ) (d : J → X) : ℝ :=
  -(∑ j, p j * Real.log (fiberMass p d (d j) / ∑ k, p k))

/-- The conditional entropy of a label in a finite table. -/
noncomputable def tableLabelEntropy {I J X : Type*} [Fintype I] [Fintype J]
    [DecidableEq X] (p : I → J → ℝ) (d : J → X) : ℝ :=
  ∑ i, labelEntropy (p i) d

/-- A uniform conditional atom bound supplies the opposite entropy inequality. -/
theorem neg_log_atom_le_labelEntropy {J X : Type*} [Fintype J] [DecidableEq X]
    (p : J → ℝ) (d : J → X) (hp : ∀ j, 0 ≤ p j)
    {t : ℝ} (_ht : 0 < t)
    (hatom : ∀ j, fiberMass p d (d j) ≤ t * ∑ k, p k) :
    -(∑ j, p j) * Real.log t ≤ labelEntropy p d := by
  have H (j : J) :
      p j * Real.log (fiberMass p d (d j) / ∑ k, p k) ≤ p j * Real.log t := by
    by_cases hj : p j = 0
    · simp [hj]
    have hjpos : 0 < p j := lt_of_le_of_ne (hp j) (Ne.symm hj)
    have hmass : 0 < ∑ k, p k :=
      hjpos.trans_le (single_le_sum (fun k _ => hp k) (mem_univ j))
    have hfiber : 0 < fiberMass p d (d j) :=
      hjpos.trans_le (le_fiberMass p d hp j)
    apply mul_le_mul_of_nonneg_left _ (hp j)
    exact Real.log_le_log (div_pos hfiber hmass) ((div_le_iff₀ hmass).mpr (hatom j))
  have HH := sum_le_sum (s := univ) (fun j _ => H j)
  simp only [← sum_mul] at HH
  dsimp only [labelEntropy]
  linarith

/-- Rescaling a row rescales its unnormalized label entropy by the same factor. -/
theorem labelEntropy_div {J X : Type*} [Fintype J] [DecidableEq X]
    (p : J → ℝ) (d : J → X) {m : ℝ} (hm : m ≠ 0) :
    labelEntropy (fun j => p j / m) d = labelEntropy p d / m := by
  have hf (x : X) : fiberMass (fun j => p j / m) d x = fiberMass p d x / m := by
    simp only [fiberMass, sum_div, ite_div, zero_div]
  have hr (j : J) : (fiberMass p d (d j) / m) / ((∑ k, p k) / m) =
      fiberMass p d (d j) / ∑ k, p k := by field_simp
  unfold labelEntropy
  simp_rw [hf, ← sum_div, hr, div_mul_eq_mul_div]
  rw [← sum_div, neg_div]

/-- The same normalization identity holds after averaging the rows. -/
theorem tableLabelEntropy_div {I J X : Type*} [Fintype I] [Fintype J]
    [DecidableEq X] (p : I → J → ℝ) (d : J → X) {m : ℝ} (hm : m ≠ 0) :
    tableLabelEntropy (fun i j => p i j / m) d = tableLabelEntropy p d / m := by
  unfold tableLabelEntropy
  simp_rw [labelEntropy_div _ _ hm]
  exact (sum_div _ _ _).symm

/-- On a restricted row, the atom entropy bound loses only the logarithm of
that row's retention, weighted by its new mass. -/
theorem retained_labelEntropy_ge {J X : Type*} [Fintype J] [DecidableEq X]
    (p q : J → ℝ) (d : J → X) (hq : ∀ j, 0 ≤ q j) (hqp : ∀ j, q j ≤ p j)
    {t : ℝ} (ht : 0 < t) (hatom : ∀ j, fiberMass p d (d j) ≤ t * ∑ k, p k) :
    -(∑ j, q j) * Real.log t -
      (∑ j, q j) * Real.log ((∑ j, p j) / ∑ j, q j) ≤ labelEntropy q d := by
  classical
  have hqmass : 0 ≤ ∑ j, q j := sum_nonneg (fun j _ => hq j)
  rcases hqmass.eq_or_lt with hzero | hpos
  · have hz : ∀ j, q j = 0 := by
      exact fun j => (sum_eq_zero_iff_of_nonneg (fun j _ => hq j)).mp hzero.symm j (mem_univ j)
    simp [labelEntropy, hz]
  have hpq : (∑ j, q j) ≤ ∑ j, p j := sum_le_sum (fun j _ => hqp j)
  have hp : 0 < ∑ j, p j := hpos.trans_le hpq
  have hf (j : J) : fiberMass q d (d j) ≤ fiberMass p d (d j) := by
    unfold fiberMass
    apply sum_le_sum
    intro k hk
    split_ifs
    · exact hqp k
    · exact le_rfl
  have hb (j : J) : fiberMass q d (d j) ≤
      (t * ((∑ j, p j) / ∑ j, q j)) * ∑ j, q j := by
    rw [mul_assoc, div_mul_cancel₀ _ hpos.ne']
    exact (hf j).trans (hatom j)
  have H := neg_log_atom_le_labelEntropy q d hq (mul_pos ht (div_pos hp hpos)) hb
  rw [Real.log_mul ht.ne' (div_pos hp hpos).ne'] at H
  nlinarith

/-- Averaging the row-retention losses costs at most the global logarithmic
retention. No lower bound on any individual positive row is assumed. -/
theorem retained_tableLabelEntropy_ge {I J X : Type*} [Fintype I] [Fintype J]
    [DecidableEq X] (p q : I → J → ℝ) (d : J → X)
    (hp : ∀ i j, 0 ≤ p i j) (hq : ∀ i j, 0 ≤ q i j) (hqp : ∀ i j, q i j ≤ p i j)
    (hprob : (∑ i, ∑ j, p i j) = 1) {m t : ℝ} (hm : 0 < m)
    (hmass : (∑ i, ∑ j, q i j) = m) (ht : 0 < t)
    (hatom : ∀ i j, fiberMass (p i) d (d j) ≤ t * ∑ k, p i k) :
    -Real.log t - Real.log (1 / m) ≤ tableLabelEntropy (fun i j => q i j / m) d := by
  have hμ (i : I) : 0 ≤ ∑ j, p i j := sum_nonneg (fun j _ => hp i j)
  have hν (i : I) : 0 ≤ ∑ j, q i j := sum_nonneg (fun j _ => hq i j)
  have hsub (i : I) : (∑ j, q i j) ≤ ∑ j, p i j := sum_le_sum (fun j _ => hqp i j)
  have hret := Submission.Lib.BR3PacketFinite.retained_fiber_log_loss univ
    (fun i => ∑ j, p i j) (fun i => ∑ j, q i j)
    (fun i _ => hμ i) (fun i _ => hν i) (fun i _ => hsub i) (by rwa [hmass])
  rw [hprob, hmass] at hret
  have hret' := mul_le_mul_of_nonneg_left hret hm.le
  simp only [mul_sum, ← mul_assoc, mul_div_cancel₀ _ hm.ne'] at hret'
  have hrows := sum_le_sum (s := univ) (fun i _ =>
    retained_labelEntropy_ge (p i) (q i) d (hq i) (hqp i) ht (hatom i))
  simp only [sum_sub_distrib, neg_mul, sum_neg_distrib, ← sum_mul, hmass] at hrows
  rw [tableLabelEntropy_div _ _ hm.ne']
  apply (le_div_iff₀ hm).mpr
  change _ ≤ ∑ i, labelEntropy (q i) d
  nlinarith


end Submission.Lib.BR3RetainedEntropy
