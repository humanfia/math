/-
Adapted from: here:o044

Finite packet-score calculus of Sections 9-10, developed by x0159 on o044 branch x0159.
-/

import Mathlib
import Submission.Lib.BR3Transport
import Submission.Lib.BR3PacketFinite.Information
import Submission.Lib.BR3PacketScore.Bridge

/-!
# The positive-transport score in the entropy API

The accepted `BR3Transport.transportScore` (x0156) is the frozen
positive-transport functional `𝔼 w - I(i;j)/ℓ - 2 𝔼 log P(c | i)/ℓ` of a finite
particle/aperture table.  Together with the particle entropy it is

  `ℓ · transportScore + H(μ) = ℓ 𝔼 w + H(i | j) + 2 H(c(j) | i)`

under the table measure, `ℓ = log (1/ε)`.  Hence the conclusion of the accepted
`faithful_classical_bound` (`transportScore + H(μ)/ℓ ≤ g + γ t + κ`) is the
entropy inequality `H(T | D) + ℓ 𝔼 w + 2 H(C | T) ≤ ℓ (g + γ t + κ)` used with
the contributor chain in Lemma 10.3.
-/

open MeasureTheory Submission.Lib.BR3PacketFinite.Information

namespace Submission.Lib.BR3PacketScore

variable {α β X : Type*} [Fintype α] [Fintype β] [Fintype X] [DecidableEq X]
  [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace X]
  [MeasurableSingletonClass α] [MeasurableSingletonClass β] [MeasurableSingletonClass X]

omit [Fintype X] [DecidableEq X] [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace X]
  [MeasurableSingletonClass α] [MeasurableSingletonClass β] [MeasurableSingletonClass X] in
/-- `massEntropy` as the usual entropy sum. -/
theorem massEntropy_eq_neg_sum {γ : Type*} [Fintype γ] (q : γ → ℝ) :
    Submission.Lib.BR3Transport.massEntropy q = -∑ k, q k * Real.log (q k) := by
  unfold Submission.Lib.BR3Transport.massEntropy
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Real.negMulLog]
  ring

/-- **Transport score in entropy form.** -/
theorem transportScore_eq_entropy (p : α → β → ℝ) (hp : ∀ i j, 0 ≤ p i j)
    (hsum : ∑ i, ∑ j, p i j = 1) (μ : α → ℝ) (hμ : ∀ i, μ i = ∑ j, p i j)
    (c : β → X) (w : β → ℝ) {e : ℝ} (he : 0 < e) (he1 : e < 1) :
    Real.log (1 / e) * Submission.Lib.BR3Transport.transportScore e w p μ c +
        Submission.Lib.BR3Transport.massEntropy μ =
      Real.log (1 / e) * (∑ i, ∑ j, p i j * w j) +
      conditional (tableMeasure (pairTable p)) (fun x : α × β => x.1) (fun x => x.2) +
      2 * conditional (tableMeasure (pairTable p)) (fun x : α × β => c x.2) (fun x => x.1) := by
  classical
  have hℓ : 0 < Real.log (1 / e) := by
    rw [one_div, Real.log_inv]
    exact neg_pos.mpr (Real.log_neg he he1)
  have hpt : ∀ x, 0 ≤ pairTable p x := fun x => hp x.1 x.2
  have hptsum : ∑ x, pairTable p x = 1 := by
    rw [Fintype.sum_prod_type]
    exact hsum
  -- the four fiber masses on the pair table
  have hfst : ∀ x : α × β, fiberMass (pairTable p) (fun y : α × β => y.1) x.1 = μ x.1 := by
    intro x
    rw [hμ]
    unfold fiberMass
    rw [Fintype.sum_prod_type, Finset.sum_eq_single x.1]
    · apply Finset.sum_congr rfl
      intro j _
      simp [pairTable]
    · intro i _ hi
      apply Finset.sum_eq_zero
      intro j _
      simp [hi]
    · simp
  have hsnd : ∀ x : α × β, fiberMass (pairTable p) (fun y : α × β => y.2) x.2 =
      ∑ i, p i x.2 := by
    intro x
    unfold fiberMass
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single x.2]
    · simp [pairTable]
    · intro j _ hj
      simp [hj]
    · simp
  have hpair : ∀ x : α × β, fiberMass (pairTable p) (fun y : α × β => (y.1, y.2)) (x.1, x.2) =
      p x.1 x.2 := by
    intro x
    unfold fiberMass
    rw [Fintype.sum_prod_type, Finset.sum_eq_single x.1]
    · rw [Finset.sum_eq_single x.2]
      · simp [pairTable]
      · intro j _ hj
        simp [Prod.ext_iff, hj]
      · simp
    · intro i _ hi
      apply Finset.sum_eq_zero
      intro j _
      simp [Prod.ext_iff, hi]
    · simp
  have hcfib : ∀ x : α × β, fiberMass (pairTable p) (fun y : α × β => (c y.2, y.1)) (c x.2, x.1) =
      Submission.Lib.BR3Transport.fiberMass (p x.1) c (c x.2) := by
    intro x
    unfold fiberMass Submission.Lib.BR3Transport.fiberMass
    rw [Fintype.sum_prod_type, Finset.sum_eq_single x.1]
    · apply Finset.sum_congr rfl
      intro j _
      by_cases hj : c j = c x.2
      · simp [hj, pairTable]
      · simp [hj]
    · intro i _ hi
      apply Finset.sum_eq_zero
      intro j _
      simp [hi]
    · simp
  -- the conditional entropies as sums
  have hcond1 : conditional (tableMeasure (pairTable p)) (fun x : α × β => x.1) (fun x => x.2) =
      ∑ i, ∑ j, p i j * (Real.log (∑ i', p i' j) - Real.log (p i j)) := by
    rw [conditional_table_eq_sum (pairTable p) hpt hptsum]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    have h1 := hsnd (i, j)
    have h2 := hpair (i, j)
    simp only at h1 h2
    rw [h1]
    show pairTable p (i, j) * _ = _
    rw [show (fun v : α × β => (v.1, v.2)) = (fun v : α × β => (v.1, v.2)) from rfl, h2]
    rfl
  have hcond2 : conditional (tableMeasure (pairTable p)) (fun x : α × β => c x.2) (fun x => x.1) =
      ∑ i, ∑ j, p i j * (Real.log (μ i) -
        Real.log (Submission.Lib.BR3Transport.fiberMass (p i) c (c j))) := by
    rw [conditional_table_eq_sum (pairTable p) hpt hptsum]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    have h1 := hfst (i, j)
    have h2 := hcfib (i, j)
    simp only at h1 h2
    show pairTable p (i, j) * _ = _
    rw [h1, h2]
    rfl
  -- the information term
  have hinfo : Submission.Lib.BR3Transport.massEntropy μ -
      Submission.Lib.BR3Transport.tableInformation p =
      ∑ i, ∑ j, p i j * (Real.log (∑ i', p i' j) - Real.log (p i j)) := by
    unfold Submission.Lib.BR3Transport.tableInformation
    have hμfun : (fun i => ∑ j, p i j) = μ := funext fun i => (hμ i).symm
    rw [hμfun, massEntropy_eq_neg_sum (fun j : β => ∑ i, p i j),
      massEntropy_eq_neg_sum (Function.uncurry p), massEntropy_eq_neg_sum μ]
    have hjoint : ∑ k : α × β, Function.uncurry p k * Real.log (Function.uncurry p k) =
        ∑ i, ∑ j, p i j * Real.log (p i j) := Fintype.sum_prod_type _
    have hcolsum : ∑ j, (∑ i, p i j) * Real.log (∑ i, p i j) =
        ∑ i, ∑ j, p i j * Real.log (∑ i', p i' j) := by
      rw [Finset.sum_comm (f := fun i j => p i j * Real.log (∑ i', p i' j))]
      apply Finset.sum_congr rfl
      intro j _
      exact Finset.sum_mul _ _ _
    rw [hjoint, hcolsum]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    ring
  -- the time term
  have htime : ∑ i, ∑ j, p i j *
        Real.log (Submission.Lib.BR3Transport.fiberMass (p i) c (c j) / μ i) =
      -∑ i, ∑ j, p i j * (Real.log (μ i) -
        Real.log (Submission.Lib.BR3Transport.fiberMass (p i) c (c j))) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rcases (hp i j).eq_or_lt with h0 | hpos
    · rw [← h0]
      ring
    · have hfm : 0 < Submission.Lib.BR3Transport.fiberMass (p i) c (c j) := by
        refine lt_of_lt_of_le hpos ?_
        unfold Submission.Lib.BR3Transport.fiberMass
        calc
          p i j = if c j = c j then p i j else 0 := by simp
          _ ≤ _ := Finset.single_le_sum (f := fun j' => if c j' = c j then p i j' else 0)
            (fun j' _ => by split_ifs <;> simp [hp i j']) (Finset.mem_univ j)
      have hμi : 0 < μ i := by
        rw [hμ]
        exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun j' _ => hp i j')
          (Finset.mem_univ j))
      rw [Real.log_div hfm.ne' hμi.ne']
      ring
  rw [hcond1, hcond2]
  unfold Submission.Lib.BR3Transport.transportScore
  have hℓne : Real.log (1 / e) ≠ 0 := hℓ.ne'
  rw [mul_sub, mul_sub, mul_div_cancel₀ _ hℓne, mul_div_cancel₀ _ hℓne, htime]
  linarith [hinfo]

end Submission.Lib.BR3PacketScore
