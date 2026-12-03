/-
Adapted from this LOT tree, obligation o139, session x0504, branch x0504,
commit bb4ed41dae14dc461623b104317f3f4c1eecbcc8, file Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/RootBounds.lean.
Earlier source attribution, where present, is preserved below.
-/

/-
Adapted from this LOT tree, obligation o111, session x0400, branch x0400
at 681a76dccef51c90264f9c2c0e1edfd7169cc3b9, file Submission/Obl/br3_critical_packet_repayment_chains/RootBounds.lean.
The earlier provenance in the source is preserved below.
-/

import Submission.Obl.br3_critical_packet_forced_root_reduction.Systems
import Submission.Lib.BR3Homogenization.FiniteConditioning

/-!
Root score bounds for the coefficient tests used by the frozen predicate.
The finite entropy inequalities are imported from the accepted conditioning
library. The only new step here identifies those inequalities with the exact
coefficient-root score, including zero table entries.
-/

namespace Submission.Obl.br3_critical_packet_forced_root_reduction

open scoped BigOperators
open Submission.Lib.BR3Homogenization.FiniteConditioning

/-- Column support counts, a coefficient mass bin, and a weight bound control
every stochastic coefficient-root test. Only occupied rows are counted. -/
theorem rootScoreNat_le_of_support_counts
    {n k : ℕ} (q : Fin n → Fin k → ℝ) (co : Fin n → ℂ)
    (γ ell : ℝ) (b a : Fin k → ℝ) (N M massMax weightMax : ℝ)
    (hq : ∀ i j, 0 ≤ q i j) (hprob : (∑ i, ∑ j, q i j) = 1)
    (hell : 0 ≤ ell) (hN : 0 < N) (hM : 0 < M) (hmass : 0 < massMax)
    (hrows : ((Finset.univ.filter (fun i => 0 < ∑ j, q i j)).card : ℝ) ≤ N)
    (hcolumns : ∀ j, 0 < ∑ i, q i j →
      ((Finset.univ.filter (fun i => 0 < q i j)).card : ℝ) ≤ M)
    (hco : ∀ i, 0 < ∑ j, q i j → 0 < ‖co i‖ ^ 2 ∧ ‖co i‖ ^ 2 ≤ massMax)
    (hweight : ∀ j, apWeight γ (b j) (a j) ≤ weightMax) :
    rootScoreNat q co γ ell b a ≤
      Real.log N + (1 / 2 : ℝ) * Real.log M +
        (3 / 2 : ℝ) * Real.log massMax + (ell / 2) * weightMax := by
  classical
  have hrowNonneg (i : Fin n) : 0 ≤ ∑ j, q i j :=
    Finset.sum_nonneg fun j _ => hq i j
  let p₀ : Unit → Fin n → ℝ := fun _ i => ∑ j, q i j
  have hp₀ : ∀ u i, 0 ≤ p₀ u i := fun _ i => hrowNonneg i
  have hp₀sum : (∑ u, ∑ i, p₀ u i) = 1 := by simpa only [p₀, Fintype.sum_unique] using hprob
  have hrows₀ : ∀ u, 0 < row p₀ u →
      ((Finset.univ.filter (fun i => 0 < p₀ u i)).card : ℝ) ≤ N :=
    fun _ _ => hrows
  have hH₀ := conditionalEntropy_le_log_support hp₀ hp₀sum hN hrows₀
  have hH : (∑ i, Real.negMulLog (∑ j, q i j)) ≤ Real.log N := by
    simpa only [conditionalEntropy, row, p₀, Fintype.sum_unique, hprob, div_one,
      Real.negMulLog, neg_mul, Finset.sum_neg_distrib] using hH₀
  let p₁ : Fin k → Fin n → ℝ := fun j i => q i j
  have hp₁ : ∀ j i, 0 ≤ p₁ j i := fun j i => hq i j
  have hp₁sum : (∑ j, ∑ i, p₁ j i) = 1 := by
    dsimp only [p₁]
    rw [Finset.sum_comm]
    exact hprob
  have hHcond := conditionalEntropy_le_log_support hp₁ hp₁sum hM hcolumns
  have hcondEq : conditionalEntropy p₁ =
      ∑ i, ∑ j, q i j * Real.log ((∑ l, q l j) / q i j) := by
    rw [conditionalEntropy_eq_sum hp₁]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rcases (hq i j).eq_or_lt with hz | hpos
    · simp only [p₁, ← hz, zero_mul]
    · have hcolpos : 0 < ∑ l, q l j :=
        hpos.trans_le (Finset.single_le_sum (fun l _ => hq l j) (Finset.mem_univ i))
      simp only [p₁, row]
      rw [Real.log_div hcolpos.ne' hpos.ne']
  rw [hcondEq] at hHcond
  have hlogMass : (∑ i, ∑ j, q i j * Real.log (‖co i‖ ^ 2)) ≤ Real.log massMax := by
    calc
      _ ≤ ∑ i, ∑ j, q i j * Real.log massMax := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        rcases (hq i j).eq_or_lt with hz | hpos
        · simp only [← hz, zero_mul, le_refl]
        · have hrowpos : 0 < ∑ j, q i j := hpos.trans_le (entry_le_row hq i j)
          exact mul_le_mul_of_nonneg_left
            (Real.log_le_log (hco i hrowpos).1 (hco i hrowpos).2) hpos.le
      _ = _ := by simp only [← Finset.sum_mul, hprob, one_mul]
  have hweightSum : (∑ i, ∑ j, q i j * apWeight γ (b j) (a j)) ≤ weightMax := by
    calc
      _ ≤ ∑ i, ∑ j, q i j * weightMax :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (hweight j) (hq i j)
      _ = _ := by simp only [← Finset.sum_mul, hprob, one_mul]
  have hw := mul_le_mul_of_nonneg_left hweightSum
    (show 0 ≤ ell / 2 from div_nonneg hell (by norm_num))
  unfold rootScoreNat
  linarith

/-- The root estimate near the isotropic uncertainty scale. Its geometric
input is the number of atoms in each almost-natural root aperture. -/
theorem rootScoreNat_near_isotropic
    {n k : ℕ} (q : Fin n → Fin k → ℝ) (co : Fin n → ℂ)
    (γ e v α : ℝ) (b a : Fin k → ℝ) (N C m : ℝ)
    (hq : ∀ i j, 0 ≤ q i j) (hprob : (∑ i, ∑ j, q i j) = 1)
    (he : 0 < e) (he1 : e < 1) (hγ : 0 ≤ γ)
    (hN : 0 < N) (hC : 0 < C) (hm : 0 < m)
    (hrows : ((Finset.univ.filter (fun i => 0 < ∑ j, q i j)).card : ℝ) ≤ N)
    (hcolumns : ∀ j, 0 < ∑ i, q i j →
      ((Finset.univ.filter (fun i => 0 < q i j)).card : ℝ) ≤ C * e ^ (-4 * α))
    (hco : ∀ i, 0 < ∑ j, q i j → 0 < ‖co i‖ ^ 2 ∧ ‖co i‖ ^ 2 ≤ m)
    (hshape : ∀ j, b j ≤ a j ∧ a j ≤ v) :
    rootScoreNat q co γ (Real.log (1 / e)) b a ≤
      Real.log N + (3 / 2 : ℝ) * Real.log m +
        v * Real.log (1 / e) + 2 * α * Real.log (1 / e) + (1 / 2 : ℝ) * Real.log C := by
  have hell : 0 < Real.log (1 / e) := Real.log_pos ((one_lt_div he).mpr he1)
  have hw (j : Fin k) : apWeight γ (b j) (a j) ≤ 2 * v := by
    have h := mul_le_mul_of_nonneg_left (hshape j).1 (show 0 ≤ 1 + γ by linarith)
    dsimp only [apWeight]
    linarith [(hshape j).2]
  have hbound := rootScoreNat_le_of_support_counts q co γ (Real.log (1 / e)) b a
    N (C * e ^ (-4 * α)) m (2 * v) hq hprob hell.le hN
    (mul_pos hC (Real.rpow_pos_of_pos he _)) hm hrows hcolumns hco hw
  rw [Real.log_mul hC.ne' (Real.rpow_pos_of_pos he _).ne', Real.log_rpow he] at hbound
  have hellEq : Real.log (1 / e) = -Real.log e := by rw [one_div, Real.log_inv]
  rw [hellEq] at hbound ⊢
  nlinarith

end Submission.Obl.br3_critical_packet_forced_root_reduction
