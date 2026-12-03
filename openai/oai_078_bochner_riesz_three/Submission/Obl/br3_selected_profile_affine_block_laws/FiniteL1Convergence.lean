/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/FiniteL1Convergence.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset Filter Topology
open scoped Classical

theorem finite_markov_abs {Ω : Type*} [Fintype Ω]
    (p f : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) {δ : ℝ} (hδ : 0 < δ) :
    δ * (∑ ω, if δ < |f ω| then p ω else 0) ≤ ∑ ω, p ω * |f ω| := by
  rw [mul_sum]
  apply sum_le_sum
  intro ω _
  by_cases h : δ < |f ω|
  · simp only [h, ite_true]
    nlinarith only [mul_nonneg (hp ω) (sub_nonneg.mpr h.le)]
  · simp only [h, ite_false, mul_zero]
    exact mul_nonneg (hp ω) (abs_nonneg _)

theorem finite_abs_mean_sub_le {Ω : Type*} [Fintype Ω]
    (p f : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) (a : ℝ) :
    |(∑ ω, p ω * f ω) - a| ≤ ∑ ω, p ω * |f ω - a| := by
  have heq : (∑ ω, p ω * f ω) - a = ∑ ω, p ω * (f ω - a) := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hp1, one_mul]
  rw [heq]
  have hh := abs_sum_le_sum_abs (fun ω => p ω * (f ω - a)) univ
  simpa only [abs_mul, abs_of_nonneg (hp _)] using hh

/-- Nonnegative random variables converging in probability and in mean
converge in mean absolute deviation. The finite spaces may change. -/
theorem finite_l1_of_nonneg_mean_and_probability {Ω : ℕ → Type*}
    [∀ n, Fintype (Ω n)] (p f : ∀ n, Ω n → ℝ) (hp : ∀ n ω, 0 ≤ p n ω)
    (hp1 : ∀ n, ∑ ω, p n ω = 1) (hf : ∀ n ω, 0 ≤ f n ω) {a : ℝ}
    (hmean : Tendsto (fun n => ∑ ω, p n ω * f n ω) atTop (𝓝 a))
    (hprob : ∀ δ : ℝ, 0 < δ → Tendsto
      (fun n => ∑ ω, if δ < |f n ω - a| then p n ω else 0) atTop (𝓝 0)) :
    Tendsto (fun n => ∑ ω, p n ω * |f n ω - a|) atTop (𝓝 0) := by
  have ha : 0 ≤ a := le_of_tendsto_of_tendsto tendsto_const_nhds hmean
    (Eventually.of_forall fun n => sum_nonneg fun ω _ => mul_nonneg (hp n ω) (hf n ω))
  have hnonneg (n : ℕ) : 0 ≤ ∑ ω, p n ω * |f n ω - a| :=
    sum_nonneg fun ω _ => mul_nonneg (hp n ω) (abs_nonneg _)
  apply tendsto_order.mpr
  constructor
  · intro b hb
    exact Eventually.of_forall fun n => hb.trans_le (hnonneg n)
  · intro b hb
    let δ := b / 4
    have hδ : 0 < δ := by dsimp only [δ]; positivity
    have hbound (n : ℕ) : (∑ ω, p n ω * |f n ω - a|) ≤
        (∑ ω, p n ω * f n ω) - a + 2 * δ +
          2 * a * (∑ ω, if δ < |f n ω - a| then p n ω else 0) := by
      have hpoint (ω : Ω n) : p n ω * |f n ω - a| ≤
          p n ω * (f n ω - a + 2 * δ) +
            2 * a * (if δ < |f n ω - a| then p n ω else 0) := by
        by_cases hbad : δ < |f n ω - a|
        · simp only [hbad, ite_true]
          have hh : |f n ω - a| ≤ f n ω + a := by
            simpa only [abs_of_nonneg (hf n ω), abs_of_nonneg ha] using abs_sub (f n ω) a
          have hw := mul_le_mul_of_nonneg_left hh (hp n ω)
          nlinarith only [hw, mul_nonneg (hp n ω) hδ.le]
        · simp only [hbad, ite_false, mul_zero, add_zero]
          have hh := abs_le.mp (le_of_not_gt hbad)
          apply mul_le_mul_of_nonneg_left _ (hp n ω)
          linarith only [hh.1, le_of_not_gt hbad]
      have hh := sum_le_sum (s := univ) (fun ω _ => hpoint ω)
      simp only [sum_add_distrib, ← mul_sum, mul_add, mul_sub, sum_sub_distrib,
        ← sum_mul, hp1 n, one_mul] at hh
      exact hh
    have hright : Tendsto (fun n => (∑ ω, p n ω * f n ω) - a + 2 * δ +
        2 * a * (∑ ω, if δ < |f n ω - a| then p n ω else 0)) atTop (𝓝 (2 * δ)) := by
      simpa only [sub_self, zero_add, mul_zero, add_zero] using
        ((hmean.sub_const a).add_const (2 * δ)).add ((hprob δ hδ).const_mul (2 * a))
    exact (hright.eventually (gt_mem_nhds (show 2 * δ < b by dsimp only [δ]; linarith only [hb]))).mono
      fun n hn => (hbound n).trans_lt hn

/-- Mean absolute convergence supplies both mean and probability
convergence, with no bound on the finite alphabets. -/
theorem finite_mean_and_probability_of_l1 {Ω : ℕ → Type*}
    [∀ n, Fintype (Ω n)] (p f : ∀ n, Ω n → ℝ) (hp : ∀ n ω, 0 ≤ p n ω)
    (hp1 : ∀ n, ∑ ω, p n ω = 1) {a : ℝ}
    (hL1 : Tendsto (fun n => ∑ ω, p n ω * |f n ω - a|) atTop (𝓝 0)) :
    Tendsto (fun n => ∑ ω, p n ω * f n ω) atTop (𝓝 a) ∧
      ∀ δ : ℝ, 0 < δ → Tendsto
        (fun n => ∑ ω, if δ < |f n ω - a| then p n ω else 0) atTop (𝓝 0) := by
  constructor
  · rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hL1.eventually (gt_mem_nhds hε)] with n hn
    exact (finite_abs_mean_sub_le (p n) (f n) (hp n) (hp1 n) a).trans_lt hn
  · intro δ hδ
    have hbound (n : ℕ) : (∑ ω, if δ < |f n ω - a| then p n ω else 0) ≤
        (∑ ω, p n ω * |f n ω - a|) / δ := by
      apply (le_div_iff₀ hδ).mpr
      simpa only [mul_comm] using finite_markov_abs (p n) (fun ω => f n ω - a) (hp n) hδ
    apply squeeze_zero
      (fun n => sum_nonneg fun ω _ => by split_ifs; exact hp n ω; exact le_rfl) hbound
    simpa only [zero_div] using hL1.div_const δ

end Submission.Obl.br3_selected_profile_affine_block_laws
