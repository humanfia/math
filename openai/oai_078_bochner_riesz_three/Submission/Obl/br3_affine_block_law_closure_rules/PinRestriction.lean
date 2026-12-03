import Submission.Obl.br3_affine_block_law_closure_rules.ParentPair

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset

theorem pair_label_event_bound {P V : Type*} [Fintype P] [Fintype V]
    (p : P → V → ℝ) (μ : P → ℝ) (ν : V → ℝ) {K : ℝ}
    (hμ1 : ∑ a, μ a = 1) (hpair : ∀ a k, p a k ≤ K * μ a * ν k) (E : Finset V) :
    ∑ a, ∑ k ∈ E, p a k ≤ K * ∑ k ∈ E, ν k := by
  calc
    _ ≤ ∑ a, ∑ k ∈ E, K * μ a * ν k :=
      sum_le_sum (fun a _ => sum_le_sum (fun k _ => hpair a k))
    _ = _ := by simp only [← mul_sum, ← sum_mul, hμ1, mul_one]

/-- A separated chart carries at least a quarter of the graph whenever
the excluded pin event has mass at most a half. -/
theorem exists_heavy_pin_chart {P V : Type*} [Fintype P] [Fintype V]
    (p : P → V → ℝ) (hp : ∀ a k, 0 ≤ p a k) (hp1 : ∑ a, ∑ k, p a k = 1)
    (good : V → Prop) [DecidablePred good] (chart : V → Bool)
    (hbad : ∑ a, ∑ k ∈ univ.filter (fun k => ¬ good k), p a k ≤ 1 / 2) :
    ∃ c : Bool, 1 / 4 ≤ ∑ a, ∑ k ∈ univ.filter (fun k => good k ∧ chart k = c), p a k := by
  classical
  let m := fun c => ∑ a, ∑ k ∈ univ.filter (fun k => good k ∧ chart k = c), p a k
  have hsplit : m false + m true + (∑ a, ∑ k ∈ univ.filter (fun k => ¬ good k), p a k) = 1 := by
    rw [← hp1]
    simp only [m, sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro k _
    by_cases hg : good k <;> cases hc : chart k <;> simp [hg, hc]
  by_cases hf : 1 / 4 ≤ m false
  · exact ⟨false, hf⟩
  · exact ⟨true, by linarith⟩

noncomputable def columnPair {P V : Type*} [Fintype P] [Fintype V] [DecidableEq V]
    (p : P → V → ℝ) (E : Finset V) (a : P) (k : V) : ℝ :=
  parentPair (fun k a => p a k) E k a

theorem columnPair_total {P V : Type*} [Fintype P] [Fintype V] [DecidableEq V]
    (p : P → V → ℝ) (E : Finset V) (hM : 0 < ∑ a, ∑ k ∈ E, p a k) :
    ∑ a, ∑ k, columnPair p E a k = 1 := by
  rw [sum_comm]
  apply parentPair_total
  rw [sum_comm] at hM
  exact hM

theorem columnPair_le_four {P V : Type*} [Fintype P] [Fintype V] [DecidableEq V]
    (p : P → V → ℝ) (hp : ∀ a k, 0 ≤ p a k) (E : Finset V)
    (hM : 1 / 4 ≤ ∑ a, ∑ k ∈ E, p a k) (a : P) (k : V) :
    columnPair p E a k ≤ 4 * p a k := by
  have hM' : 1 / 4 ≤ pairMass (fun k a => p a k) E := by
    rw [sum_comm] at hM
    exact hM
  have hM0 : 0 < pairMass (fun k a => p a k) E := by linarith
  unfold columnPair parentPair
  split_ifs
  · apply (div_le_iff₀ hM0).mpr
    nlinarith [hp a k]
  · exact mul_nonneg (by norm_num) (hp a k)

end Submission.Obl.br3_affine_block_law_closure_rules
