/-
Adapted from: here:o002
Deployment helpers written in this workspace for obligation o002.
-/

import Mathlib.Data.ENNReal.Operations
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option autoImplicit false

namespace Submission.Lib.DeploymentCore

open Filter
open scoped ENNReal NNReal Topology BigOperators

/-- The additive form of the compression inequalities telescopes without truncated
subtraction. All class masses are finite, so they may be cancelled. -/
theorem compression_telescoping {cost mass error : ℕ → ℝ≥0∞}
    (hmass : ∀ n, mass n ≠ ⊤)
    (hstep : ∀ n, cost (n + 1) + mass n ≤ cost n + mass (n + 1) + error n) :
    ∀ n, cost n + mass 0 ≤ cost 0 + mass n + ∑ j ∈ Finset.range n, error j := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    apply (ENNReal.add_le_add_iff_right (hmass n)).mp
    calc
      (cost (n + 1) + mass 0) + mass n = (cost (n + 1) + mass n) + mass 0 := by ac_rfl
      _ ≤ (cost n + mass (n + 1) + error n) + mass 0 := add_le_add (hstep n) le_rfl
      _ = (cost n + mass 0) + mass (n + 1) + error n := by ac_rfl
      _ ≤ (cost 0 + mass n + ∑ j ∈ Finset.range n, error j) + mass (n + 1) + error n :=
        add_le_add (add_le_add ih le_rfl) le_rfl
      _ = (cost 0 + mass (n + 1) + ∑ j ∈ Finset.range (n + 1), error j) + mass n := by
        rw [Finset.sum_range_succ]
        ac_rfl

/-- Subdivision adds exactly the initial class mass minus the base mass. Combining this
balance with compression gives the deployment estimate at every finite stage. -/
theorem deployment_finite_bound {cost mass error : ℕ → ℝ≥0∞} {c : ℝ≥0∞}
    (hmass : ∀ n, mass n ≠ ⊤)
    (hstep : ∀ n, cost (n + 1) + mass n ≤ cost n + mass (n + 1) + error n)
    (hinit : cost 0 + 1 = c + mass 0) :
    ∀ n, 1 + cost n ≤ c + mass n + ∑ j ∈ Finset.range n, error j := by
  intro n
  apply (ENNReal.add_le_add_iff_right (hmass 0)).mp
  calc
    (1 + cost n) + mass 0 = (cost n + mass 0) + 1 := by ac_rfl
    _ ≤ (cost 0 + mass n + ∑ j ∈ Finset.range n, error j) + 1 :=
      add_le_add (compression_telescoping hmass hstep n) le_rfl
    _ = (cost 0 + 1) + mass n + ∑ j ∈ Finset.range n, error j := by ac_rfl
    _ = (c + mass 0) + mass n + ∑ j ∈ Finset.range n, error j := by rw [hinit]
    _ = (c + mass n + ∑ j ∈ Finset.range n, error j) + mass 0 := by ac_rfl

/-- Passing to a zero class-mass limit removes the finite-stage mass term. -/
theorem deployment_limit_bound {mass : ℕ → ℝ≥0∞} {δ c ε : ℝ≥0∞}
    (hmass : Tendsto mass atTop (𝓝 0))
    (hbound : ∀ n, 1 + δ ≤ c + mass n + ε) : 1 + δ ≤ c + ε := by
  have ht := ((tendsto_const_nhds (x := c)).add hmass).add (tendsto_const_nhds (x := ε))
  have ht' : Tendsto (fun n => c + mass n + ε) atTop (𝓝 (c + ε)) := by simpa using ht
  exact ge_of_tendsto' ht' hbound

/-- Finite-stage deployment inequalities imply the relative-cost lower bound up to the
chosen total compression error. -/
theorem deployment_bound_of_stages {cost mass error : ℕ → ℝ≥0∞} {δ c ε : ℝ≥0∞}
    (hmass : ∀ n, mass n ≠ ⊤)
    (hstep : ∀ n, cost (n + 1) + mass n ≤ cost n + mass (n + 1) + error n)
    (hinit : cost 0 + 1 = c + mass 0)
    (hdelta : ∀ n, δ ≤ cost n)
    (herror : ∀ n, ∑ j ∈ Finset.range n, error j ≤ ε)
    (hlim : Tendsto mass atTop (𝓝 0)) : 1 + δ ≤ c + ε := by
  apply deployment_limit_bound hlim
  intro n
  exact (add_le_add le_rfl (hdelta n)).trans
    ((deployment_finite_bound hmass hstep hinit n).trans (add_le_add le_rfl (herror n)))

/-- Remove both the compression error and the error of the finite graphing approximation. -/
theorem deployment_bound_of_approximations {δ c : ℝ≥0∞}
    (happrox : ∀ ρ : ℝ≥0, 0 < ρ → ∃ c' : ℝ≥0∞, c' ≤ c + ρ ∧
      ∀ ε : ℝ≥0, 0 < ε → 1 + δ ≤ c' + ε) : 1 + δ ≤ c := by
  apply ENNReal.le_of_forall_pos_le_add
  intro ρ hρ _
  obtain ⟨c', hc', hbound⟩ := happrox ρ hρ
  have : 1 + δ ≤ c' := ENNReal.le_of_forall_pos_le_add (fun ε hε _ => hbound ε hε)
  exact this.trans hc'

end Submission.Lib.DeploymentCore
