import Mathlib
import ChallengeDeps
import Submission.Lib.CliffordHeightOrder
import Submission.Lib.CliffordJetTransport
import Submission.Lib.CliffordHessianBoxes
import Submission.Obl.Clifford__trialChartBudget.Chart

/-! # The chart budget for the trial height

The radial coordinate belongs to one of 32 overlapping intervals. On each
interval we use the same scalar majorants at every point. The two tests on
their binomial convolutions are checked over ℚ in `Tests` and cast here.
-/

open Submission.Lib.CliffordEllipse.Ellipse (Plane)
open Submission.Lib.CliffordJetTransport (band)
open Submission.Lib.CliffordTrialChart (range_band)
open Submission.Lib.CliffordHeightOrder
open Submission.Lib.CliffordHessianBoxes (box)
namespace Submission.Obl.Clifford__trialChartBudget

theorem cover {p : Plane} (hp : p ∈ band) : ∃ l u : ℚ, Cell l u p := by
  obtain ⟨j,hj,hj'⟩ := Submission.Lib.CliffordHessianBoxes.cover p.1 (range_band hp)
  let i : Fin 32 := ⟨j.val / 2, by omega⟩
  have h₁ : 2 * (i.val : ℝ) ≤ j.val := by
    exact_mod_cast (show 2 * i.val ≤ j.val by dsimp [i]; omega)
  have h₂ : (j.val : ℝ) ≤ 2 * i.val + 1 := by
    exact_mod_cast (show j.val ≤ 2 * i.val + 1 by dsimp [i]; omega)
  simp only [box] at hj hj'
  push_cast at hj hj'
  have hu : p.1 ≤ (hi i : ℝ) := by unfold hi; push_cast; linarith
  refine ⟨lo i, hi i, hp, ?_, hu, abs_le.mpr ⟨?_,hu⟩, checked i⟩
  · unfold lo
    push_cast
    linarith
  · unfold hi
    push_cast
    linarith [(range_band hp).1, Nat.cast_nonneg (α := ℝ) i.val]

theorem amp_eq (l u : ℚ) (j : ℕ) : (amp l u j : ℝ) =
    Order.transfer (Order.prod (vals (rv l u)) (vals gj)) (vals (yv l u)) j := by
  rw [amp, move_eq, conv_eq]

theorem Cell.budget {p : Plane} {l u : ℚ} (h : Cell l u p) :
    Order.ChartBudget (vals gj) p := by
  refine ⟨vals (rv l u), vals (yv l u), qv l u, h.factor_bound, h.Ybound, h.q_bound, ?_, ?_⟩
  · intro j hj
    rw [← amp_eq]
    have ht := Rat.cast_le (K := ℝ) |>.mpr (h.tests.2.2.2.1 ⟨j, by omega⟩)
    push_cast at ht
    exact ht
  · rintro (_|j) hj hj'
    · omega
    rw [← amp_eq, ← amp_eq]
    have ht := Rat.cast_le (K := ℝ) |>.mpr (h.tests.2.2.2.2 ⟨j, by omega⟩)
    dsimp only at ht
    push_cast at ht ⊢
    rw [add_assoc (j : ℝ) 1 1, one_add_one_eq_two]
    exact ht

theorem values : vals gj = fun j : ℕ =>
    (![3.2,5.5,90,1600,70000,3000000,1200000000,500000000000,200000000000000,
      120000000000000000] : Fin 10 → ℝ) (Fin.ofNat 10 j) := by
  funext j
  unfold vals gj
  generalize Fin.ofNat 10 j = i
  fin_cases i <;> norm_num

end Submission.Obl.Clifford__trialChartBudget

open Submission.Obl.Clifford__trialChartBudget in
theorem Submission.Clifford.trialChartBudget : ∀ p ∈ interior Submission.Lib.CliffordJetTransport.band, Submission.Lib.CliffordHeightOrder.Order.ChartBudget (fun j : ℕ => (![3.2,5.5,90,1600,70000,3000000,1200000000,500000000000,200000000000000,120000000000000000] : Fin 10 → ℝ) (Fin.ofNat 10 j)) p := by
  intro p hp
  obtain ⟨l,u,h⟩ := cover (interior_subset hp)
  rw [← values]
  exact h.budget
