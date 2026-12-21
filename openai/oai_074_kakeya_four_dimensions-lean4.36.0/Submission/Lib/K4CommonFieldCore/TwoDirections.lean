/- Adapted from: here:o250
Session x0877; original source Submission/Obl/k4_horizontal_wide_interval_return/TwoDirections.lean.
Earlier internal-tree provenance is retained below. -/
import Submission.Lib.K4ScalarActualSwitching.GridSampling

namespace Submission.Lib.K4CommonFieldCore

open Finset
open Submission.Lib.K4ScalarActualSwitching
open scoped Classical

/-- Two separated directions witness a dense common set of original states.
The state weights are normalized only as one global law. -/
theorem two_direction_witnesses {Q V : Type*} [Fintype Q] [Fintype V]
    (p : Q → ℝ) (π : V → ℝ) (R : Q → V → Prop) (sep : V → V → Prop)
    (hp : ∀ q, 0 ≤ p q) (hp1 : ∑ q, p q = 1)
    (hπ : ∀ v, 0 ≤ π v) (hπ1 : ∑ v, π v = 1)
    {a B : ℝ} (ha : 0 ≤ a) (hB : B < a ^ 2)
    (hdensity : a ≤ gridMean p (fun q => gridMean π (fun v => if R q v then 1 else 0)))
    (hnear : ∀ v, gridMean π (fun u => if sep v u then 0 else 1) ≤ B) :
    ∃ v₁ v₂, sep v₁ v₂ ∧ a ^ 2 - B ≤
      gridMean p (fun q => if R q v₁ ∧ R q v₂ then 1 else 0) := by
  classical
  let F : V → V → ℝ := fun v u =>
    gridMean p (fun q => if R q v ∧ R q u then 1 else 0)
  have hF0 : ∀ v u, 0 ≤ F v u := by
    intro v u
    exact gridMean_nonneg hp (fun q => by split_ifs <;> norm_num)
  have hF1 : ∀ v u, F v u ≤ 1 := by
    intro v u
    apply le_trans (gridMean_mono hp (fun q => ?_)) (le_of_eq (gridMean_const p hp1 1))
    split_ifs <;> norm_num
  have hsq : ∀ q, (gridMean π (fun v => if R q v then 1 else 0)) ^ 2 =
      gridMean π (fun v => gridMean π (fun u => if R q v ∧ R q u then 1 else 0)) := by
    intro q
    simp only [gridMean, pow_two, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro v _
    apply Finset.sum_congr rfl
    intro u _
    by_cases hv : R q v <;> by_cases hu : R q u <;> simp [hv, hu, mul_comm]
  have hdouble : a ^ 2 ≤ gridMean π (fun v => gridMean π (fun u => F v u)) := by
    calc a ^ 2 ≤ (gridMean p (fun q => gridMean π (fun v => if R q v then 1 else 0))) ^ 2 :=
          pow_le_pow_left₀ ha hdensity 2
      _ ≤ gridMean p (fun q => (gridMean π (fun v => if R q v then 1 else 0)) ^ 2) :=
          gridMean_pow_le 2 p _ hp hp1 (fun q => gridMean_nonneg hπ (fun v => by split_ifs <;> norm_num))
      _ = gridMean p (fun q => gridMean π (fun v => gridMean π
          (fun u => if R q v ∧ R q u then 1 else 0))) := by simp only [hsq]
      _ = gridMean π (fun v => gridMean p (fun q => gridMean π
          (fun u => if R q v ∧ R q u then 1 else 0))) := gridMean_comm p π _
      _ = _ := by
          apply congrArg (gridMean π)
          funext v
          exact gridMean_comm p π _
  let H : V → V → ℝ := fun v u => if sep v u then F v u else 0
  have hpoint : ∀ v u, F v u ≤ H v u + (if sep v u then 0 else 1) := by
    intro v u
    by_cases h : sep v u
    · simp [H, h]
    · simpa [H, h] using hF1 v u
  have hfar : a ^ 2 - B ≤ gridMean π (fun v => gridMean π (H v)) := by
    have hsplit : gridMean π (fun v => gridMean π (fun u => F v u)) ≤
        gridMean π (fun v => gridMean π (H v)) + B := by
      calc _ ≤ gridMean π (fun v => gridMean π
            (fun u => H v u + if sep v u then 0 else 1)) :=
              gridMean_mono hπ (fun v => gridMean_mono hπ (hpoint v))
        _ = gridMean π (fun v => gridMean π (H v)) +
            gridMean π (fun v => gridMean π (fun u => if sep v u then 0 else 1)) := by
              simp only [gridMean_add]
        _ ≤ _ := add_le_add le_rfl ((gridMean_mono hπ hnear).trans_eq (gridMean_const π hπ1 B))
    linarith only [hdouble, hsplit]
  let pairWeight : V × V → ℝ := fun z => π z.1 * π z.2
  have hw : ∀ z, 0 ≤ pairWeight z := fun z => mul_nonneg (hπ z.1) (hπ z.2)
  have hw1 : ∑ z, pairWeight z = 1 := by
    simp only [pairWeight, Fintype.sum_prod_type, ← Finset.mul_sum, hπ1, mul_one]
  have hpair : a ^ 2 - B ≤ gridMean pairWeight (fun z => H z.1 z.2) := by
    convert hfar using 1
    simp only [gridMean, pairWeight, Fintype.sum_prod_type, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    apply Finset.sum_congr rfl
    intro u _
    ring
  obtain ⟨⟨v, u⟩, hsel⟩ := gridMean_exists_ge pairWeight (fun z => H z.1 z.2) hw hw1 _ hpair
  have hs : sep v u := by
    by_contra hn
    have h0 : H v u = 0 := by simp [H, hn]
    rw [h0] at hsel
    linarith only [hB, hsel]
  exact ⟨v, u, hs, by simpa [H, hs] using hsel⟩

end Submission.Lib.K4CommonFieldCore
