/- Adapted from LOT o169/x0619, Budget.lean. -/
import Mathlib

set_option autoImplicit false

namespace Submission.Obl.br3_rw_degree_controlled_collision_localization

open scoped BigOperators

/-- Charge each localized line bin to many original lines, while retaining an
explicit bound on the total number of bins charged to one original line. -/
theorem localized_bin_budget {I Z Y : Type*} (cells : Finset I)
    (bins : I → Finset Z) (lines : Finset Y) (charge : I → Z → Y → Prop)
    [∀ i z y, Decidable (charge i z y)]
    {M K : ℝ}
    (hbin : ∀ i ∈ cells, ∀ z ∈ bins i,
      M ≤ ((lines.filter (charge i z)).card : ℝ))
    (hline : ∀ y ∈ lines,
      (∑ i ∈ cells, (((bins i).filter (fun z => charge i z y)).card : ℝ)) ≤ K) :
    M * (∑ i ∈ cells, ((bins i).card : ℝ)) ≤ K * lines.card := by
  classical
  have hcount : (∑ i ∈ cells, ∑ z ∈ bins i, ((lines.filter (charge i z)).card : ℝ)) =
      ∑ y ∈ lines, ∑ i ∈ cells,
        (((bins i).filter (fun z => charge i z y)).card : ℝ) := by
    simp only [← Finset.sum_boole]
    calc
      _ = ∑ i ∈ cells, ∑ y ∈ lines, ∑ z ∈ bins i,
          (if charge i z y then (1 : ℝ) else 0) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.sum_comm]
      _ = _ := Finset.sum_comm
  calc
    _ = ∑ i ∈ cells, ∑ _z ∈ bins i, M := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ ≤ ∑ i ∈ cells, ∑ z ∈ bins i, ((lines.filter (charge i z)).card : ℝ) :=
      Finset.sum_le_sum fun i hi => Finset.sum_le_sum (hbin i hi)
    _ = _ := hcount
    _ ≤ ∑ _y ∈ lines, K := Finset.sum_le_sum hline
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring

/-- The counting budget becomes an original-population weighted budget as soon
as an upper bound on each original cell weight is supplied. -/
theorem weighted_localized_bin_budget {I Z Y : Type*} (cells : Finset I)
    (bins : I → Finset Z) (lines : Finset Y) (charge : I → Z → Y → Prop)
    [∀ i z y, Decidable (charge i z y)]
    (w : I → ℝ) {M K wmax : ℝ} (hM : 0 < M) (hwmax : 0 ≤ wmax)
    (hw : ∀ i ∈ cells, w i ≤ wmax)
    (hbin : ∀ i ∈ cells, ∀ z ∈ bins i,
      M ≤ ((lines.filter (charge i z)).card : ℝ))
    (hline : ∀ y ∈ lines,
      (∑ i ∈ cells, (((bins i).filter (fun z => charge i z y)).card : ℝ)) ≤ K) :
    ∑ i ∈ cells, w i * ((bins i).card : ℝ) ≤ wmax * (K * lines.card / M) := by
  classical
  have hcount := localized_bin_budget cells bins lines charge hbin hline
  have hsum : (∑ i ∈ cells, ((bins i).card : ℝ)) ≤ K * lines.card / M := by
    apply (le_div_iff₀ hM).mpr
    simpa only [mul_comm M] using hcount
  calc
    _ ≤ ∑ i ∈ cells, wmax * ((bins i).card : ℝ) :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hw i hi) (Nat.cast_nonneg _)
    _ = wmax * (∑ i ∈ cells, ((bins i).card : ℝ)) := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum hwmax

end Submission.Obl.br3_rw_degree_controlled_collision_localization
