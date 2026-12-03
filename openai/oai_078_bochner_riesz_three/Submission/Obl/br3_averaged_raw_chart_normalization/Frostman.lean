import Submission.Obl.br3_weighted_graph_separation.Cells

set_option autoImplicit false

namespace Submission.Obl.br3_averaged_raw_chart_normalization

open Finset
open scoped Classical

/-- A probability Frostman bound on `[t,1]` controls an enlarged test radius,
including the cases below `t` and above `1`. -/
theorem frostman_enlarge {X : Type*} (Y : Finset X) (μ : X → ℝ) (f : X → ℝ)
    {t b L C R S : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (hb : 0 ≤ b) (hb1 : b ≤ 1) (hL : 1 ≤ L) (hC : 1 ≤ C)
    (hμ : ∀ x ∈ Y, 0 ≤ μ x) (hprob : (∑ x ∈ Y, μ x) = 1)
    (hF : ∀ z ρ : ℝ, t ≤ ρ → ρ ≤ 1 →
      (∑ x ∈ Y.filter (fun x => |f x-z| ≤ ρ), μ x) ≤ L * ρ^b)
    (hR : 0 < R) (hR1 : R ≤ 1) (htR : t ≤ C*R) (hS : S ≤ C*R) (z : ℝ) :
    (∑ x ∈ Y.filter (fun x => |f x-z| ≤ S), μ x) ≤ C*L*R^b := by
  have hCp : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hL0 : 0 ≤ L := by linarith
  by_cases hCR : C*R ≤ 1
  · calc
      _ ≤ ∑ x ∈ Y.filter (fun x => |f x-z| ≤ C*R), μ x :=
        sum_le_sum_of_subset_of_nonneg (by
          intro x hx
          exact mem_filter.mpr ⟨(mem_filter.mp hx).1, (mem_filter.mp hx).2.trans hS⟩)
          (fun x hx _ => hμ x (mem_filter.mp hx).1)
      _ ≤ L * (C*R)^b := hF z (C*R) htR hCR
      _ = L * (C^b * R^b) := by rw [Real.mul_rpow hCp.le hR.le]
      _ ≤ L * (C * R^b) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (by
          simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hC hb1)
          (Real.rpow_nonneg hR.le _)) hL0
      _ = C*L*R^b := by ring
  · have hmass : (∑ x ∈ Y.filter (fun x => |f x-z| ≤ S), μ x) ≤ 1 := by
      rw [← hprob]
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun x hx _ => hμ x hx)
    have hpow : R ≤ R^b := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hR hR1 hb1
    have hprod : R ≤ L*R^b := by
      calc R ≤ R^b := hpow
           _ ≤ L*R^b := by nlinarith [Real.rpow_nonneg hR.le b]
    have hh := mul_le_mul_of_nonneg_left hprod hCp.le
    exact hmass.trans (by nlinarith)

end Submission.Obl.br3_averaged_raw_chart_normalization
