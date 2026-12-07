import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace Submission.Obl.FixedPriceTransfer

open Set Filter
open scoped BigOperators Topology

/-- Altering numbers in `[0,1]` at at most `B.card` places changes their sum
from the constant sum by at most `B.card`. -/
theorem abs_sum_sub_card_mul_le {V : Type*} [Fintype V] (p : V → ℝ) (c : ℝ)
    (B : Finset V) (hp : ∀ v, 0 ≤ p v ∧ p v ≤ 1) (hc : 0 ≤ c ∧ c ≤ 1)
    (hgood : ∀ v, v ∉ B → p v = c) :
    |(∑ v, p v) - (Fintype.card V : ℝ) * c| ≤ (B.card : ℝ) := by
  classical
  have hterm (v : V) : |p v - c| ≤ if v ∈ B then (1 : ℝ) else 0 := by
    split_ifs with hv
    · exact abs_le.2 ⟨by linarith [(hp v).1], by linarith [(hp v).2]⟩
    · simp [hgood v hv]
  calc
    |(∑ v, p v) - (Fintype.card V : ℝ) * c| = |∑ v, (p v - c)| := by
      simp [Finset.sum_sub_distrib]
    _ ≤ ∑ v, |p v - c| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ v, if v ∈ B then (1 : ℝ) else 0 := Finset.sum_le_sum fun v _ => hterm v
    _ = (B.card : ℝ) := by simp

/-- The normalized version of the preceding estimate. -/
theorem abs_average_sub_le {n : ℕ} (p : Fin n → ℝ) (c : ℝ) (B : Finset (Fin n))
    (hp : ∀ v, 0 ≤ p v ∧ p v ≤ 1) (hc : 0 ≤ c ∧ c ≤ 1)
    (hgood : ∀ v, v ∉ B → p v = c) (hn : 0 < n) :
    |(∑ v, p v) / (n : ℝ) - c| ≤ (B.card : ℝ) / (n : ℝ) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsum := abs_sum_sub_card_mul_le p c B hp hc hgood
  rw [Fintype.card_fin] at hsum
  calc
    |(∑ v, p v) / (n : ℝ) - c| = |((∑ v, p v) - (n : ℝ) * c) / n| := by
      congr 1
      field_simp [ne_of_gt hn']
    _ = |(∑ v, p v) - (n : ℝ) * c| / n := by rw [abs_div, abs_of_pos hn']
    _ ≤ (B.card : ℝ) / n := div_le_div_of_nonneg_right hsum hn'.le

end Submission.Obl.FixedPriceTransfer
