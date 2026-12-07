import Submission.Lib.IHarmRescaling
import Mathlib

namespace Submission.Obl.iharm_normalized_physical_fits

open Submission.Lib.IHarmRescaling

open Submission.Lib.IHarmRescaling

open Filter
open scoped Topology

/-- An exponential radius can absorb the linear cost of a chain of comparisons. -/
lemma exists_enclosing_dyadic {K C S : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C) (hS : 0 ≤ S) :
    ∃ k : ℕ, S ≤ (2 : ℝ) ^ k ∧ 8 * K ≤ (2 : ℝ) ^ k ∧
      4 * K * (1 + (k + 2) * C) ≤ (2 : ℝ) ^ k := by
  have h₀ : Tendsto (fun k : ℕ => 1 / (2 : ℝ) ^ k) atTop (𝓝 0) := by
    simpa using tendsto_pow_const_div_const_pow_of_one_lt 0 (by norm_num : (1 : ℝ) < 2)
  have h₁ : Tendsto (fun k : ℕ => (k : ℝ) / (2 : ℝ) ^ k) atTop (𝓝 0) := by
    simpa using tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 2)
  have hlim : Tendsto (fun k : ℕ =>
      (8 * K + S + 4 * K + 8 * K * C) * (1 / (2 : ℝ) ^ k) +
      (4 * K * C) * ((k : ℝ) / (2 : ℝ) ^ k)) atTop (𝓝 0) := by
    simpa using (h₀.const_mul (8 * K + S + 4 * K + 8 * K * C)).add (h₁.const_mul (4 * K * C))
  obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))).exists
  have heq : (8 * K + S + 4 * K + 8 * K * C) * (1 / (2 : ℝ) ^ k) +
      (4 * K * C) * ((k : ℝ) / (2 : ℝ) ^ k) =
      (8 * K + S + 4 * K * (1 + (k + 2) * C)) / (2 : ℝ) ^ k := by ring
  rw [heq, div_lt_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) _)] at hk
  have hprod : 0 ≤ 4 * K * (1 + ((k : ℝ) + 2) * C) := by positivity
  exact ⟨k, by linarith, by linarith, by linarith⟩

end Submission.Obl.iharm_normalized_physical_fits
