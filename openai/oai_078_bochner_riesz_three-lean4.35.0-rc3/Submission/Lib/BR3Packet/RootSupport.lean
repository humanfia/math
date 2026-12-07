/-
Adapted from: here:o023
-/

import Submission.Lib.BR3Packet.LogSum

/-!
Support counts control stochastic root scores even when the particle marginal is
biased. No bound on the mass of a cap is needed in this finite step.
-/

namespace Submission.Lib.BR3Packet

/-- Support bounds give a root-score bound for arbitrary conditional laws on
those supports. This is the biased-marginal step used in Sections 10 and 11. -/
theorem root_score_le_of_cap_support
    {I J : Type*} (labels : Finset J) (cap : J → Finset I)
    (labelProb : J → ℝ) (conditionalProb : J → I → ℝ) (weight : J → ℝ)
    {lam level : ℝ} (hlam : 1 < lam)
    (hr : ∀ j ∈ labels, 0 ≤ labelProb j)
    (hrsum : ∑ j ∈ labels, labelProb j = 1)
    (hq : ∀ j ∈ labels, ∀ i ∈ cap j, 0 ≤ conditionalProb j i)
    (hqsum : ∀ j ∈ labels, ∑ i ∈ cap j, conditionalProb j i = 1)
    (hcap : ∀ j ∈ labels, ((cap j).card : ℝ) ≤ lam ^ (level - weight j)) :
    (∑ j ∈ labels, labelProb j *
      ((∑ i ∈ cap j, -(conditionalProb j i * Real.log (conditionalProb j i))) /
        Real.log lam + weight j)) ≤ level := by
  have hL : 0 < Real.log lam := Real.log_pos hlam
  have hc (j : J) (hj : j ∈ labels) :
      (∑ i ∈ cap j, -(conditionalProb j i * Real.log (conditionalProb j i))) /
        Real.log lam + weight j ≤ level := by
    have h := finite_log_sum_le_log_bound (cap j) (conditionalProb j) (fun _ => 1)
      (hq j hj) (hqsum j hj) (by intro i hi; norm_num)
      (by intro i hi hpi; norm_num)
      (M := lam ^ (level - weight j)) (by simpa using hcap j hj)
    simp only [Real.log_one, zero_sub, mul_neg] at h
    rw [Real.log_rpow (by linarith : 0 < lam)] at h
    have hd : (∑ i ∈ cap j, -(conditionalProb j i * Real.log (conditionalProb j i))) /
        Real.log lam ≤ level - weight j := (div_le_iff₀ hL).mpr h
    linarith
  calc
    _ ≤ ∑ j ∈ labels, labelProb j * level :=
      Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hc j hj) (hr j hj)
    _ = level := by rw [← Finset.sum_mul, hrsum, one_mul]

end Submission.Lib.BR3Packet
