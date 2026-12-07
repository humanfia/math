/-
Adapted from: here:o023

Finite packet-score algebra and Hilbert/measure bounds, developed on branch x0075.
-/

import Mathlib

/-!
Finite log-sum estimates for the root and endpoint packet scores in Section 12.1.
All weights are real, and zero probability weights contribute zero.
-/

namespace Submission.Lib.BR3Packet

/-- A weighted version of the tangent inequality for the logarithm. -/
theorem weighted_log_tangent {p w W : ℝ} (hp : 0 < p) (hw : 0 < w) (hW : 0 < W) :
    p * (Real.log w - Real.log p) ≤ p * Real.log W + w / W - p := by
  have ht := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos hw (mul_pos hW hp))) hp.le
  rw [Real.log_div hw.ne' (mul_pos hW hp).ne', Real.log_mul hW.ne' hp.ne'] at ht
  have hcancel : p * (w / (W * p) - 1) = w / W - p := by
    field_simp
  rw [hcancel] at ht
  linarith

/-- The finite Gibbs/log-sum bound, with a probability law supported on positive
weights. This is the score estimate used both unconditionally and within caps. -/
theorem finite_log_sum_le
    {I : Type*} (s : Finset I) (p w : I → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hpsum : ∑ i ∈ s, p i = 1)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (hpositive : ∀ i ∈ s, 0 < p i → 0 < w i)
    (hW : 0 < ∑ i ∈ s, w i) :
    (∑ i ∈ s, p i * (Real.log (w i) - Real.log (p i))) ≤
      Real.log (∑ i ∈ s, w i) := by
  have ht : ∀ i ∈ s, p i * (Real.log (w i) - Real.log (p i)) ≤
      p i * Real.log (∑ j ∈ s, w j) + w i / (∑ j ∈ s, w j) - p i := by
    intro i hi
    rcases (hp i hi).eq_or_lt with hpi | hpi
    · rw [← hpi]
      simp only [zero_mul, zero_add, sub_zero]
      exact div_nonneg (hw i hi) hW.le
    · exact weighted_log_tangent hpi (hpositive i hi hpi) hW
  have hsum := Finset.sum_le_sum ht
  simpa only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.sum_div, hpsum, one_mul, div_self hW.ne', add_sub_cancel_right] using hsum

/-- The maximizing law is proportional to the weights. -/
theorem finite_log_sum_eq
    {I : Type*} (s : Finset I) (w : I → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hW : 0 < ∑ i ∈ s, w i) :
    (∑ i ∈ s, (w i / (∑ j ∈ s, w j)) *
      (Real.log (w i) - Real.log (w i / (∑ j ∈ s, w j)))) =
      Real.log (∑ i ∈ s, w i) := by
  calc
    _ = ∑ i ∈ s, (w i / (∑ j ∈ s, w j)) * Real.log (∑ j ∈ s, w j) := by
      apply Finset.sum_congr rfl
      intro i hi
      rcases (hw i hi).eq_or_lt with hwi | hwi
      · simp [← hwi]
      · rw [Real.log_div hwi.ne' hW.ne']
        ring
    _ = _ := by rw [← Finset.sum_mul, ← Finset.sum_div, div_self hW.ne', one_mul]

/-- An upper bound on total mass gives the corresponding log-sum bound. -/
theorem finite_log_sum_le_log_bound
    {I : Type*} (s : Finset I) (p w : I → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hpsum : ∑ i ∈ s, p i = 1)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (hpositive : ∀ i ∈ s, 0 < p i → 0 < w i)
    {M : ℝ} (hM : ∑ i ∈ s, w i ≤ M) :
    (∑ i ∈ s, p i * (Real.log (w i) - Real.log (p i))) ≤ Real.log M := by
  have hW : 0 < ∑ i ∈ s, w i := by
    have hex : ∃ i ∈ s, 0 < p i :=
      (Finset.sum_pos_iff_of_nonneg hp).mp (by rw [hpsum]; norm_num)
    obtain ⟨i, hi, hpi⟩ := hex
    exact lt_of_lt_of_le (hpositive i hi hpi) (Finset.single_le_sum hw hi)
  exact (finite_log_sum_le s p w hp hpsum hw hpositive hW).trans
    (Real.log_le_log hW hM)

/-- The cap weight cancels its area exponent, leaving a nonpositive aspect
correction `-γ (a-b)`. This is the root aperture estimate in (12.3). -/
theorem root_cap_log_bound {lam C a b gamma M : ℝ}
    (hlam : 1 < lam) (hC : 0 < C) (hM : 0 < M)
    (hcap : M ≤ C * lam ^ (-a - b)) (hab : b ≤ a) (hgamma : 0 ≤ gamma) :
    Real.log M + Real.log lam * ((1 + gamma) * b + (1 - gamma) * a) ≤ Real.log C := by
  have hlog := Real.log_le_log hM hcap
  rw [Real.log_mul hC.ne' (Real.rpow_pos_of_pos (by linarith : 0 < lam) _).ne',
    Real.log_rpow (by linarith : 0 < lam)] at hlog
  have hcorr : Real.log lam * (gamma * (a - b)) ≥ 0 :=
    mul_nonneg (Real.log_pos hlam).le (mul_nonneg hgamma (sub_nonneg.mpr hab))
  nlinarith

/-- Total mass and cap mass bounds control every finite root score, including
stochastic cap labels. The scores use natural logarithms divided by `log lam`. -/
theorem root_score_bound
    {I J : Type*} (sites : Finset I) (labels : Finset J)
    (cap : J → Finset I) (mass p : I → ℝ) (labelProb : J → ℝ)
    (conditionalProb : J → I → ℝ) (a b : J → ℝ)
    {lam C V gamma : ℝ} (hlam : 1 < lam) (hC : 0 < C) (hV : 0 < V)
    (hgamma : 0 ≤ gamma) (hab : ∀ j ∈ labels, b j ≤ a j)
    (hp : ∀ i ∈ sites, 0 ≤ p i) (hpsum : ∑ i ∈ sites, p i = 1)
    (hmass : ∀ i, 0 ≤ mass i)
    (hpositive : ∀ i ∈ sites, 0 < p i → 0 < mass i)
    (htotal : ∑ i ∈ sites, mass i ≤ C * V)
    (hr : ∀ j ∈ labels, 0 ≤ labelProb j)
    (hrsum : ∑ j ∈ labels, labelProb j = 1)
    (hq : ∀ j ∈ labels, ∀ i ∈ cap j, 0 ≤ conditionalProb j i)
    (hqsum : ∀ j ∈ labels, ∑ i ∈ cap j, conditionalProb j i = 1)
    (hqpositive : ∀ j ∈ labels, ∀ i ∈ cap j,
      0 < conditionalProb j i → 0 < mass i)
    (hcap : ∀ j ∈ labels, ∑ i ∈ cap j, mass i ≤ C * lam ^ (-a j - b j)) :
    ((∑ i ∈ sites, p i * (Real.log (mass i) - Real.log (p i))) +
        (1 / 2 : ℝ) * ∑ j ∈ labels, labelProb j *
          ((∑ i ∈ cap j, conditionalProb j i *
              (Real.log (mass i) - Real.log (conditionalProb j i))) +
            Real.log lam * ((1 + gamma) * b j + (1 - gamma) * a j))) /
      Real.log lam ≤ Real.log V / Real.log lam + (3 / 2 : ℝ) * Real.log C / Real.log lam := by
  have htotalLog := finite_log_sum_le_log_bound sites p mass hp hpsum
    (fun i _ => hmass i) hpositive htotal
  rw [Real.log_mul hC.ne' hV.ne'] at htotalLog
  have hc (j : J) (hj : j ∈ labels) :
      (∑ i ∈ cap j, conditionalProb j i *
          (Real.log (mass i) - Real.log (conditionalProb j i))) +
        Real.log lam * ((1 + gamma) * b j + (1 - gamma) * a j) ≤ Real.log C := by
    have hlog := finite_log_sum_le_log_bound (cap j) (conditionalProb j) mass
      (hq j hj) (hqsum j hj) (fun i _ => hmass i) (hqpositive j hj) (hcap j hj)
    rw [Real.log_mul hC.ne' (Real.rpow_pos_of_pos (by linarith : 0 < lam) _).ne',
      Real.log_rpow (by linarith : 0 < lam)] at hlog
    have hcorr : Real.log lam * (gamma * (a j - b j)) ≥ 0 :=
      mul_nonneg (Real.log_pos hlam).le
        (mul_nonneg hgamma (sub_nonneg.mpr (hab j hj)))
    nlinarith
  have hcaps := Finset.sum_le_sum (fun j hj => mul_le_mul_of_nonneg_left (hc j hj) (hr j hj))
  rw [← Finset.sum_mul, hrsum, one_mul] at hcaps
  have hL : 0 < Real.log lam := Real.log_pos hlam
  apply (div_le_iff₀ hL).mpr
  field_simp
  nlinarith

/-- At the endpoint, a bound for every observation law bounds the cubic packet
sum. The test law is proportional to `mass^(3/2)`, with zero masses omitted. -/
theorem endpoint_moment_of_score_bound
    {I : Type*} (sites : Finset I) (mass : I → ℝ)
    (hmass : ∀ i ∈ sites, 0 ≤ mass i)
    {lam V K loss : ℝ} (hlam : 1 < lam) (hV : 0 < V)
    (hscore : ∀ p : I → ℝ,
      (∀ i ∈ sites, 0 ≤ p i) → (∑ i ∈ sites, p i = 1) →
      (∀ i ∈ sites, 0 < p i → 0 < mass i) →
      (∑ i ∈ sites, p i * ((3 / 2 : ℝ) * Real.log (mass i) - Real.log (p i))) /
        Real.log lam ≤ Real.log V / Real.log lam + K / Real.log lam + loss) :
    (∑ i ∈ sites, mass i ^ ((3 : ℝ) / 2)) ≤ Real.exp K * lam ^ loss * V := by
  let weight : I → ℝ := fun i => mass i ^ ((3 : ℝ) / 2)
  let W : ℝ := ∑ i ∈ sites, weight i
  have hw : ∀ i ∈ sites, 0 ≤ weight i := fun i hi => Real.rpow_nonneg (hmass i hi) _
  have hWnonneg : 0 ≤ W := Finset.sum_nonneg hw
  have hlam0 : 0 < lam := by linarith
  have hR : 0 < Real.exp K * lam ^ loss * V :=
    mul_pos (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hlam0 _)) hV
  change W ≤ _
  rcases hWnonneg.eq_or_lt with hWzero | hW
  · rw [← hWzero]
    exact hR.le
  let p : I → ℝ := fun i => weight i / W
  have hp : ∀ i ∈ sites, 0 ≤ p i := fun i hi => div_nonneg (hw i hi) hW.le
  have hpsum : ∑ i ∈ sites, p i = 1 := by
    change (∑ i ∈ sites, weight i / W) = 1
    rw [← Finset.sum_div]
    exact div_self hW.ne'
  have hpositive : ∀ i ∈ sites, 0 < p i → 0 < mass i := by
    intro i hi hpi
    by_contra! hmi
    have hmi0 : mass i = 0 := le_antisymm hmi (hmass i hi)
    have : p i = 0 := by simp [p, weight, hmi0]
    linarith
  have hidentity :
      (∑ i ∈ sites, p i * ((3 / 2 : ℝ) * Real.log (mass i) - Real.log (p i))) =
        Real.log W := by
    rw [← finite_log_sum_eq sites weight hw hW]
    apply Finset.sum_congr rfl
    intro i hi
    rcases (hmass i hi).eq_or_lt with hmi | hmi
    · simp [p, weight, ← hmi]
    · simp only [p, weight, Real.log_rpow hmi]
      ring
  have hs := hscore p hp hpsum hpositive
  rw [hidentity] at hs
  have hL : 0 < Real.log lam := Real.log_pos hlam
  have hlog : Real.log W ≤ Real.log V + K + loss * Real.log lam := by
    apply (div_le_iff₀ hL).mp at hs
    field_simp at hs
    nlinarith
  apply (Real.log_le_log_iff hW hR).mp
  rw [Real.log_mul (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hlam0 _)).ne' hV.ne',
    Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos hlam0 _).ne',
    Real.log_exp, Real.log_rpow hlam0]
  linarith

end Submission.Lib.BR3Packet
