import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.HamiltonEstimate

/-! Converting a power pinching estimate into the input of the gradient maximum principle. -/

namespace Submission.Obl.SphereFlow__ThreeD__type_one_roundness

open Set Filter
open scoped Topology

/-- A power strictly below two is bounded by any positive multiple of the square,
up to an additive constant, away from zero. Negative exponents are allowed. -/
theorem subquadratic_power_bound (C p m ε : ℝ)
    (hp : p < 2) (hm : 0 < m) (hε : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ q : ℝ, m ≤ q → C * q ^ p ≤ ε * q ^ 2 + B := by
  have hlim : Tendsto (fun q : ℝ => C * q ^ (p - 2)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (show 0 < 2 - p by linarith)).const_mul C
    simpa only [neg_sub, mul_zero] using h
  obtain ⟨a, ha⟩ := eventually_atTop.mp ((tendsto_order.mp hlim).2 ε hε)
  let Q := max a m
  have hc : ContinuousOn (fun q : ℝ => C * q ^ p) (Icc m Q) :=
    continuousOn_const.mul (continuousOn_id.rpow_const (fun q hq =>
      Or.inl (ne_of_gt (hm.trans_le hq.1))))
  obtain ⟨B, hb⟩ := isCompact_Icc.bddAbove_image hc
  refine ⟨max 0 B, le_max_left _ _, ?_⟩
  intro q hq
  by_cases hqQ : q ≤ Q
  · have hbound : C * q ^ p ≤ B := hb ⟨q, ⟨hq, hqQ⟩, rfl⟩
    have hnonneg : 0 ≤ ε * q ^ 2 := by positivity
    linarith [le_max_right (0 : ℝ) B]
  · have hpos : 0 < q := hm.trans_le hq
    have hlarge := ha q ((le_max_left _ _).trans (lt_of_not_ge hqQ).le)
    have heq : q ^ p = q ^ (p - 2) * q ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast q 2, ← Real.rpow_add hpos]
      congr 1
      norm_num
    rw [heq]
    have hbound := mul_le_mul_of_nonneg_right hlarge.le (sq_nonneg q)
    nlinarith [le_max_left (0 : ℝ) B]

/-- Uniform power pinching, with a positive scalar lower bound, implies the additive
subquadratic smallness used in `hamilton_gradient_estimate`. -/
theorem additive_pinching_of_power {ι : Type*} (S U : ι → ℝ)
    {C δ m : ℝ} (hδ : 0 < δ) (hm : 0 < m)
    (hS : ∀ i, m ≤ S i) (hpinch : ∀ i, U i ≤ C * S i ^ (2 - δ)) :
    ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 0 ≤ B ∧ ∀ i, U i ≤ ε * S i ^ 2 + B := by
  intro ε hε
  obtain ⟨B, hB, hb⟩ := subquadratic_power_bound C (2 - δ) m ε (by linarith) hm hε
  exact ⟨B, hB, fun i => (hpinch i).trans (hb _ (hS i))⟩

end Submission.Obl.SphereFlow__ThreeD__type_one_roundness
