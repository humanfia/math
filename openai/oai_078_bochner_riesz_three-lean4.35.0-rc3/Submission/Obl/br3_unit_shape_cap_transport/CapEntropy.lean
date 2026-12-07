import Submission.Lib.BR3Transport
import Submission.Lib.BR3Packet.LogSum

namespace Submission.Obl.br3_unit_shape_cap_transport

open Finset
open Classical
open Submission.Lib.BR3Transport

/-- Conditional relative entropy charges the mass of the cap supporting a column.
The law on the particles can have arbitrarily many labels of zero mass. -/
theorem cap_information_lower {I : Type*} [Fintype I]
    (q μ : I → ℝ) (S : Finset I) {Q M : ℝ}
    (hq : ∀ i, 0 ≤ q i) (hμ : ∀ i, 0 ≤ μ i)
    (hQ : ∑ i, q i = Q) (hQpos : 0 < Q)
    (hpositive : ∀ i, 0 < q i → 0 < μ i ∧ i ∈ S)
    (hcap : ∑ i ∈ S, μ i ≤ M) :
    -Q * Real.log M ≤ ∑ i, q i * Real.log (q i / (μ i * Q)) := by
  classical
  have hout (i : I) (hi : i ∉ S) : q i = 0 := by
    by_contra h
    exact hi (hpositive i (lt_of_le_of_ne (hq i) (Ne.symm h))).2
  have hsum : ∑ i ∈ S, q i = Q := by
    rw [← hQ]
    exact sum_subset (subset_univ S) (fun i _ hi => hout i hi)
  have hg := Submission.Lib.BR3Packet.finite_log_sum_le_log_bound S
    (fun i => q i / Q) μ
    (fun i _ => div_nonneg (hq i) hQpos.le)
    (by rw [← sum_div, hsum, div_self hQpos.ne'])
    (fun i _ => hμ i)
    (fun i _ hi => (hpositive i ((div_pos_iff_of_pos_right hQpos).mp hi)).1)
    hcap
  have hg' := mul_le_mul_of_nonneg_left hg hQpos.le
  have hterm (i : I) :
      Q * (q i / Q * (Real.log (μ i) - Real.log (q i / Q))) =
      -(q i * Real.log (q i / (μ i * Q))) := by
    by_cases hi : q i = 0
    · simp [hi]
    have hiq : 0 < q i := lt_of_le_of_ne (hq i) (Ne.symm hi)
    have him : 0 < μ i := (hpositive i hiq).1
    rw [Real.log_div hi hQpos.ne', Real.log_div hi (mul_ne_zero him.ne' hQpos.ne'),
      Real.log_mul him.ne' hQpos.ne']
    field_simp
    ring
  rw [mul_sum] at hg'
  simp_rw [hterm] at hg'
  have heq : (∑ i ∈ S, q i * Real.log (q i / (μ i * Q))) =
      ∑ i, q i * Real.log (q i / (μ i * Q)) := by
    exact sum_subset (subset_univ S) (by intro i _ hi; simp [hout i hi])
  rw [sum_neg_distrib, heq] at hg'
  linarith

/-- A cap mass bound controls the contribution of one column, including an
empty column. -/
theorem cap_column_score_le {I : Type*} [Fintype I]
    (q μ : I → ℝ) (S : Finset I) {e weight h : ℝ}
    (he : 0 < e) (he1 : e < 1)
    (hq : ∀ i, 0 ≤ q i) (hμ : ∀ i, 0 ≤ μ i)
    (hpositive : ∀ i, 0 < q i → 0 < μ i ∧ i ∈ S)
    (hcap : ∑ i ∈ S, μ i ≤ e ^ (weight - h)) :
    (∑ i, q i * (weight -
      Real.log (q i / (μ i * ∑ l, q l)) / Real.log (1 / e))) ≤
      (∑ i, q i) * h := by
  classical
  by_cases hQ : ∑ i, q i = 0
  · have hzero (i : I) : q i = 0 := by
      have hb := single_le_sum (fun i _ => hq i) (mem_univ i)
      rw [hQ] at hb
      exact le_antisymm hb (hq i)
    simp [hzero]
  have hQpos : 0 < ∑ i, q i := lt_of_le_of_ne (sum_nonneg (fun i _ => hq i))
    (Ne.symm hQ)
  have hlower := cap_information_lower q μ S hq hμ rfl hQpos hpositive hcap
  rw [Real.log_rpow he] at hlower
  have hell : 0 < Real.log (1 / e) := Real.log_pos ((one_lt_div he).mpr he1)
  have hdiv : (∑ i, q i) * (weight - h) ≤
      (∑ i, q i * Real.log (q i / (μ i * ∑ l, q l))) / Real.log (1 / e) := by
    apply (le_div_iff₀ hell).mpr
    simpa only [one_div, Real.log_inv, neg_mul, mul_neg, mul_assoc] using hlower
  simp only [mul_sub, sum_sub_distrib, ← mul_div_assoc, ← sum_div, ← sum_mul]
  linarith

/-- Individual root cap bounds imply the stochastic root-test bound. No
cardinality estimate on either finite alphabet enters this implication. -/
theorem rootBound_of_cap_bounds {n : ℕ} {e γ L h : ℝ}
    {μ : Fin n → ℝ} {V A : Fin n → ℂ}
    (he : 0 < e) (he1 : e < 1) (hprob : ∑ i, μ i = 1)
    (hcap : ∀ B F : ℝ, ∀ R Z W : ℂ,
      0 ≤ B → B ≤ F → F ≤ L → ‖R‖ = 1 →
      ∑ i ∈ univ.filter (fun i =>
        InRectangle (V i) Z R (e ^ B) (e ^ F) ∧
        InRectangle (A i) W R (e ^ B) (e ^ F)), μ i ≤
          e ^ (apertureWeight γ B F - h)) :
    RootBound e γ L μ V A h := by
  classical
  intro k q b a r z w hq hrow hshape hcompat
  have hμ (i : Fin n) : 0 ≤ μ i := by
    rw [← hrow i]
    exact sum_nonneg (fun j _ => hq i j)
  have hcol (j : Fin k) := cap_column_score_le
    (fun i => q i j) μ
    (univ.filter (fun i =>
      InRectangle (V i) (z j) (r j) (e ^ b j) (e ^ a j) ∧
      InRectangle (A i) (w j) (r j) (e ^ b j) (e ^ a j)))
    he he1 (fun i => hq i j) hμ
    (by
      intro i hi
      refine ⟨?_, mem_filter.mpr ⟨mem_univ _, hcompat i j hi⟩⟩
      apply hi.trans_le
      rw [← hrow i]
      exact single_le_sum (fun j _ => hq i j) (mem_univ j))
    (hcap (b j) (a j) (r j) (z j) (w j)
      (hshape j).1 (hshape j).2.1 (hshape j).2.2.1 (hshape j).2.2.2)
  rw [sum_comm]
  calc
    _ ≤ ∑ j, (∑ i, q i j) * h := sum_le_sum (fun j _ => hcol j)
    _ = h := by
      rw [← sum_mul, sum_comm]
      simp_rw [hrow]
      rw [hprob, one_mul]

end Submission.Obl.br3_unit_shape_cap_transport
