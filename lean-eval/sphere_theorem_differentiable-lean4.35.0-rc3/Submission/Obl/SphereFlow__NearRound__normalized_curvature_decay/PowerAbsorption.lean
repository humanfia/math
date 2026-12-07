import Mathlib

open Set Filter
open scoped Topology

namespace Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay

/-- A higher positive power absorbs a lower power, up to a constant. -/
theorem subcritical_power_bounded {C a p q : ℝ}
    (ha : 0 < a) (hp : 0 ≤ p) (hpq : p < q) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℝ, 0 ≤ s → C * s ^ p - a * s ^ q ≤ B := by
  have hlim : Tendsto (fun s : ℝ => C * s ^ (p - q)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (show 0 < q - p by linarith)).const_mul C
    simpa only [neg_sub, mul_zero] using h
  obtain ⟨r, hr⟩ := eventually_atTop.mp ((tendsto_order.mp hlim).2 a ha)
  let Q := max r 1
  have hQ : 1 ≤ Q := le_max_right _ _
  have hc : Continuous (fun s : ℝ => C * s ^ p - a * s ^ q) :=
    (continuous_const.mul (Real.continuous_rpow_const hp)).sub
      (continuous_const.mul (Real.continuous_rpow_const (by linarith)))
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image (hc.continuousOn (s := Icc 0 Q))
  refine ⟨max 0 B, le_max_left _ _, ?_⟩
  intro s hs
  by_cases hsQ : s ≤ Q
  · exact (hB ⟨s, ⟨hs, hsQ⟩, rfl⟩).trans (le_max_right _ _)
  · have hpos : 0 < s := by linarith
    have hlarge := (hr s ((le_max_left _ _).trans (le_of_not_ge hsQ))).le
    have heq : s ^ p = s ^ (p - q) * s ^ q := by
      rw [← Real.rpow_add hpos]
      congr 1
      ring
    have hbound := mul_le_mul_of_nonneg_right hlarge (Real.rpow_nonneg hs q)
    rw [heq]
    exact (by nlinarith : C * (s ^ (p - q) * s ^ q) - a * s ^ q ≤ 0).trans
      (le_max_left _ _)

/-- The absorption constant has explicit polynomial dependence on its small parameter. -/
theorem weighted_power_absorption {C a p q : ℝ}
    (ha : 0 < a) (hp : 0 ≤ p) (hpq : p < q) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ε s : ℝ, 0 < ε → 0 < s →
      C * s ^ p - a * ε * s ^ q ≤ B * ε ^ (-p / (q - p)) := by
  obtain ⟨B, hB, hb⟩ := subcritical_power_bounded (C := C) ha hp hpq
  refine ⟨B, hB, ?_⟩
  intro ε s hε hs
  have hqp : q - p ≠ 0 := by linarith
  have hscale : 0 < ε ^ (-p / (q - p)) := Real.rpow_pos_of_pos hε _
  have hpoint := hb (ε ^ (1 / (q - p)) * s) (by positivity)
  have hmul := mul_le_mul_of_nonneg_right hpoint hscale.le
  have hprod (r : ℝ) :
      (ε ^ (1 / (q - p)) * s) ^ r * ε ^ (-p / (q - p)) =
        ε ^ ((r - p) / (q - p)) * s ^ r := by
    rw [Real.mul_rpow (by positivity) hs.le, ← Real.rpow_mul hε.le]
    calc
      ε ^ (1 / (q - p) * r) * s ^ r * ε ^ (-p / (q - p)) =
          (ε ^ (1 / (q - p) * r) * ε ^ (-p / (q - p))) * s ^ r := by ring
      _ = _ := by
        rw [← Real.rpow_add hε]
        congr 2
        ring
  rw [sub_mul] at hmul
  have hfirst : C * (ε ^ (1 / (q - p)) * s) ^ p * ε ^ (-p / (q - p)) = C * s ^ p := by
    rw [mul_assoc, hprod, sub_self, zero_div, Real.rpow_zero, one_mul]
  have hsecond : a * (ε ^ (1 / (q - p)) * s) ^ q * ε ^ (-p / (q - p)) = a * ε * s ^ q := by
    rw [mul_assoc, hprod, div_self hqp, Real.rpow_one]
    ring
  rwa [hfirst, hsecond] at hmul

/-- Optimization of a small-parameter gradient estimate gives a subcubic power. -/
theorem subcubic_of_parameter_bound {ι : Type*} (S G : ι → ℝ)
    {B r : ℝ} (hB : 0 ≤ B) (hr : 0 ≤ r) (hS : ∀ i, 1 ≤ S i)
    (hbound : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ i,
      G i ≤ ε * S i ^ (3 : ℕ) + B * ε ^ (-r)) :
    ∀ i, G i ≤ (1 + B) * S i ^ (3 - 3 / (r + 1)) := by
  intro i
  have hs : 0 < S i := lt_of_lt_of_le zero_lt_one (hS i)
  have hr1 : 0 < r + 1 := by linarith
  let ε := S i ^ (-3 / (r + 1))
  have hε : 0 < ε := Real.rpow_pos_of_pos hs _
  have hε1 : ε ≤ 1 := by
    have h := Real.rpow_le_rpow_of_exponent_le (hS i)
      (show -3 / (r + 1) ≤ 0 by exact div_nonpos_of_nonpos_of_nonneg (by norm_num) hr1.le)
    simpa only [Real.rpow_zero] using h
  have he1 : ε * S i ^ (3 : ℕ) = S i ^ (3 - 3 / (r + 1)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hs]
    congr 1
    simp [ε]
    ring
  have he2 : ε ^ (-r) = S i ^ (3 - 3 / (r + 1)) := by
    dsimp [ε]
    rw [← Real.rpow_mul hs.le]
    congr 1
    field_simp
    ring
  have h := hbound ε hε hε1 i
  rw [he1, he2] at h
  nlinarith

end Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay
