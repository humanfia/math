import Mathlib
import Submission.Obl.iharm_three_point_second_variation.Defs

/-!
# Uniform negativity of the explicit second variation (o040)

For a fixed `C²` localizer `B ≥ δ / 2`, the second variation `secondVar B P c h r` of the
three-point test along the SR direction is negative once `‖P‖ ≤ C`, `‖c‖ ≤ 1 / 2`,
`‖h‖ ≤ C r²` and `0 < r < ρ`, for one `ρ > 0` depending only on `δ`, `C` and `B`
(Prop 2.5, parent o030).

On the closed `1/2`-ball, `B`, `DB` and `D²B` are bounded by `M0`, `M1`, `M2`.  For
`r ≤ 1` and `2 C² r ≤ 5 δ / 32` the radial coefficient satisfies `δ / 4 ≤ a ≤ M0`, so
`secondVar ≤ -3 δ³ / (256 √r) + K` with `K` depending only on `C, M0, M1, M2`.
-/

namespace Submission.Obl.iharm_three_point_second_variation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

lemma sqrt_le_one_of_le {r : ℝ} (hr1 : r ≤ 1) : Real.sqrt r ≤ 1 := by
  have h := Real.sqrt_le_sqrt hr1
  rwa [Real.sqrt_one] at h

lemma flatR'_bounds {r : ℝ} (hr1 : r ≤ 1) : 13 / 16 ≤ flatR' r ∧ flatR' r ≤ 1 := by
  have hs0 := Real.sqrt_nonneg r
  have hs1 := sqrt_le_one_of_le hr1
  unfold flatR'
  constructor <;> linarith

lemma flatR_bounds {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : 0 ≤ flatR r ∧ flatR r ≤ r := by
  have hs0 := Real.sqrt_nonneg r
  have hs1 := sqrt_le_one_of_le hr1
  unfold flatR
  constructor <;> nlinarith [mul_nonneg hr0 hs0, mul_nonneg hr0 (sub_nonneg.2 hs1)]

omit [CompleteSpace E] in
lemma penaltyVar_le (h k : E) {r v H K V : ℝ} (hr : 0 < r) (hH : 0 ≤ H) (_hK : 0 ≤ K)
    (hV : 0 ≤ V) (hh : ‖h‖ ≤ H * r ^ 2) (hk : ‖k‖ ≤ K * r) (hv : |v| ≤ V) :
    penaltyVar h k r v ≤ 2 * K ^ 2 + 8 * V * H * K + 6 * V ^ 2 * H ^ 2 := by
  unfold penaltyVar
  have hk2 : ‖k‖ ^ 2 ≤ (K * r) ^ 2 := pow_le_pow_left₀ (norm_nonneg k) hk 2
  have hh2 : ‖h‖ ^ 2 ≤ (H * r ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg h) hh 2
  have hv2 : v ^ 2 ≤ V ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg v) hv 2
    rwa [sq_abs] at this
  have hcross : -(v * inner ℝ h k) ≤ V * H * K * r ^ 3 := by
    calc -(v * inner ℝ h k) ≤ |v * inner ℝ h k| := neg_le_abs _
      _ = |v| * |inner ℝ h k| := abs_mul _ _
      _ ≤ V * (‖h‖ * ‖k‖) :=
          mul_le_mul hv (abs_real_inner_le_norm h k) (abs_nonneg _) hV
      _ ≤ V * ((H * r ^ 2) * (K * r)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hh hk (norm_nonneg k) (mul_nonneg hH (sq_nonneg r))) hV
      _ = V * H * K * r ^ 3 := by ring
  have h1 : 2 * ‖k‖ ^ 2 / r ^ 2 ≤ 2 * K ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have h2 : -(8 * v * inner ℝ h k / r ^ 3) ≤ 8 * V * H * K := by
    rw [← neg_div, div_le_iff₀ (by positivity)]
    nlinarith
  have h3 : 6 * v ^ 2 * ‖h‖ ^ 2 / r ^ 4 ≤ 6 * V ^ 2 * H ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have := mul_le_mul hv2 hh2 (sq_nonneg _) (sq_nonneg _)
    nlinarith
  linarith

omit [CompleteSpace E] in
lemma weightVar_le (B : E → ℝ) (c w : E) {r a δ A M1 M2 W : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hδ : 0 < δ) (hBc : δ / 2 ≤ B c) (ha : δ / 4 ≤ a) (hA : a ≤ A)
    (hM1 : ‖fderiv ℝ B c‖ ≤ M1) (hM2 : ‖fderiv ℝ (fderiv ℝ B) c‖ ≤ M2) (hw : ‖w‖ ≤ W) :
    weightVar B c w r a ≤ -3 * δ ^ 3 / (256 * Real.sqrt r) + 4 * A * M1 * W + M2 * W ^ 2 := by
  unfold weightVar
  have hs : 0 < Real.sqrt r := Real.sqrt_pos.2 hr
  obtain ⟨hf'0, hf'1⟩ := flatR'_bounds hr1
  obtain ⟨hf0, hf1⟩ := flatR_bounds hr.le hr1
  have ha0 : 0 < a := by linarith
  have hW : 0 ≤ W := (norm_nonneg w).trans hw
  have hM1' : 0 ≤ M1 := (norm_nonneg _).trans hM1
  have hM2' : 0 ≤ M2 := (ContinuousLinearMap.opNorm_nonneg _).trans hM2
  have t1 : -3 * B c * a ^ 2 / (8 * Real.sqrt r) ≤ -3 * δ ^ 3 / (256 * Real.sqrt r) := by
    have ha2 : (δ / 4) ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (by linarith) ha 2
    have hBa : δ ^ 3 / 32 ≤ B c * a ^ 2 := by
      have := mul_le_mul hBc ha2 (by positivity) (by linarith)
      nlinarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hd1 : |fderiv ℝ B c w| ≤ M1 * W := by
    calc |fderiv ℝ B c w| = ‖fderiv ℝ B c w‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ B c‖ * ‖w‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ M1 * W := mul_le_mul hM1 hw (norm_nonneg _) hM1'
  have t2 : 4 * a * flatR' r * fderiv ℝ B c w ≤ 4 * A * M1 * W := by
    have h1 : fderiv ℝ B c w ≤ M1 * W := (le_abs_self _).trans hd1
    have h2 : a * flatR' r * fderiv ℝ B c w ≤ a * flatR' r * (M1 * W) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : a * flatR' r ≤ A := by nlinarith
    have h4 : a * flatR' r * (M1 * W) ≤ A * (M1 * W) :=
      mul_le_mul_of_nonneg_right h3 (by positivity)
    nlinarith
  have hd2 : |fderiv ℝ (fderiv ℝ B) c w w| ≤ M2 * W ^ 2 := by
    calc |fderiv ℝ (fderiv ℝ B) c w w| = ‖fderiv ℝ (fderiv ℝ B) c w w‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ (fderiv ℝ B) c‖ * ‖w‖ * ‖w‖ := ContinuousLinearMap.le_opNorm₂ _ _ _
      _ ≤ M2 * W * W := by gcongr
      _ = M2 * W ^ 2 := by ring
  have t3 : flatR r * fderiv ℝ (fderiv ℝ B) c w w ≤ M2 * W ^ 2 := by
    have h1 : fderiv ℝ (fderiv ℝ B) c w w ≤ M2 * W ^ 2 := (le_abs_self _).trans hd2
    have h2 : flatR r * fderiv ℝ (fderiv ℝ B) c w w ≤ flatR r * (M2 * W ^ 2) :=
      mul_le_mul_of_nonneg_left h1 hf0
    have h3 : flatR r * (M2 * W ^ 2) ≤ 1 * (M2 * W ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  linarith

lemma norm_grad (B : E → ℝ) (c : E) : ‖grad B c‖ = ‖fderiv ℝ B c‖ := by
  unfold grad
  exact LinearIsometryEquiv.norm_map _ _

/-- The pointwise estimate: `secondVar ≤ -3 δ³ / (256 √r) + K`. -/
lemma secondVar_le_of_bounds (B : E → ℝ) (P c h : E) {r δ C M0 M1 M2 : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) (hδ : 0 < δ) (hC : 0 < C)
    (hrC : 2 * C ^ 2 * r ≤ 5 * δ / 32)
    (hBc : δ / 2 ≤ B c) (hBM : B c ≤ M0)
    (hM1 : ‖fderiv ℝ B c‖ ≤ M1) (hM2 : ‖fderiv ℝ (fderiv ℝ B) c‖ ≤ M2)
    (hP : ‖P‖ ≤ C) (hh : ‖h‖ ≤ C * r ^ 2) :
    secondVar B P c h r ≤ -3 * δ ^ 3 / (256 * Real.sqrt r) +
      (M1 ^ 2 / 2 + 8 * M0 * C * M1 + 24 * M0 ^ 2 * C ^ 2 +
        4 * M0 * M1 * (2 * C + M1 / 2) + M2 * (2 * C + M1 / 2) ^ 2) := by
  have hM1' : 0 ≤ M1 := (norm_nonneg _).trans hM1
  have hM0 : 0 ≤ M0 := by linarith
  obtain ⟨hf'0, hf'1⟩ := flatR'_bounds hr1
  obtain ⟨hf0, hf1⟩ := flatR_bounds hr.le hr1
  -- the penalty ratio `‖h‖² / r³ ≤ C² r`
  have hq0 : 0 ≤ ‖h‖ ^ 2 / r ^ 3 := by positivity
  have hq : ‖h‖ ^ 2 / r ^ 3 ≤ C ^ 2 * r := by
    rw [div_le_iff₀ (by positivity)]
    have := pow_le_pow_left₀ (norm_nonneg h) hh 2
    nlinarith
  -- the radial coefficient
  have ha_lo : δ / 4 ≤ slope B c h r := by
    unfold slope
    have : δ / 2 * (13 / 16) ≤ B c * flatR' r :=
      mul_le_mul hBc hf'0 (by norm_num) (by linarith)
    have h2 : 2 * ‖h‖ ^ 2 / r ^ 3 = 2 * (‖h‖ ^ 2 / r ^ 3) := by ring
    rw [h2]
    nlinarith
  have ha_hi : slope B c h r ≤ M0 := by
    unfold slope
    have : B c * flatR' r ≤ B c * 1 := mul_le_mul_of_nonneg_left hf'1 (by linarith)
    have h2 : 2 * ‖h‖ ^ 2 / r ^ 3 = 2 * (‖h‖ ^ 2 / r ^ 3) := by ring
    rw [h2]
    nlinarith
  -- the velocities
  have hg : ‖grad B c‖ ≤ M1 := (norm_grad B c).le.trans hM1
  have hk : ‖hVel B c r‖ ≤ M1 / 2 * r := by
    unfold hVel
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
    have := mul_le_mul (div_le_div_of_nonneg_right hf1 (by norm_num : (0:ℝ) ≤ 2)) hg
      (norm_nonneg _) (by positivity)
    linarith
  have hw : ‖cVel B P c h r‖ ≤ 2 * C + M1 / 2 := by
    unfold cVel
    have e1 : ‖(flatR r / 2) • grad B c‖ ≤ M1 / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have := mul_le_mul (div_le_div_of_nonneg_right (hf1.trans hr1) (by norm_num : (0:ℝ) ≤ 2))
        hg (norm_nonneg _) (by norm_num)
      linarith
    have e2 : ‖(1 / r ^ 2) • h‖ ≤ C := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), one_div,
        inv_mul_le_iff₀ (by positivity)]
      linarith
    calc ‖P + (flatR r / 2) • grad B c - (1 / r ^ 2) • h‖
        ≤ ‖P + (flatR r / 2) • grad B c‖ + ‖(1 / r ^ 2) • h‖ := norm_sub_le _ _
      _ ≤ ‖P‖ + ‖(flatR r / 2) • grad B c‖ + ‖(1 / r ^ 2) • h‖ := by
          gcongr; exact norm_add_le _ _
      _ ≤ C + M1 / 2 + C := by gcongr
      _ = 2 * C + M1 / 2 := by ring
  have hv : |2 * slope B c h r| ≤ 2 * M0 := by
    rw [abs_le]; constructor <;> linarith
  have hpen := penaltyVar_le h (hVel B c r) hr hC.le (by positivity) (by positivity) hh hk hv
  have hwt := weightVar_le B c (cVel B P c h r) hr hr1 hδ hBc ha_lo ha_hi hM1 hM2 hw
  unfold secondVar
  nlinarith [hpen, hwt]

/-- **Uniform negativity.** For a fixed `C²` localizer `B ≥ δ / 2` there is one radius
threshold `ρ > 0` below which the explicit second variation is negative, uniformly over
`‖P‖ ≤ C`, `‖c‖ ≤ 1 / 2` and `‖h‖ ≤ C r²`. -/
theorem secondVar_neg [FiniteDimensional ℝ E] {δ C : ℝ} (hδ : 0 < δ) (hC : 0 < C)
    {B : E → ℝ} (hB : ContDiff ℝ 2 B) (hBlow : ∀ z, δ / 2 ≤ B z) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (P c h : E) (r : ℝ), ‖P‖ ≤ C → ‖c‖ ≤ 1 / 2 → 0 < r → r < ρ →
      ‖h‖ ≤ C * r ^ 2 → secondVar B P c h r < 0 := by
  have hK : IsCompact (Metric.closedBall (0 : E) (1 / 2)) := isCompact_closedBall _ _
  obtain ⟨M0, hM0⟩ := hK.exists_bound_of_continuousOn hB.continuous.continuousOn
  obtain ⟨M1, hM1⟩ := hK.exists_bound_of_continuousOn
    (hB.continuous_fderiv (by norm_num)).continuousOn
  obtain ⟨M2, hM2⟩ := hK.exists_bound_of_continuousOn
    ((hB.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)).continuousOn
  have h0 : (0 : E) ∈ Metric.closedBall (0 : E) (1 / 2) := Metric.mem_closedBall_self (by norm_num)
  have hM0' : 0 ≤ M0 := (norm_nonneg _).trans (hM0 0 h0)
  have hM1' : 0 ≤ M1 := (norm_nonneg _).trans (hM1 0 h0)
  have hM2' : 0 ≤ M2 := (norm_nonneg _).trans (hM2 0 h0)
  set K := M1 ^ 2 / 2 + 8 * M0 * C * M1 + 24 * M0 ^ 2 * C ^ 2 +
    4 * M0 * M1 * (2 * C + M1 / 2) + M2 * (2 * C + M1 / 2) ^ 2 with hKdef
  have hK0 : 0 ≤ K := by positivity
  set t := 3 * δ ^ 3 / (256 * (K + 1)) with htdef
  have ht : 0 < t := by positivity
  refine ⟨min (min 1 (5 * δ / (64 * C ^ 2))) (t ^ 2), by positivity, ?_⟩
  intro P c h r hP hc hr hrρ hh
  have hr1 : r ≤ 1 := (hrρ.le.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hrC' : r ≤ 5 * δ / (64 * C ^ 2) := (hrρ.le.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hrC : 2 * C ^ 2 * r ≤ 5 * δ / 32 := by
    rw [le_div_iff₀ (by positivity)] at hrC'
    nlinarith
  have hrt : r < t ^ 2 := hrρ.trans_le (min_le_right _ _)
  have hst : Real.sqrt r < t := (Real.sqrt_lt' ht).2 hrt
  have hs : 0 < Real.sqrt r := Real.sqrt_pos.2 hr
  have hc' : c ∈ Metric.closedBall (0 : E) (1 / 2) := by simpa using hc
  have hBM : B c ≤ M0 := (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (hM0 c hc'))
  have hbound := secondVar_le_of_bounds B P c h hr hr1 hδ hC hrC (hBlow c) hBM
    (hM1 c hc') (hM2 c hc') hP hh
  rw [← hKdef] at hbound
  have hmain : K < 3 * δ ^ 3 / (256 * Real.sqrt r) := by
    rw [lt_div_iff₀ (by positivity)]
    have h1 : t * (256 * (K + 1)) = 3 * δ ^ 3 := by
      rw [htdef]; field_simp
    nlinarith
  have hneg : -3 * δ ^ 3 / (256 * Real.sqrt r) = -(3 * δ ^ 3 / (256 * Real.sqrt r)) := by ring
  linarith

end Submission.Obl.iharm_three_point_second_variation
