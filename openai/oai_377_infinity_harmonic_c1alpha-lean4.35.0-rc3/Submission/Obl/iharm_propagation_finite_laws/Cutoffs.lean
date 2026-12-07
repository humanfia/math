import Submission.Obl.iharm_propagation_finite_laws.Potentials

namespace Submission.Obl.iharm_propagation_finite_laws

open Filter Real
open scoped Topology

theorem log_four_div_tendsto :
    Tendsto (fun x : ℝ => (log x) ^ 4 / x) atTop (𝓝 0) := by
  simpa only [Real.rpow_ofNat, Real.rpow_one] using
    (isLittleO_log_rpow_rpow_atTop (4 : ℝ) (s := 1) (by norm_num)).tendsto_div_nhds_zero

theorem log_shift_four_div_tendsto :
    Tendsto (fun x : ℝ => (1 + log (x + 18)) ^ 4 / x) atTop (𝓝 0) := by
  have hx : Tendsto (fun x : ℝ => x + 18) atTop atTop := by
    apply tendsto_atTop_mono (fun x => by linarith : ∀ x : ℝ, x ≤ x + 18) tendsto_id
  have hlog := log_four_div_tendsto.comp hx
  have hinv : Tendsto (fun x : ℝ => 1 / x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have hquot : Tendsto (fun x : ℝ => (x + 18) / x) atTop (𝓝 1) := by
    have h : Tendsto (fun x : ℝ => 1 + 18 * (1 / x)) atTop (𝓝 (1 + 18 * 0)) :=
      tendsto_const_nhds.add (hinv.const_mul 18)
    simp only [mul_zero, add_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    field_simp
  have hup : Tendsto (fun x : ℝ => 16 * ((log (x + 18)) ^ 4 / (x + 18)) *
      ((x + 18) / x)) atTop (𝓝 0) := by
    simpa using (hlog.const_mul 16).mul hquot
  apply squeeze_zero' _ _ hup
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    positivity
  · filter_upwards [eventually_gt_atTop (0 : ℝ),
      (Real.tendsto_log_atTop.comp hx).eventually_ge_atTop 1] with x hx hlog
    dsimp only [Function.comp_def] at hlog
    have hpow : (1 + log (x + 18)) ^ 4 ≤ 16 * (log (x + 18)) ^ 4 := by
      have h := pow_le_pow_left₀ (by linarith : 0 ≤ 1 + log (x + 18))
        (by linarith : 1 + log (x + 18) ≤ 2 * log (x + 18)) 4
      nlinarith only [h]
    have he : 16 * ((log (x + 18)) ^ 4 / (x + 18)) * ((x + 18) / x) =
        (16 * (log (x + 18)) ^ 4) / x := by
      field_simp
    rw [he]
    exact div_le_div_of_nonneg_right hpow hx.le

theorem exists_large_radius (A : ℝ) :
    ∃ R : ℝ, 2 ≤ R ∧ A * (R + 1) * (1 + (1 + log (R + 18)) ^ 4) ≤ R ^ 2 / 8 := by
  have hinv : Tendsto (fun x : ℝ => 1 / x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have hlim : Tendsto (fun x : ℝ =>
      A * (1 + 1 / x) * (1 / x + (1 + log (x + 18)) ^ 4 / x)) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds.add hinv).const_mul A).mul
      (hinv.add log_shift_four_div_tendsto)
  have he := hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))
  obtain ⟨R, hR, he⟩ := ((eventually_ge_atTop (2 : ℝ)).and he).exists
  refine ⟨R, hR, ?_⟩
  have hR0 : 0 < R := by linarith
  have heq : A * (1 + 1 / R) * (1 / R + (1 + log (R + 18)) ^ 4 / R) =
      (A * (R + 1) * (1 + (1 + log (R + 18)) ^ 4)) / R ^ 2 := by field_simp
  rw [heq] at he
  convert (div_le_iff₀ (sq_pos_of_pos hR0)).mp (le_of_lt he) using 1 <;> ring

theorem initialPotential_le {C R : ℝ} (hR : 0 ≤ R) :
    initialPotential C R ≤ (31 + 524924 * C ^ 2) *
      ((R + 1) * (1 + (1 + log (R + 18)) ^ 4)) := by
  let T := (R + 1) * (1 + (1 + log (R + 18)) ^ 4)
  have hL : 0 ≤ (1 + log (R + 18)) ^ 4 := by positivity
  have hRL := mul_nonneg hR hL
  have hT1 : 1 ≤ T := by dsimp [T]; nlinarith
  have hTR : R ≤ T := by dsimp [T]; nlinarith
  have hTL : (1 + log (R + 18)) ^ 4 ≤ T := by dsimp [T]; nlinarith
  have h1 := mul_le_mul_of_nonneg_left hTR (by norm_num : (0 : ℝ) ≤ 31)
  have h2 := mul_le_mul_of_nonneg_left hTL (by positivity : 0 ≤ 124 * C ^ 2)
  have h3 := mul_le_mul_of_nonneg_left hT1 (by positivity : 0 ≤ 524800 * C ^ 2)
  dsimp [initialPotential]
  nlinarith only [h1, h2, h3]

theorem exists_cutoff (C a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ R : ℝ, 2 ≤ R ∧ initialPotential C R +
      (R + 1) * (a * (1 + log (R + 18)) ^ 4 + b) ≤ R ^ 2 / 8 := by
  obtain ⟨R, hR, hbound⟩ := exists_large_radius (31 + 524924 * C ^ 2 + a + b)
  refine ⟨R, hR, le_trans ?_ hbound⟩
  have hR0 : 0 ≤ R := by linarith
  have hinit := initialPotential_le (C := C) hR0
  have hbud : a * (1 + log (R + 18)) ^ 4 + b ≤
      (a + b) * (1 + (1 + log (R + 18)) ^ 4) := by
    nlinarith only [mul_nonneg hb (show 0 ≤ (1 + log (R + 18)) ^ 4 by positivity), ha]
  have hm := mul_le_mul_of_nonneg_left hbud (by linarith : 0 ≤ R + 1)
  linarith

end Submission.Obl.iharm_propagation_finite_laws
