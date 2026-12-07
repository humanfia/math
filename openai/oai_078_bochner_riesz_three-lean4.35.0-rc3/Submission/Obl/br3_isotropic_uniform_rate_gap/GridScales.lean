import Mathlib

namespace Submission.Obl.br3_isotropic_uniform_rate_gap

/-- An integer base giving N nested blocks down to the terminal precision. -/
noncomputable def gridBase (ε : ℝ) (N : ℕ) : ℕ := ⌈ε ^ (-(1 / (N : ℝ)))⌉₊

theorem gridBase_bounds {ε : ℝ} {N : ℕ} (hN : 0 < N) (hε : 0 < ε) (hε1 : ε < 1) :
    2 ≤ gridBase ε N ∧
    ε ^ (-(1 / (N : ℝ))) ≤ (gridBase ε N : ℝ) ∧
    (gridBase ε N : ℝ) ≤ 2 * ε ^ (-(1 / (N : ℝ))) ∧
    1 ≤ ε * (gridBase ε N : ℝ) ^ N ∧
    ε * (gridBase ε N : ℝ) ^ N ≤ (2 : ℝ) ^ N ∧
    Real.log (1 / ε) ≤ (N : ℝ) * Real.log (gridBase ε N) ∧
    (N : ℝ) * Real.log (gridBase ε N) ≤ Real.log (1 / ε) + N * Real.log 2 := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  let x : ℝ := ε ^ (-(1 / (N : ℝ)))
  have hxpos : 0 < x := Real.rpow_pos_of_pos hε _
  have hx1 : 1 < x := Real.one_lt_rpow_of_pos_of_lt_one_of_neg hε hε1
    (neg_lt_zero.mpr (one_div_pos.mpr hNr))
  have hlo : x ≤ (gridBase ε N : ℝ) := Nat.le_ceil x
  have hMpos : (0 : ℝ) < gridBase ε N := lt_trans zero_lt_one (hx1.trans_le hlo)
  have hM2 : 2 ≤ gridBase ε N := by
    have hh : (1 : ℝ) < gridBase ε N := hx1.trans_le hlo
    have hh' : 1 < gridBase ε N := by exact_mod_cast hh
    omega
  have hhi : (gridBase ε N : ℝ) ≤ 2 * x := by
    have hh := Nat.ceil_lt_add_one hxpos.le
    change (gridBase ε N : ℝ) < x + 1 at hh
    linarith only [hh, hx1]
  have hell : Real.log (1 / ε) = -Real.log ε := by simp
  have hxlog : Real.log x = Real.log (1 / ε) / N := by
    rw [Real.log_rpow hε, hell]
    ring
  have hloglo := Real.log_le_log hxpos hlo
  rw [hxlog] at hloglo
  have hlow : Real.log (1 / ε) ≤ (N : ℝ) * Real.log (gridBase ε N) := by
    have hh := (div_le_iff₀ hNr).mp hloglo
    simpa only [mul_comm] using hh
  have hloghi := Real.log_le_log hMpos hhi
  rw [Real.log_mul (by norm_num) hxpos.ne', hxlog] at hloghi
  have hhigh : (N : ℝ) * Real.log (gridBase ε N) ≤ Real.log (1 / ε) + N * Real.log 2 := by
    have hh := mul_le_mul_of_nonneg_left hloghi hNr.le
    have hc : (N : ℝ) * (Real.log (1 / ε) / N) = Real.log (1 / ε) := by field_simp
    nlinarith only [hh, hc]
  have hprodpos : 0 < ε * (gridBase ε N : ℝ) ^ N :=
    mul_pos hε (pow_pos hMpos _)
  have hprodlog : Real.log (ε * (gridBase ε N : ℝ) ^ N) =
      Real.log ε + (N : ℝ) * Real.log (gridBase ε N) := by
    rw [Real.log_mul hε.ne' (pow_pos hMpos N).ne', Real.log_pow]
  have hscale : 1 ≤ ε * (gridBase ε N : ℝ) ^ N := by
    apply (Real.log_le_log_iff (by norm_num : (0 : ℝ) < 1) hprodpos).mp
    rw [Real.log_one, hprodlog]
    rw [hell] at hlow
    linarith only [hlow]
  have hscaleup : ε * (gridBase ε N : ℝ) ^ N ≤ (2 : ℝ) ^ N := by
    apply (Real.log_le_log_iff hprodpos (by positivity : 0 < (2 : ℝ) ^ N)).mp
    rw [hprodlog, Real.log_pow]
    rw [hell] at hhigh
    linarith only [hhigh]
  exact ⟨hM2, hlo, hhi, hscale, hscaleup, hlow, hhigh⟩

/-- Every fixed additive loss is negligible compared to one grid-block logarithm. -/
theorem exists_gridBase_log_large {N : ℕ} (hN : 0 < N) (L : ℝ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ε < 1 ∧ L ≤ Real.log (gridBase ε N) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨min 1 (Real.exp (-(N : ℝ) * (|L| + 1))),
    lt_min (by norm_num) (Real.exp_pos _), ?_⟩
  intro ε hε hε0
  have hε1 := hε0.trans_le (min_le_left _ _)
  have he := hε0.trans_le (min_le_right _ _)
  have hlog := Real.log_lt_log hε he
  rw [Real.log_exp] at hlog
  have hlow := (gridBase_bounds hN hε hε1).2.2.2.2.2.1
  have hell : Real.log (1 / ε) = -Real.log ε := by simp
  rw [hell] at hlow
  refine ⟨hε1, ?_⟩
  have hL := le_abs_self L
  nlinarith only [hlog, hlow, hL, hNr]

/-- The representative strip width is bounded by the required epsilon power. -/
theorem gridBase_strip_width {ε θ : ℝ} {N : ℕ} (hN : 0 < N)
    (hε : 0 < ε) (hε1 : ε < 1) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hlarge : 2 * (N : ℝ) * Real.log 18 ≤ θ * Real.log (1 / ε)) :
    16 * (gridBase ε N : ℝ) ^ (-θ) + 2 / (gridBase ε N : ℝ) ≤
      ε ^ (θ / (2 * (N : ℝ))) := by
  obtain ⟨hM2, hlo, hhi, hscale, hscaleup, hloglo, hloghi⟩ := gridBase_bounds hN hε hε1
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hMr : (1 : ℝ) ≤ gridBase ε N := by exact_mod_cast (show 1 ≤ gridBase ε N by omega)
  have hMpos : (0 : ℝ) < gridBase ε N := lt_of_lt_of_le zero_lt_one hMr
  have hell : Real.log (1 / ε) = -Real.log ε := by simp
  have hgrid : Real.log (1 / ε) / N ≤ Real.log (gridBase ε N) :=
    (div_le_iff₀ hNr).mpr (by simpa only [mul_comm] using hloglo)
  have hpow : (gridBase ε N : ℝ) ^ (-θ) ≤ ε ^ (θ / (N : ℝ)) := by
    apply (Real.log_le_log_iff (Real.rpow_pos_of_pos hMpos _) (Real.rpow_pos_of_pos hε _)).mp
    rw [Real.log_rpow hMpos, Real.log_rpow hε]
    calc
      _ ≤ -θ * (Real.log (1 / ε) / N) :=
        mul_le_mul_of_nonpos_left hgrid (neg_nonpos.mpr hθ.le)
      _ = _ := by rw [hell]; ring
  have hinv : (gridBase ε N : ℝ)⁻¹ ≤ (gridBase ε N : ℝ) ^ (-θ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hMr (by linarith)
  have hlog18 : Real.log 18 ≤ θ * Real.log (1 / ε) / (2 * (N : ℝ)) :=
    (le_div_iff₀ (by positivity)).mpr (by nlinarith only [hlarge])
  have hfactor : 18 * ε ^ (θ / (N : ℝ)) ≤ ε ^ (θ / (2 * (N : ℝ))) := by
    apply (Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos hε _)).mp
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hε _).ne',
      Real.log_rpow hε, Real.log_rpow hε]
    calc
      _ ≤ θ * Real.log (1 / ε) / (2 * (N : ℝ)) + (θ / (N : ℝ)) * Real.log ε :=
        add_le_add hlog18 le_rfl
      _ = _ := by rw [hell]; field_simp <;> ring
  calc
    _ ≤ 18 * (gridBase ε N : ℝ) ^ (-θ) := by
      have hh := mul_le_mul_of_nonneg_left hinv (show (0 : ℝ) ≤ 2 by norm_num)
      simp only [div_eq_mul_inv] at ⊢
      linarith only [hh]
    _ ≤ 18 * ε ^ (θ / (N : ℝ)) := mul_le_mul_of_nonneg_left hpow (by norm_num)
    _ ≤ _ := hfactor

/-- Omitting the final two blocks leaves a child scale with room for the last test. -/
theorem gridBase_child_scale {ε : ℝ} {N d : ℕ} (hN : 0 < N)
    (hε : 0 < ε) (hε1 : ε < 1) (hd : d + 2 ≤ N)
    (hlarge : (N : ℝ) ^ 2 * Real.log 2 ≤ Real.log (1 / ε)) :
    ε ^ (1 - 1 / (2 * (N : ℝ))) ≤ ((gridBase ε N : ℝ) ^ d)⁻¹ ∧
      ((gridBase ε N : ℝ) ^ d)⁻¹ ≤ 1 := by
  obtain ⟨hM2, hlo, hhi, hscale, hscaleup, hloglo, hloghi⟩ := gridBase_bounds hN hε hε1
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hMr : (1 : ℝ) ≤ gridBase ε N := by exact_mod_cast (show 1 ≤ gridBase ε N by omega)
  have hMpos : (0 : ℝ) < gridBase ε N := lt_of_lt_of_le zero_lt_one hMr
  have hlog : 0 ≤ Real.log (gridBase ε N) := Real.log_nonneg hMr
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hellpos : 0 ≤ Real.log (1 / ε) :=
    (Real.log_pos ((one_lt_div hε).mpr hε1)).le
  have hdr : (d : ℝ) + 2 ≤ N := by exact_mod_cast hd
  have hdl := mul_le_mul_of_nonneg_right (show (d : ℝ) ≤ (N : ℝ) - 2 by linarith) hlog
  have hdlN := mul_le_mul_of_nonneg_left hdl hNr.le
  have hu := mul_le_mul_of_nonneg_left hloghi (show (0 : ℝ) ≤ (N : ℝ) - 2 by linarith)
  have herr : ((N : ℝ) - 2) * N * Real.log 2 ≤ Real.log (1 / ε) := by
    have haux : ((N : ℝ) - 2) * N * Real.log 2 ≤ (N : ℝ) ^ 2 * Real.log 2 := by
      nlinarith only [hNr, hlog2, mul_nonneg hNr.le hlog2]
    exact haux.trans hlarge
  refine ⟨?_, (inv_le_one₀ (pow_pos hMpos d)).mpr (one_le_pow₀ hMr)⟩
  apply (Real.log_le_log_iff (Real.rpow_pos_of_pos hε _) (inv_pos.mpr (pow_pos hMpos d))).mp
  rw [Real.log_rpow hε, Real.log_inv, Real.log_pow]
  apply (mul_le_mul_iff_right₀ hNr).mp
  have hell : Real.log (1 / ε) = -Real.log ε := by simp
  have heq : (N : ℝ) * ((1 - 1 / (2 * (N : ℝ))) * Real.log ε) =
      -((N : ℝ) - 1 / 2) * Real.log (1 / ε) := by
    rw [hell]
    field_simp <;> ring
  rw [heq]
  nlinarith only [hdlN, hu, herr, hellpos]

end Submission.Obl.br3_isotropic_uniform_rate_gap
