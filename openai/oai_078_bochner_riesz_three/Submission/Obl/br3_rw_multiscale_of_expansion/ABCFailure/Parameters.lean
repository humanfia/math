import Submission.Obl.br3_rw_multiscale_of_expansion.ABCFailure.Bins

namespace Submission.Obl.br3_rw_multiscale_of_expansion.ABCFailure

theorem delta_rpow (M : ℕ) (u : ℝ) :
    (delta M) ^ u = (M : ℝ) ^ (-4 * u) := by
  have hδ : delta M = (M : ℝ) ^ (-4 : ℝ) := by
    rw [Real.rpow_neg (Nat.cast_nonneg M)]
    norm_num [delta]
  rw [hδ, ← Real.rpow_mul (Nat.cast_nonneg M)]

theorem delta_rpow_a (M : ℕ) : (delta M) ^ (-(3 / 4 : ℝ)) = (M : ℝ) ^ 3 := by
  rw [delta_rpow]
  norm_num

theorem delta_rpow_b (M : ℕ) : (delta M) ^ (-(1 / 2 : ℝ)) = (M : ℝ) ^ 2 := by
  rw [delta_rpow]
  norm_num

theorem log_delta {M : ℕ} (hM : 0 < M) :
    Real.log (delta M) = -4 * Real.log (M : ℝ) := by
  rw [delta, one_div, Real.log_inv, Real.log_pow]
  ring

/-- A single sufficiently large integer makes the construction meet any
positive input tolerances while defeating any positive expansion gain. -/
theorem exists_parameters {e h D : ℝ} (he : 0 < e) (hh : 0 < h) (hD : 0 < D) :
    ∃ M : ℕ, 0 < M ∧ delta M < D ∧ delta M < 1 ∧
      3 ≤ (delta M) ^ (-h) ∧ 6 < (delta M) ^ (-e) := by
  let R := max ((-Real.log D) / 4)
    (max (Real.log 3 / (4 * h)) (Real.log 6 / (4 * e)))
  obtain ⟨M, hMbig⟩ := exists_nat_gt (max 2 (Real.exp R))
  have hM2 : (2 : ℝ) < M := (le_max_left _ _).trans_lt hMbig
  have hm : (0 : ℝ) < M := by linarith
  have hM : 0 < M := Nat.cast_pos.mp hm
  have hMexp : Real.exp R < M := (le_max_right _ _).trans_lt hMbig
  have hlog : R < Real.log (M : ℝ) := by
    simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos R) hMexp
  have hlogD : (-Real.log D) / 4 < Real.log (M : ℝ) :=
    (le_max_left _ _).trans_lt hlog
  have hlogh : Real.log 3 / (4 * h) < Real.log (M : ℝ) :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hlog
  have hloge : Real.log 6 / (4 * e) < Real.log (M : ℝ) :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hlog
  have hδ : 0 < delta M := delta_pos hM
  refine ⟨M, hM, ?_, ?_, ?_, ?_⟩
  · apply (Real.log_lt_log_iff hδ hD).mp
    rw [log_delta hM]
    linarith
  · change 1 / (M : ℝ) ^ 4 < 1
    apply (div_lt_one (pow_pos hm 4)).mpr
    exact one_lt_pow₀ (by linarith : (1 : ℝ) < M) (by decide : (4 : ℕ) ≠ 0)
  · apply le_of_lt
    apply (Real.log_lt_log_iff (by norm_num : (0 : ℝ) < 3)
      (Real.rpow_pos_of_pos hδ (-h))).mp
    rw [Real.log_rpow hδ, log_delta hM]
    have hmul := (div_lt_iff₀ (by positivity : 0 < 4 * h)).mp hlogh
    nlinarith
  · apply (Real.log_lt_log_iff (by norm_num : (0 : ℝ) < 6)
      (Real.rpow_pos_of_pos hδ (-e))).mp
    rw [Real.log_rpow hδ, log_delta hM]
    have hmul := (div_lt_iff₀ (by positivity : 0 < 4 * e)).mp hloge
    nlinarith

end Submission.Obl.br3_rw_multiscale_of_expansion.ABCFailure
