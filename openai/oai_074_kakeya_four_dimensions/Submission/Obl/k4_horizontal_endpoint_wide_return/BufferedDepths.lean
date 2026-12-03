import Submission.Obl.k4_horizontal_endpoint_wide_return.Depths

namespace Submission.Obl.k4_horizontal_endpoint_wide_return

/-- Choose the common mesh exponent before calling the universal endpoint engine. -/
theorem exists_projection_mesh {U e₀ buffer : ℝ}
    (hU : 0 < U) (he₀ : 0 < e₀) (hbuffer : 0 < buffer) :
    ∃ M : ℝ, 0 < M ∧ M < e₀ ∧ buffer * M < U ∧ buffer * M < e₀ := by
  let M := min (U / (2 * (buffer + 1))) (e₀ / (2 * (buffer + 1)))
  have hM : 0 < M := by dsimp [M]; positivity
  have hb : 0 < 2 * (buffer + 1) := by positivity
  have hMU := (le_div_iff₀ hb).mp (show M ≤ U / (2 * (buffer + 1)) from min_le_left _ _)
  have hMe := (le_div_iff₀ hb).mp (show M ≤ e₀ / (2 * (buffer + 1)) from min_le_right _ _)
  have hbM : 0 < buffer * M := mul_pos hbuffer hM
  exact ⟨M, hM, by nlinarith, by nlinarith, by nlinarith⟩

/-- After the endpoint engine has supplied its range, choose all return depths
with the common mesh exponent fixed and all required inequalities strict. -/
theorem exists_buffered_return_depths {d κ sMax U M buffer : ℝ}
    (hd : 0 ≤ d) (hd1 : d < 1) (hκ : 0 < κ) (hκ2 : 2 * κ < 1)
    (hsMax : 0 < sMax) (hU : 2 * sMax < U) (hM : 0 < M) (hbuffer : 0 < buffer) :
    ∃ s₀ s u v : ℝ,
      0 < s₀ ∧ buffer * s₀ < M ∧ 100 * s₀ < M ∧ s₀ < s ∧
      0 < u ∧ 0 < v ∧ v < u ∧ v < (1 - d) * u / 4 ∧
      s + u < U ∧ s + u < sMax ∧ s + u < 3 * s₀ / 2 ∧
      (10 / (1 - d) + 3) * u < 2 * κ * (s - s₀) ∧
      (10 / (1 - d) + 3) * u < κ * s ∧
      (1 + κ) * (s + u - s₀) < κ * s₀ ∧
      s + u - s₀ < s₀ * min κ (1 - 2 * κ) / 4 := by
  let sMax' := min sMax (M / (2 * buffer))
  have hMax : 0 < sMax' := by dsimp [sMax']; positivity
  have hMaxle : sMax' ≤ sMax := min_le_left _ _
  have hMaxM : sMax' ≤ M / (2 * buffer) := min_le_right _ _
  have hUMax : 2 * sMax' < U := by linarith
  obtain ⟨s₀, s, u, v, hs₀, hsmall, h100, hs, hu, hv, hsu, hsv, hsU, hvgain,
      hdir, hgain, hw₁, hw₂⟩ := exists_return_depths hd hd1 hκ hκ2 hMax hUMax hM
  have hs₀Max : s₀ < sMax' := by linarith
  have hbufferM : buffer * s₀ < M := by
    have hmul := mul_lt_mul_of_pos_left hs₀Max hbuffer
    have hcap := (le_div_iff₀ (by positivity : 0 < 2 * buffer)).mp hMaxM
    nlinarith
  have hκ1 : κ < 1 := by linarith
  have hgap : κ * s₀ < (1 + κ) * (s₀ / 2) := by
    nlinarith [mul_pos hs₀ (sub_pos.mpr hκ1)]
  have hdelta : s + u - s₀ < s₀ / 2 :=
    (mul_lt_mul_iff_right₀ (by positivity : 0 < 1 + κ)).mp (hdir.trans hgap)
  exact ⟨s₀, s, u, v, hs₀, hbufferM, h100, hs, hu, hv, by linarith, hvgain,
    hsU, hsu.trans_le hMaxle, by linarith, hw₁, hw₂, hdir, hgain⟩

end Submission.Obl.k4_horizontal_endpoint_wide_return
