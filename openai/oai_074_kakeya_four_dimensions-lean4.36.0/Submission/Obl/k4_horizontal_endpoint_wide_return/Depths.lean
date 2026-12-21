import Mathlib
set_option linter.unusedVariables false
namespace Submission.Obl.k4_horizontal_endpoint_wide_return

/-- A choice of the three return depths, retaining strict power savings. -/
theorem exists_return_depths {d κ sMax U e₀ : ℝ}
    (hd : 0 ≤ d) (hd1 : d < 1) (hκ : 0 < κ) (hκ2 : 2 * κ < 1)
    (hsMax : 0 < sMax) (hU : 2 * sMax < U) (he₀ : 0 < e₀) :
    ∃ s₀ s u v : ℝ,
      0 < s₀ ∧ 3 * s₀ / 2 < sMax ∧ 100 * s₀ < e₀ ∧
      s₀ < s ∧ 0 < u ∧ 0 < v ∧
      s + u < sMax ∧ s + v < s + u ∧ s + u < U ∧
      v < (1 - d) * u / 4 ∧
      (1 + κ) * (s + u - s₀) < κ * s₀ ∧
      s + u - s₀ < s₀ * min κ (1 - 2 * κ) / 4 ∧
      (10 / (1 - d) + 3) * u < 2 * κ * (s - s₀) ∧
      (10 / (1 - d) + 3) * u < κ * s := by
  let s₀ := min (sMax / 4) (e₀ / 200)
  have hs₀ : 0 < s₀ := lt_min (by positivity) (by positivity)
  have hs₀Max : s₀ ≤ sMax / 4 := min_le_left _ _
  have hs₀e : s₀ ≤ e₀ / 200 := min_le_right _ _
  let gain := s₀ * min κ (1 - 2 * κ) / 4
  have hgain : 0 < gain := by dsimp [gain]; positivity
  let B := min (s₀ / 2) (min gain (κ * s₀ / (1 + κ)))
  have hB : 0 < B := by dsimp [B]; positivity
  have hBs : B ≤ s₀ / 2 := min_le_left _ _
  have hBg : B ≤ gain := (min_le_right _ _).trans (min_le_left _ _)
  have hBκ : B ≤ κ * s₀ / (1 + κ) := (min_le_right _ _).trans (min_le_right _ _)
  let δ := B / 4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let C := 10 / (1 - d) + 3
  have hC : 0 < C := by dsimp [C]; positivity
  let u := min (δ / 4) (κ * δ / (4 * C))
  have hu : 0 < u := by dsimp [u]; positivity
  have huδ : u ≤ δ / 4 := min_le_left _ _
  have huC : u ≤ κ * δ / (4 * C) := min_le_right _ _
  have hCu : C * u ≤ κ * δ / 4 := by
    have := (le_div_iff₀ (by positivity : 0 < 4 * C)).mp huC
    nlinarith
  let v := (1 - d) * u / 8
  have hv : 0 < v := by dsimp [v]; positivity
  have hvu : v < u := by dsimp [v]; nlinarith
  have hδu : δ + u < B := by dsimp [δ] at *; linarith
  have hmargin : (1 + κ) * (δ + u) < κ * s₀ := by
    have hpos : 0 < 1 + κ := by positivity
    have h := (lt_div_iff₀ hpos).mp (hδu.trans_le hBκ)
    nlinarith
  refine ⟨s₀, s₀ + δ, u, v, hs₀, ?_, ?_, ?_, hu, hv, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · dsimp [v]; nlinarith
  · convert hmargin using 1 <;> ring
  · change s₀ + δ + u - s₀ < gain
    linarith
  · change C * u < 2 * κ * (s₀ + δ - s₀)
    have hκδ : 0 < κ * δ := mul_pos hκ hδ
    nlinarith
  · change C * u < κ * (s₀ + δ)
    have hκδ : 0 < κ * δ := mul_pos hκ hδ
    have hκs : 0 < κ * s₀ := mul_pos hκ hs₀
    nlinarith
end Submission.Obl.k4_horizontal_endpoint_wide_return
