import Submission.Obl.k4_matched_pair_representative_realization.Instance

/-!
# From one frequent index to the realization statement

`StepStatement C₂ K` says that at one index (large `N`, slack `κ ≤ N ^ (a/4)`, time scale
`2 ^ T ≤ N ^ (h + 1)`) the paired data give the rough data with loss `C₂ * a` and slack
`K * κ`, with output format exponents `M'`, `D'` fixed before the slack.  Then `Realization`.
-/

namespace Submission.Obl.k4_matched_pair_representative_realization

open Submission.Obl.k4_quadratic_atlas_normalization

/-- The single-index step consumed by `realization_of_step`. -/
def StepStatement (C₂ K : ℝ) : Prop :=
  ∀ (a L h : ℝ), 0 < a → 0 < L → ∀ (M D Mb Me De : ℕ), ∃ (N₀ : ℝ) (M' D' : ℕ),
    ∀ (N : ℝ) (W : ℕ) (ω : Fin W → ℝ) (ν : Fin W → MeasureTheory.Measure Traj)
      (E : Fin W → Set (Traj × ℝ)) (B : Fin W → ℝ) (κ : ℝ) (T : ℕ),
      N₀ ≤ N → IndexFacts N W ω ν E B Mb Me De → 1 ≤ κ → κ ≤ N ^ (a / 4) →
      (2 : ℝ) ^ T ≤ N ^ (h + 1) → PairedData N W ω ν E B L a M D κ T →
      RoughAt N W ω ν E B L (C₂ * a) M' D' (K * κ) T

theorem realization_of_step {C₂ K : ℝ} (hC₂ : 0 < C₂) (hK : 1 ≤ K)
    (hstep : StepStatement C₂ K) : Realization := by
  refine ⟨C₂, 1, hC₂, one_pos, ?_⟩
  intro N W ω ν E B L a h ha _haL hp
  obtain ⟨hN2, hNt, hL, hω, hωs, hν, ⟨Mb, hB⟩, ⟨Me, De, hE⟩, M, D, hfreq⟩ := hp
  obtain ⟨N₀, M', D', hst⟩ := hstep a L h ha hL M D Mb Me De
  refine ⟨M', D', fun ε hε => ?_⟩
  set ε₁ : ℝ := min (ε / 2) (min (a / 4) 1)
  have hε₁ : 0 < ε₁ := lt_min (by linarith) (lt_min (by linarith) one_pos)
  have hε₁ε : ε₁ ≤ ε / 2 := min_le_left _ _
  have hε₁a : ε₁ ≤ a / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hε₁1 : ε₁ ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have hev : ∀ᶠ k in Filter.atTop, N₀ ≤ N k ∧ K ≤ N k ^ (ε / 2) :=
    (hNt.eventually_ge_atTop N₀).and
      (((tendsto_rpow_atTop (by linarith : (0 : ℝ) < ε / 2)).comp hNt).eventually_ge_atTop K)
  refine ((hfreq ε₁ hε₁).and_eventually hev).mono ?_
  rintro k ⟨⟨κ, hκ1, hκε, T, m, J, γ, j, c, u, Q, frame, P, S, H, β, lst, hT, hm, hJ, hframe,
    hP, hS, hdisj, hlst, hlstf, hH, hβ, hbud, hcov⟩, hN₀, hKN⟩
  have hN1 : (1 : ℝ) ≤ N k := le_trans (by norm_num) (hN2 k)
  have hNpos : (0 : ℝ) < N k := lt_of_lt_of_le one_pos hN1
  have hif : IndexFacts (N k) (W k) (ω k) (ν k) (E k) (B k) Mb Me De :=
    ⟨hN2 k, hω k, hωs k, hν k, hB k, fun γ => (hE k γ).1, fun γ i => (hE k γ).2 i⟩
  let pd : PairedData (N k) (W k) (ω k) (ν k) (E k) (B k) L a M D κ T :=
    { m := m, J := J, γ := γ, j := j, c := c, u := u, Q := Q, frame := frame, P := P, S := S,
      H := H, β := β, lst := lst, m_le := hm, J_le := hJ, frame_ok := hframe, P_ok := hP,
      S_ok := hS, S_disj := hdisj, lst_card := hlst, lst_fmt := hlstf, H_ok := hH,
      β_ok := hβ, β_budget := hbud, cover := hcov }
  have hκa : κ ≤ N k ^ (a / 4) := hκε.trans (Real.rpow_le_rpow_of_exponent_le hN1 hε₁a)
  have hT1 : (2 : ℝ) ^ T ≤ N k ^ (h + 1) :=
    hT.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith))
  obtain ⟨C', γ', j', c', u', Q', R', A', F', lst', hC', hdisj', hlst', hrough', hcov'⟩ :=
    hst (N k) (W k) (ω k) (ν k) (E k) (B k) κ T hN₀ hif hκ1 hκa hT1 pd
  have hκ2 : κ ≤ N k ^ (ε / 2) := hκε.trans (Real.rpow_le_rpow_of_exponent_le hN1 hε₁ε)
  have hKκ : K * κ ≤ N k ^ ε := by
    calc K * κ ≤ N k ^ (ε / 2) * N k ^ (ε / 2) :=
          mul_le_mul hKN hκ2 (by linarith) (Real.rpow_nonneg hNpos.le _)
      _ = N k ^ ε := by rw [← Real.rpow_add hNpos]; ring_nf
  have hTε : (2 : ℝ) ^ T ≤ N k ^ (h + ε) :=
    hT.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith))
  exact ⟨K * κ, one_le_mul_of_one_le_of_one_le hK hκ1, hKκ, T, C', γ', j', c', u', Q', R', A', F',
    lst', hTε, hC', hdisj', hlst', hrough', hcov'⟩

end Submission.Obl.k4_matched_pair_representative_realization
