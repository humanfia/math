import Submission.Obl.k4_cap_class_terminal_charts.Charts

namespace Submission.Obl.k4_cap_class_terminal_charts

open MeasureTheory Set

/-- Enlarging the polynomial format bounds preserves a finite Boolean description. -/
theorem PolynomialFormat.mono {n : ℕ} {N : ℝ} {M M' D D' : ℕ}
    {S : Set (Fin n → ℝ)} (h : PolynomialFormat N M D S)
    (hN : 1 ≤ N) (hM : M ≤ M') (hD : D ≤ D') : PolynomialFormat N M' D' S := by
  obtain ⟨m, hm, p, hp, b, hb⟩ := h
  exact ⟨m, hm.trans (pow_le_pow_right₀ hN hM), p, fun i => (hp i).trans hD, b, hb⟩

/-- All geometric and true-mass conditions are monotone in the common slack.
The positivity assumptions are precisely what the finite model supplies. -/
theorem ChartSystem.Valid.slack_mono {W T : ℕ} {s : ChartSystem W T}
    {N κ κ' fL δ : ℝ} {M D : ℕ} {ω : Fin W → ℝ}
    {ν : Fin W → Measure Trajectory} {E : Fin W → Set Incidence} {B : Fin W → ℝ}
    (hs : s.Valid N κ fL δ M D ω ν E B)
    (hN : 0 ≤ N) (hκ : 0 < κ) (hκκ' : κ ≤ κ') (hδ : 0 ≤ δ)
    (hB : ∀ γ, 0 ≤ B γ) : s.Valid N κ' fL δ M D ω ν E B := by
  have hq : (0 : ℝ) < (2 : ℝ) ^ T := by positivity
  refine ⟨hs.1, hs.2.1, ?_, ?_⟩
  · intro b
    obtain ⟨hd, hcenter, hframe, hsmall, hdegree, hcoeff, hA, hF,
      hformat, hfit, hevent, hfloor⟩ := hs.2.2.1 b
    refine ⟨hd, hcenter, hframe,
      hsmall.trans (div_le_div_of_nonneg_right hκκ' hq.le),
      hdegree, hcoeff, hA, hF, hformat, ?_, ?_, ?_⟩
    · intro l hl
      obtain ⟨hi, hx, ht⟩ := hfit l hl
      refine ⟨hi, hx, ?_⟩
      intro t htime
      obtain ⟨hn, hv, hd₁, hd₂⟩ := ht t htime
      exact ⟨hn.trans hκκ',
        hv.trans (mul_le_mul_of_nonneg_right hκκ' hδ),
        hd₁.trans (mul_le_mul_of_nonneg_right hκκ' (hB _)),
        hd₂.trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hκκ' (sq_nonneg _)) hδ)⟩
    · intro p hp
      obtain ⟨hpE, hpA, hpt, hpd⟩ := hevent p hp
      exact ⟨hpE, hpA, hpt,
        (div_le_div_of_nonneg_left (hB _) hκ hκκ').trans hpd⟩
    · apply le_trans (ENNReal.ofReal_le_ofReal ?_) hfloor
      exact div_le_div_of_nonneg_left
        (mul_nonneg (Real.rpow_nonneg hN _) (abs_nonneg _))
        (mul_pos hq hκ) (mul_le_mul_of_nonneg_left hκκ' hq.le)
  · exact le_trans (ENNReal.ofReal_le_ofReal
      ((inv_le_inv₀ (hκ.trans_le hκκ') hκ).mpr hκκ')) hs.2.2.2

/-- One common larger format bound can be used for every component of a system. -/
theorem ChartSystem.Valid.format_mono {W T : ℕ} {s : ChartSystem W T}
    {N κ fL δ : ℝ} {M M' D D' : ℕ} {ω : Fin W → ℝ}
    {ν : Fin W → Measure Trajectory} {E : Fin W → Set Incidence} {B : Fin W → ℝ}
    (hs : s.Valid N κ fL δ M D ω ν E B)
    (hN : 1 ≤ N) (hM : M ≤ M') (hD : D ≤ D') :
    s.Valid N κ fL δ M' D' ω ν E B := by
  have hp : N ^ M ≤ N ^ M' := pow_le_pow_right₀ hN hM
  refine ⟨hs.1.trans hp, hs.2.1, ?_, hs.2.2.2⟩
  intro b
  obtain ⟨hd, hcenter, hframe, hsmall, hdegree, hcoeff, hA, hF,
    hformat, hfit, hevent, hfloor⟩ := hs.2.2.1 b
  refine ⟨hd, hcenter.trans hp, hframe.trans hp, hsmall, hdegree,
    (fun e => (hcoeff e).trans hp), hA, hF,
    (fun i => ⟨(hformat i).1.mono hN hM hD, (hformat i).2.mono hN hM hD⟩),
    ?_, hevent, hfloor⟩
  intro l hl
  obtain ⟨hi, hx, ht⟩ := hfit l hl
  exact ⟨hi.trans hp, fun e => (hx e).trans hp, ht⟩

end Submission.Obl.k4_cap_class_terminal_charts
