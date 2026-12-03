import Submission.Obl.k4_subcritical_endpoint_native_pairing.Interface

namespace Submission.Obl.k4_subcritical_endpoint_native_pairing.Data

open MeasureTheory Set

variable {α : Type} [MeasurableSpace α] {cfg : Data α}

/-- Enlarging the final tolerance preserves the same endpoint domains, original
floors, paired indices and retained law. -/
theorem pairedAt_mono {k : ℕ} {M RE s₀ ε ε' : ℝ} (hN : 1 ≤ cfg.N k)
    (hε : ε ≤ ε') (h : cfg.PairedAt k M RE s₀ ε) : cfg.PairedAt k M RE s₀ ε' := by
  have hN0 : 0 < cfg.N k := zero_lt_one.trans_le hN
  have hpow := Real.rpow_le_rpow_of_exponent_le hN hε
  have hpow0 : 0 < cfg.N k ^ ε := Real.rpow_pos_of_pos hN0 _
  have hmasspow := Real.rpow_le_rpow_of_exponent_le hN (neg_le_neg hε)
  dsimp only [PairedAt] at h ⊢
  obtain ⟨σ, nH, AH, qH, hH, paired, hσ, hmass, hlevels, hcover⟩ := h
  refine ⟨σ, nH, AH, qH, hH, paired, hσ,
    (ENNReal.ofReal_le_ofReal hmasspow).trans hmass, ?_, hcover⟩
  intro r
  rcases hlevels r with ⟨hmeas, hdisj, hlabels, hcomparison, hcount⟩
  refine ⟨hmeas, hdisj, ?_, ?_, fun h j => (hcount h j).trans hpow⟩
  · intro i
    rcases hlabels i with ⟨hbins, hcoeff, hnorm, hfit, hfloor⟩
    refine ⟨hbins, hcoeff, ?_, ?_, ?_⟩
    · intro t ht p hp q hq
      exact (hnorm t ht p hp q hq).trans hpow
    · intro l hl t ht
      exact (hfit l hl t ht).trans (mul_le_mul_of_nonneg_right hpow (by positivity))
    · apply le_trans ?_ hfloor
      apply mul_le_mul' ?_ le_rfl
      apply ENNReal.ofReal_le_ofReal
      exact div_le_div_of_nonneg_left (by positivity) hpow0 hpow
  · intro i j hij t ht p hp q hq
    exact (hcomparison i j hij t ht p hp q hq).trans
      (mul_le_mul_of_nonneg_right hpow (by positivity))

end Submission.Obl.k4_subcritical_endpoint_native_pairing.Data
