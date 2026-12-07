-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/Cut/RelativeCutError.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

/-
Adapted from this LOT tree, obligation o084, session x0308, branch x0308,
commit 162ca00bc3fea4eadfd3db04bc2998dc5f33a53a, file Submission/Obl/br3_gevrey_unit_population_moment/Packet/RelativeCutError.lean.
Earlier source attributions are preserved below; the packet model is imported
from accepted o110 through aliases, without copying its structures.
-/

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.InputEnergy

/-! Quantitative passage from the actual decomposition bounds to relative
errors above a fixed output floor. The same lemma handles every later
subset tail without changing the decomposition family. -/

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

/-- Power decay beats a fixed output floor using only the actual localized
input energy. This applies both to the approximation (Lambda=local
frequency) and the universal subset tails (Lambda=transport cutoff). -/
theorem relative_error_of_power_bound
    {ε Λ h P A ξ C K N E : ℝ} {z y : ℂ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hΛ : ε ^ (-h) ≤ Λ) (hP : 0 ≤ P)
    (hpower : A / 2 + ξ + 1 ≤ h * P)
    (hC : 0 ≤ C) (_hK : 0 ≤ K) (hN : 0 ≤ N) (hE : 0 ≤ E)
    (henergy : N ^ 2 ≤ K * E) (hfloor : ε ^ A * E ≤ ‖y‖ ^ 2)
    (herror : ‖z‖ ≤ C * Λ ^ (-P) * N)
    (hsmall : C ^ 2 * K * ε ^ 2 ≤ 1) : ‖z‖ ≤ ε ^ ξ * ‖y‖ := by
  have hdecay : Λ ^ (-P) ≤ ε ^ (A / 2 + ξ + 1) := by
    have hh := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hε (-h)) hΛ
      (neg_nonpos.mpr hP)
    have heq : (ε ^ (-h)) ^ (-P) = ε ^ (h * P) := by
      rw [← Real.rpow_mul hε.le]
      congr 1
      ring
    rw [heq] at hh
    exact hh.trans (Real.rpow_le_rpow_of_exponent_ge hε hε1 hpower)
  have hb : ‖z‖ ≤ C * ε ^ (A / 2 + ξ + 1) * N := by
    exact herror.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hdecay hC) hN)
  have hproduct : ε ^ (A / 2 + ξ + 1) = ε ^ (A / 2) * ε ^ ξ * ε := by
    rw [Real.rpow_add hε, Real.rpow_add hε, Real.rpow_one]
  have hhalf : (ε ^ (A / 2)) ^ 2 = ε ^ A := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le]
    congr 1
    ring
  have hpow : (ε ^ (A / 2 + ξ + 1)) ^ 2 = ε ^ A * (ε ^ ξ) ^ 2 * ε ^ 2 := by
    rw [hproduct, mul_pow, mul_pow, hhalf]
  have hzsq : ‖z‖ ^ 2 ≤ (ε ^ ξ * ‖y‖) ^ 2 := by
    calc
      _ ≤ (C * ε ^ (A / 2 + ξ + 1) * N) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg z) hb 2
      _ = C ^ 2 * (ε ^ A * (ε ^ ξ) ^ 2 * ε ^ 2) * N ^ 2 := by
        rw [mul_pow, mul_pow, hpow]
      _ ≤ C ^ 2 * (ε ^ A * (ε ^ ξ) ^ 2 * ε ^ 2) * (K * E) :=
        mul_le_mul_of_nonneg_left henergy (by positivity)
      _ = (C ^ 2 * K * ε ^ 2) * ((ε ^ ξ) ^ 2 * (ε ^ A * E)) := by ring
      _ ≤ 1 * ((ε ^ ξ) ^ 2 * (ε ^ A * E)) :=
        mul_le_mul_of_nonneg_right hsmall (by positivity)
      _ ≤ (ε ^ ξ) ^ 2 * ‖y‖ ^ 2 := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_left hfloor (sq_nonneg (ε ^ ξ))
      _ = _ := by ring
  have hright : 0 ≤ ε ^ ξ * ‖y‖ := mul_nonneg (Real.rpow_pos_of_pos hε ξ).le (norm_nonneg y)
  nlinarith [norm_nonneg z]

/-- The precision threshold precedes both complex amplitudes, every input
energy and every later frequency/cutoff. The floor exponent and decay
power are fixed first; no adjustment of the finite family occurs here. -/
theorem exists_relative_power_threshold (C K : ℝ) (hC : 0 ≤ C) (hK : 0 ≤ K) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < min ε₀ 1 →
    ∀ Λ h P A ξ N E : ℝ, ∀ z y : ℂ,
    ε ^ (-h) ≤ Λ → 0 ≤ P → A / 2 + ξ + 1 ≤ h * P →
    0 ≤ N → 0 ≤ E → N ^ 2 ≤ K * E → ε ^ A * E ≤ ‖y‖ ^ 2 →
    ‖z‖ ≤ C * Λ ^ (-P) * N → ‖z‖ ≤ ε ^ ξ * ‖y‖ := by
  have hCK : 0 ≤ C ^ 2 * K := mul_nonneg (sq_nonneg C) hK
  refine ⟨1 / (C ^ 2 * K + 1), by positivity, ?_⟩
  intro ε hε he Λ h P A ξ N E z y hΛ hP hpower hN hE henergy hfloor herror
  have he0 : ε < 1 / (C ^ 2 * K + 1) := he.trans_le (min_le_left _ _)
  have he1 : ε ≤ 1 := (he.trans_le (min_le_right _ _)).le
  have hprod : ε * (C ^ 2 * K + 1) < 1 := (lt_div_iff₀ (by positivity)).mp he0
  have hεsq : ε ^ 2 ≤ ε := by nlinarith
  have hsmall : C ^ 2 * K * ε ^ 2 ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_left hεsq hCK
    nlinarith
  exact relative_error_of_power_bound hε he1 hΛ hP hpower hC hK hN hE henergy hfloor
    herror hsmall

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
