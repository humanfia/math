-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/Cut/NominalPrecision.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

/-
Adapted from this LOT tree, obligation o084, session x0308, branch x0308,
commit 4aa12881fed00aaddda58f2018e8681590c62b22, file Submission/Obl/br3_gevrey_unit_population_moment/Packet/NominalPrecision.lean.
The packet model is imported from accepted o110 via aliases.
-/

import Submission.Obl.br3_regular_time_mesh_transfer.Parameters

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

/-- A single precision threshold supplies all numerical guards of the
uniform nominal cut. Positive-power smallness is imported from accepted
o070, with no dependence on systems, amplitudes or finite populations. -/
theorem nominal_precision_threshold (C K τ ξ : ℝ) (hK : 0 ≤ K) (hτ : 0 < τ) (hξ : 0 < ξ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      C ^ 2 * K * ε ^ 2 ≤ 1 ∧ ε ^ ξ ≤ 1 / 2 ∧ 2 ≤ ε ^ (-τ) := by
  have hCK : 0 ≤ C ^ 2 * K := mul_nonneg (sq_nonneg C) hK
  obtain ⟨εC, hεC, hCsmall⟩ := Submission.Obl.br3_regular_time_mesh_transfer.exists_rpow_threshold
    (d := 2) (e := 1 / (C ^ 2 * K + 1)) (by norm_num) (by positivity)
  obtain ⟨εξ, hεξ, hξsmall⟩ := Submission.Obl.br3_regular_time_mesh_transfer.exists_rpow_threshold
    (e := 1 / 2) hξ (by norm_num)
  obtain ⟨ετ, hετ, hτsmall⟩ := Submission.Obl.br3_regular_time_mesh_transfer.exists_rpow_threshold
    (e := 1 / 2) hτ (by norm_num)
  refine ⟨min εC (min εξ ετ), lt_min hεC (lt_min hεξ hετ), ?_⟩
  intro ε he hsmall
  have h1 := hCsmall ε he (hsmall.trans_le (min_le_left _ _))
  have h1' : ε ^ (2 : ℕ) ≤ 1 / (C ^ 2 * K + 1) := by
    simpa only [Real.rpow_ofNat] using h1
  have h2 := hξsmall ε he (hsmall.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have h3 := hτsmall ε he (hsmall.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨?_, h2, ?_⟩
  · calc
      _ ≤ C ^ 2 * K * (1 / (C ^ 2 * K + 1)) := mul_le_mul_of_nonneg_left h1' hCK
      _ = (C ^ 2 * K) / (C ^ 2 * K + 1) := by ring
      _ ≤ 1 := (div_le_one (by positivity)).mpr (by linarith only [hCK])
  · rw [Real.rpow_neg he.le]
    rw [← one_div]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos he τ)).mpr (by linarith only [h3])

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
