/-
Adapted from this LOT tree, o005, session x0114, commit 00d0a13c298df97ae07d05c68ae0ed41bcc29f15.
Source: Submission/Obl/br3_ren_wang/RepreparePowers.lean.
Only the owned module and namespace prefix changes. Existing provenance is retained below.
-/
-- Reused from this obligation o005, peer x0093, commit4a255645.
-- Existing source attributions are retained below.
import Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.ReverseLayerBounds

namespace Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.RegularDualGain

/-- Point and row retention in the selected dual configuration leave
the advertised fraction of the ORIGINAL incidence mass. -/
theorem retained_mass_fraction {ρ δ a χ β A E M W μ Z : ℝ}
    (hρ : 0 < ρ) (hρδ : ρ ≤ δ) (ha : 0 ≤ a) (hχ : 0 ≤ χ)
    (hA : 0 < A) (hE : 0 ≤ E) (hM : 0 ≤ M) (hW : 0 ≤ W) (hμ : 0 ≤ μ)
    (hraw : δ ^ a * E ≤ (4 * A) * M * W)
    (hpoints : δ ^ χ * W ≤ Z) (hrows : δ ^ χ * M ≤ μ)
    (hcoefficient : (4 * A) * ρ ^ β ≤ ρ ^ (a + 2 * χ)) :
    ρ ^ β * E ≤ μ * Z := by
  have hδ : 0 < δ := hρ.trans_le hρδ
  have hpower : δ ^ (a + 2 * χ) = δ ^ a * (δ ^ χ * δ ^ χ) := by
    rw [← Real.rpow_add hδ, ← Real.rpow_add hδ]
    congr 1
    ring
  have hmul : (4 * A) * (ρ ^ β * E) ≤ (4 * A) * (μ * Z) := by
    calc
      _ = ((4 * A) * ρ ^ β) * E := by ring
      _ ≤ ρ ^ (a + 2 * χ) * E := mul_le_mul_of_nonneg_right hcoefficient hE
      _ ≤ δ ^ (a + 2 * χ) * E := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hρ.le hρδ (by linarith)) hE
      _ = (δ ^ χ * δ ^ χ) * (δ ^ a * E) := by rw [hpower]; ring
      _ ≤ (δ ^ χ * δ ^ χ) * ((4 * A) * M * W) :=
        mul_le_mul_of_nonneg_left hraw (by positivity)
      _ = (4 * A) * ((δ ^ χ * M) * (δ ^ χ * W)) := by ring
      _ ≤ (4 * A) * (μ * Z) := mul_le_mul_of_nonneg_left
        (mul_le_mul hrows hpoints (by positivity) hμ) (by positivity)
  exact le_of_mul_le_mul_left hmul (by positivity : 0 < 4 * A)

/-- Pay the fixed factor two in the heavy-row selector and the final
primal regularization entirely from the original precision reserve. -/
theorem retention_power_le {ρ δ χ β v : ℝ}
    (hρ : 0 < ρ) (hρδ : ρ ≤ δ) (hχ : 0 ≤ χ)
    (hcoefficient : 2 * ρ ^ v ≤ ρ ^ (χ + β)) :
    ρ ^ v ≤ δ ^ χ * (ρ ^ β / 2) := by
  have hh : ρ ^ (χ + β) ≤ δ ^ χ * ρ ^ β := by
    rw [Real.rpow_add hρ]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hρ.le hρδ hχ) (by positivity)
  have hbound := hcoefficient.trans hh
  linarith only [hbound]

end Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.RegularDualGain
