-- Adapted from this LOT tree, o016, session x0179, commit f1f3ffc00ce9,
-- Submission/Obl/br3_measurable_oscillatory_of_ren_wang/GeneralJets/PairPhaseJets.lean. Namespace and imports adapted.
import Submission.Obl.br3_packet_preliminary_rate.SmoothPair
import Submission.Obl.br3_restricted_root_packet_bounds.GramDecay.Pair

open Set MeasureTheory
open scoped ContDiff

namespace Submission.Obl.br3_moving_strip_cell_coherence_of_normal_l2.Sampling

open Submission.Obl.br3_restricted_root_packet_bounds.GramDecay.GramPhase
open Submission.Obl.br3_restricted_root_packet_bounds.GramDecay.Pair

/-- All-order gradient-difference bounds for an arbitrary joint jet sequence. -/
theorem norm_iteratedFDeriv_gradDiff_le_sequence
    {ζ : E2 → E2 → E2} (hζ : ContDiff ℝ ∞ (Function.uncurry ζ))
    (P : ℕ → ℝ) (hP : ∀ j q, ‖iteratedFDeriv ℝ j (pDeriv ζ) q‖ ≤ P j)
    {c ρ : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (hρ : ρ ∈ Icc (0 : ℝ) 1)
    (V X X' : E2) (j : ℕ) (z : E2) :
    ‖iteratedFDeriv ℝ j (gradDiff ζ c ρ V X X') z‖ ≤ ‖X - X'‖ * P j := by
  have hPj : 0 ≤ P j := (norm_nonneg (iteratedFDeriv ℝ j (pDeriv ζ) 0)).trans (hP j 0)
  simpa only [abs_of_nonneg hPj] using
    Submission.Obl.br3_packet_preliminary_rate.SmoothPair.norm_gradDiff_jet_le
      hζ P hP hc hρ.1 hρ.2 V X X' j z

/-- Rescaled pair-phase derivatives use only the original partial-Jacobian
jet sequence, with no Gevrey envelope requirement. -/
theorem norm_iteratedFDeriv_pairPhase_le_sequence
    {ζ : E2 → E2 → E2} {Φ : ℝ → E2 → E2 → ℝ}
    (hζ : ContDiff ℝ ∞ (Function.uncurry ζ))
    (P : ℕ → ℝ) (hP : ∀ j q, ‖iteratedFDeriv ℝ j (pDeriv ζ) q‖ ≤ P j)
    {c ρ lam : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (hρ : ρ ∈ Icc (0 : ℝ) 1) (hlam : 0 ≤ lam)
    (hgrad : ∀ c ∈ Icc (0 : ℝ) 1, ∀ x v, HasGradientAt (Φ c x) (ζ v (x-c • v)) v)
    (V X X' : E2) (j : ℕ) (z : E2) :
    ‖iteratedFDeriv ℝ (j+1) (pairPhase Φ lam c ρ V X X') z‖ ≤
      (lam * ρ * ‖X-X'‖) * P j := by
  have hPj : 0 ≤ P j := (norm_nonneg (iteratedFDeriv ℝ j (pDeriv ζ) 0)).trans (hP j 0)
  simpa only [abs_of_nonneg hPj, mul_assoc] using
    Submission.Obl.br3_packet_preliminary_rate.SmoothPair.norm_pairPhase_jet_le
      hζ P hP hgrad hlam hc hρ.1 hρ.2 V X X' j z

end Submission.Obl.br3_moving_strip_cell_coherence_of_normal_l2.Sampling
