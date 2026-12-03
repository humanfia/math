-- Adapted from this LOT tree, obligation o139, session x0595, commit 62cabbdd9b2df2f99bae2d7e1cbc25cb18166936
-- Source: Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Cut/CapClassTransport.lean
-- Earlier attributions retained; native o110 model unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.CapClassNorm

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open scoped BigOperators
open Submission.Obl.br3_packet_preliminary_rate

namespace PacketSystem

/-- Complete physical cap-class transport below a fixed uncertainty
margin, without any output floor or supplied norm/root certificate. The
source bin and literal cap counts are the only class data. All precision
choices precede the packet system, populations and current endpoint law. -/
theorem exists_cap_class_transport_bound
    (htransport : Submission.Lib.BR3PacketCredit.PositiveTransport)
    (B : ClassBounds) (hB : B.Valid) {γ η μ : ℝ}
    (hγ : 0 < γ) (hγ1 : γ < 1) (hη : 0 < η) (hμ : 0 < μ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ S : PacketSystem, S.InClass B → S.ε < ε₀ →
      ∀ m₀ g : ℝ, 0 < m₀ →
      (∀ i, S.co i ≠ 0 → ‖S.co i‖ ^ 2 ≤ m₀) →
      (∀ b a : ℝ, 0 ≤ b → b ≤ a → a ≤ S.HP / 2 →
        ∀ (U : E2 →ₗᵢ[ℝ] E2) (z w : E2),
          ((activeRootCap S U z w b a).card : ℝ) ≤
            (1 / S.ε) ^ (g - apWeight γ b a)) →
      ∀ (k : ℕ) (p : Fin S.m → Fin k → ℝ) (D : Fin k → Aperture),
        S.EndpointLaw p D →
        (∀ O j, 0 < p O j → (D j).a + S.t + μ ≤ S.HP / 2) →
        S.scoreNat γ p D ≤ capClassValueNat S m₀ g +
          (γ * S.t / 2) * S.ℓ + η * S.ℓ := by
  classical
  obtain ⟨εP, hεP, hphysical⟩ := exists_floor_free_fine_transport_bound
    htransport B hB hγ hγ1 (show 0 < η / 2 by positivity) hμ
  let C := (1 / 2 : ℝ) * Real.log (((2 * ⌈B.R⌉₊ + 1) ^ 4 : ℕ) : ℝ)
  have hC : 0 ≤ C := mul_nonneg (by norm_num) (Real.log_natCast_nonneg _)
  obtain ⟨εL, hεL, hlog⟩ := Submission.Lib.BR3Transport.exists_precision_threshold
    (C := C) (show 0 < η / 2 by positivity)
  refine ⟨min εP εL, lt_min hεP hεL, ?_⟩
  intro S hS hε m₀ g hm₀ hsource hcounts k p D hp hmargin
  have hs := hphysical S hS (hε.trans_le (min_le_left _ _)) m₀ g hm₀ hsource hcounts
    k p D hp hmargin
  have hell := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.ell_pos hS
  have hcost : C ≤ (η / 2) * S.ℓ := by
    have hh := (hlog S.ε hS.1 (lt_min (hε.trans_le (min_le_right _ _)) hS.2.1)).le
    exact (div_le_iff₀ hell).mp hh
  have hpositive : 0 < ∑ O, ∑ j, p O j := by rw [hp.2.1]; norm_num
  obtain ⟨O₀, -, hO₀⟩ := (Finset.sum_pos_iff_of_nonneg
    (fun O _ => Finset.sum_nonneg fun j _ => hp.1 O j)).mp hpositive
  obtain ⟨j₀, -, hj₀⟩ := (Finset.sum_pos_iff_of_nonneg (fun j _ => hp.1 O₀ j)).mp hO₀
  have hE := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.energy_pos_of_mass_pos
    (hp.2.2 O₀ j₀ hj₀).2.2
  have hnorm := cap_class_norm_le hB hS hm₀ hE hsource hcounts
  have hmax : max ((3 / 2 : ℝ) * Real.log (∑ i, ‖S.co i‖ ^ 2)) (capClassValueNat S m₀ g) ≤
      capClassValueNat S m₀ g + C := max_le hnorm (by linarith)
  nlinarith

end PacketSystem

end Submission.Obl.br3_forced_root_gap_rate_improvement
