-- Adapted from this LOT tree, obligation o139, session x0595, commit 80f43d279b65212ec0426bee00268e9c54e404ad
-- Source: Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Cut/SourceCapExtension.lean
-- Earlier attributions retained; native o110 model unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.SourceAlignment.SourceCaps
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.ComplexCoordinates
import Submission.Lib.BR3PacketCredit.FaithfulTransport

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

namespace PacketSystem

-- The clipping argument adapts this LOT tree, o150, session x0547,
-- revision b97671ab61901163e4e0b733ef68ebdabf9bd2ac,
-- Submission/Obl/br3_critical_packet_forced_root_reduction/Cell/LocalClassical.lean,
-- card_capAtoms_clip_le. This version counts the actual nonzero source
-- coefficients in the accepted packet model and uses precision powers.

/-- Clipping a cap to the actual available root horizon costs at most
twice its excess depth, for every biased retained source population. -/
theorem activeRootCap_clip_le {S : PacketSystem} {γ H δ g : ℝ}
    (hε : 0 < S.ε) (hε1 : S.ε < 1) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hH : 0 ≤ H) (hδ : 0 ≤ δ)
    (hcount : ∀ (U : E2 →ₗᵢ[ℝ] E2) (z w : E2) (b a : ℝ),
      0 ≤ b → b ≤ a → a ≤ H →
      ((activeRootCap S U z w b a).card : ℝ) ≤ (1 / S.ε) ^ (g - apWeight γ b a))
    (U : E2 →ₗᵢ[ℝ] E2) (z w : E2) {b a : ℝ}
    (hb : 0 ≤ b) (hba : b ≤ a) (ha : a ≤ H + δ) :
    ((activeRootCap S U z w b a).card : ℝ) ≤
      (1 / S.ε) ^ (g + 2 * δ - apWeight γ b a) := by
  classical
  let b' := min b H
  let a' := min a H
  have hb' : 0 ≤ b' := le_min hb hH
  have hba' : b' ≤ a' := min_le_min_right H hba
  have ha' : a' ≤ H := min_le_right _ _
  have hB : S.ε ^ b ≤ S.ε ^ b' := Real.rpow_le_rpow_of_exponent_ge hε hε1.le (min_le_left _ _)
  have hA : S.ε ^ a ≤ S.ε ^ a' := Real.rpow_le_rpow_of_exponent_ge hε hε1.le (min_le_left _ _)
  have hsub : activeRootCap S U z w b a ⊆ activeRootCap S U z w b' a' := by
    intro i hi
    have hh := (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh.1,
      ⟨hh.2.1.1.trans hB, hh.2.1.2.trans hA⟩,
      ⟨hh.2.2.1.trans hB, hh.2.2.2.trans hA⟩⟩
  have hbmin : b - δ ≤ b' := le_min (by linarith) (by linarith)
  have hamin : a - δ ≤ a' := le_min (by linarith) (by linarith)
  have hbweight := mul_le_mul_of_nonneg_left hbmin (show 0 ≤ 1 + γ by linarith)
  have haweight := mul_le_mul_of_nonneg_left hamin (show 0 ≤ 1 - γ by linarith)
  have hw : apWeight γ b a - 2 * δ ≤ apWeight γ b' a' := by
    dsimp only [apWeight]
    nlinarith
  have hcard : ((activeRootCap S U z w b a).card : ℝ) ≤ (activeRootCap S U z w b' a').card :=
    by exact_mod_cast Finset.card_le_card hsub
  exact hcard.trans ((hcount U z w b' a' hb' hba' ha').trans
    (Real.rpow_le_rpow_of_exponent_le (one_lt_one_div hε hε1).le (by linarith)))

/-- Exact conversion of active original source caps to complex frames,
including arbitrary reflected real apertures and arbitrary cap centers. -/
theorem activeRootCap_complex_eq (S : PacketSystem) (b a : ℝ) (r z w : ℂ) (hr : ‖r‖ = 1) :
    ((Submission.Lib.BR3PacketCredit.rootCap S.ε (fun i => Cut.planeComplex (S.V i))
      (fun i => Cut.planeComplex (S.X i)) b a r z w).filter (fun i => S.co i ≠ 0)) =
      activeRootCap S (Cut.complexRealFrame r hr) (Cut.planeComplex.symm z)
        (Cut.planeComplex.symm w) b a := by
  classical
  ext i
  simp only [Submission.Lib.BR3PacketCredit.rootCap, activeRootCap, Finset.mem_filter,
    Finset.mem_univ, true_and, Cut.complexRealFrame_rectangle, Cut.planeComplex.apply_symm_apply]
  tauto

end PacketSystem

end Submission.Obl.br3_forced_root_gap_rate_improvement
