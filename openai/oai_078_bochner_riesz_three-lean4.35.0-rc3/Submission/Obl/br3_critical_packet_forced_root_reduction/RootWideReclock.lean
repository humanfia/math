/-
Adapted from this LOT tree, obligation o139, session x0504, branch x0504,
commit bb4ed41dae14dc461623b104317f3f4c1eecbcc8, file Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/RootWideReclock.lean.
Earlier source attribution, where present, is preserved below.
-/

/-
Adapted from this LOT tree, obligation o111, session x0400, branch x0400
at 681a76dccef51c90264f9c2c0e1edfd7169cc3b9, file Submission/Obl/br3_critical_packet_repayment_chains/RootWideReclock.lean.
The earlier provenance in the source is preserved below.
-/

import Submission.Obl.br3_critical_packet_forced_root_reduction.RootWide
import Submission.Obl.br3_critical_packet_forced_root_reduction.RootTestReclock
import Submission.Obl.br3_critical_packet_forced_root_reduction.CanonicalReclock

/-! Normalization of actual wide-root suprema and uniform forced-root gaps. -/

namespace Submission.Obl.br3_critical_packet_forced_root_reduction

open scoped BigOperators



namespace PacketSystem

theorem rootWideValues_nonempty_reclock {S : PacketSystem} {γ α d : ℝ}
    (he : 0 < S.ε) (hd : 0 < d) (hne : ((PacketSystem.rootWideValues S) γ α).Nonempty) :
    ((PacketSystem.rootWideValues ((PacketSystem.reclock S) d)) γ (α / d)).Nonempty := by
  obtain ⟨x, T, hT, hw, rfl⟩ := hne
  exact ⟨(T.reclock d).score γ, T.reclock d,
    CoefficientRootTest.valid_reclock hT he hd,
    CoefficientRootTest.wide_reclock hw he hd, rfl⟩

theorem div_le_rootWideLevel_reclock {S : PacketSystem} {γ α d : ℝ}
    (he : 0 < S.ε) (hd : 0 < d) (hγ : 0 ≤ γ) (hell : 0 < S.ℓ)
    (hne : ((PacketSystem.rootWideValues S) γ α).Nonempty) :
    (PacketSystem.rootWideLevel S) γ α / d ≤ (PacketSystem.rootWideLevel ((PacketSystem.reclock S) d)) γ (α / d) := by
  have hell' : 0 < ((PacketSystem.reclock S) d).ℓ := by
    rw [ℓ_reclock S he]
    exact mul_pos hd hell
  apply (div_le_iff₀ hd).mpr
  apply csSup_le hne
  rintro x ⟨T, hT, hw, rfl⟩
  have hle : (T.reclock d).score γ ≤ (PacketSystem.rootWideLevel ((PacketSystem.reclock S) d)) γ (α / d) :=
    le_csSup (rootWideValues_bddAbove ((PacketSystem.reclock S) d) (α / d) hγ hell')
      (show (T.reclock d).score γ ∈ (PacketSystem.rootWideValues ((PacketSystem.reclock S) d)) γ (α / d) from
        ⟨T.reclock d, CoefficientRootTest.valid_reclock hT he hd,
          CoefficientRootTest.wide_reclock hw he hd, rfl⟩)
  rw [CoefficientRootTest.score_reclock T γ he hd.ne'] at hle
  exact (div_le_iff₀ hd).mp hle

theorem rootWideLevel_reclock {S : PacketSystem} {γ α d : ℝ}
    (he : 0 < S.ε) (hd : 0 < d) (hγ : 0 ≤ γ) (hell : 0 < S.ℓ)
    (hne : ((PacketSystem.rootWideValues S) γ α).Nonempty) :
    (PacketSystem.rootWideLevel ((PacketSystem.reclock S) d)) γ (α / d) = (PacketSystem.rootWideLevel S) γ α / d := by
  have hell' : 0 < ((PacketSystem.reclock S) d).ℓ := by
    rw [ℓ_reclock S he]
    exact mul_pos hd hell
  have hne' := rootWideValues_nonempty_reclock he hd hne
  apply le_antisymm
  · have hback := div_le_rootWideLevel_reclock
      (Real.rpow_pos_of_pos he d) (inv_pos.mpr hd) hγ hell' hne'
    rw [reclock_inverse S he hd.ne'] at hback
    have ha : α / d / d⁻¹ = α := by field_simp
    rw [ha, div_inv_eq_mul] at hback
    exact (le_div_iff₀ hd).mpr hback
  · exact div_le_rootWideLevel_reclock he hd hγ hell hne

theorem root_gap_reclock {S : PacketSystem} {γ α d : ℝ}
    (he : 0 < S.ε) (hd : 0 < d) (hγ : 0 ≤ γ) (hell : 0 < S.ℓ)
    (hne : ((PacketSystem.rootWideValues S) γ α).Nonempty) :
    (PacketSystem.rootLevel ((PacketSystem.reclock S) d)) γ - (PacketSystem.rootWideLevel ((PacketSystem.reclock S) d)) γ (α / d) =
      ((PacketSystem.rootLevel S) γ - (PacketSystem.rootWideLevel S) γ α) / d := by
  rw [rootLevel_reclock S he hd hγ hell, rootWideLevel_reclock he hd hγ hell hne]
  ring

theorem rootWideLevel_mono (S : PacketSystem) {γ α α' : ℝ}
    (ha : α ≤ α') (hγ : 0 ≤ γ) (hell : 0 < S.ℓ)
    (hne : ((PacketSystem.rootWideValues S) γ α).Nonempty) :
    (PacketSystem.rootWideLevel S) γ α ≤ (PacketSystem.rootWideLevel S) γ α' := by
  apply csSup_le hne
  rintro x ⟨T, hT, hw, rfl⟩
  have hw' : T.Wide α' := by
    intro j
    have hj := hw j
    linarith
  exact le_csSup (rootWideValues_bddAbove S α' hγ hell) ⟨T, hT, hw', rfl⟩

/-- Durations may vary within an array. A common upper bound `D` yields
one fixed normalized width window and gap, independently of that duration. -/
theorem root_gap_reclock_uniform {S : PacketSystem} {γ α κ d D : ℝ}
    (he : 0 < S.ε) (hd : 0 < d) (hD : d ≤ D)
    (hγ : 0 ≤ γ) (hell : 0 < S.ℓ) (hHP : 0 ≤ S.HP)
    (hα : 0 ≤ α) (hκ : 0 ≤ κ) (hco : ∃ i, S.co i ≠ 0)
    (hgap : κ ≤ (PacketSystem.rootLevel S) γ - (PacketSystem.rootWideLevel S) γ α) :
    κ / D ≤ (PacketSystem.rootLevel ((PacketSystem.reclock S) d)) γ - (PacketSystem.rootWideLevel ((PacketSystem.reclock S) d)) γ (α / D) := by
  have hDpos : 0 < D := hd.trans_le hD
  have hell' : 0 < ((PacketSystem.reclock S) d).ℓ := by
    rw [ℓ_reclock S he]
    exact mul_pos hd hell
  have hHP' : 0 ≤ ((PacketSystem.reclock S) d).HP := by
    rw [HP_reclock S he]
    exact div_nonneg hHP hd.le
  have hne := rootWideValues_nonempty S γ he hHP hα hco
  have hnesmall := rootWideValues_nonempty ((PacketSystem.reclock S) d) γ
    (Real.rpow_pos_of_pos he d) hHP' (div_nonneg hα hDpos.le) hco
  have hwindow : α / D ≤ α / d := div_le_div_of_nonneg_left hα hd hD
  have hmono := rootWideLevel_mono ((PacketSystem.reclock S) d) hwindow hγ hell' hnesmall
  have hg : κ / d ≤
      (PacketSystem.rootLevel ((PacketSystem.reclock S) d)) γ - (PacketSystem.rootWideLevel ((PacketSystem.reclock S) d)) γ (α / d) := by
    rw [root_gap_reclock he hd hγ hell hne]
    exact div_le_div_of_nonneg_right hgap hd.le
  have hk : κ / D ≤ κ / d := div_le_div_of_nonneg_left hκ hd hD
  exact hk.trans (hg.trans (by linarith))

end PacketSystem

end Submission.Obl.br3_critical_packet_forced_root_reduction
