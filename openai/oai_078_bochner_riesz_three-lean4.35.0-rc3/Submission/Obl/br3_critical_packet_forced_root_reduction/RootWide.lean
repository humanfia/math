/-
Adapted from this LOT tree, obligation o139, session x0504, branch x0504,
commit bb4ed41dae14dc461623b104317f3f4c1eecbcc8, file Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/RootWide.lean.
Earlier source attribution, where present, is preserved below.
-/

/-
Adapted from this LOT tree, obligation o111, session x0400, branch x0400
at 681a76dccef51c90264f9c2c0e1edfd7169cc3b9, file Submission/Obl/br3_critical_packet_repayment_chains/RootWide.lean.
The earlier provenance in the source is preserved below.
-/

import Submission.Obl.br3_critical_packet_forced_root_reduction.RootTest
import Submission.Obl.br3_critical_packet_forced_root_reduction.NearIsotropicRoot

/-!
The supremum over actual coefficient-root aperture tests with almost-natural
smaller width. The norm option is excluded from this supremum. The tests
remain stochastic tables, with an arbitrary finite aperture alphabet.
-/

namespace Submission.Obl.br3_critical_packet_forced_root_reduction

open scoped BigOperators



namespace PacketSystem

def rootWideValues (S : PacketSystem) (γ α : ℝ) : Set ℝ :=
  {x | ∃ T : CoefficientRootTest S, T.Valid ∧ T.Wide α ∧ x = T.score γ}

noncomputable def rootWideLevel (S : PacketSystem) (γ α : ℝ) : ℝ :=
  sSup ((PacketSystem.rootWideValues S) γ α)

theorem rootWideValues_nonempty (S : PacketSystem) (γ : ℝ) {α : ℝ}
    (he : 0 < S.ε) (hHP : 0 ≤ S.HP) (hα : 0 ≤ α)
    (hco : ∃ i, S.co i ≠ 0) : ((PacketSystem.rootWideValues S) γ α).Nonempty := by
  obtain ⟨i, hi⟩ := hco
  exact ⟨(CoefficientRootTest.singleton S i).score γ,
    CoefficientRootTest.singleton S i,
    CoefficientRootTest.singleton_valid S he hHP hi,
    CoefficientRootTest.singleton_wide S i hα, rfl⟩

theorem rootWideValues_bddAbove (S : PacketSystem) {γ : ℝ} (α : ℝ)
    (hγ : 0 ≤ γ) (hell : 0 < S.ℓ) : BddAbove ((PacketSystem.rootWideValues S) γ α) := by
  refine ⟨(PacketSystem.rootLevel S) γ, ?_⟩
  rintro x ⟨T, hT, hwide, rfl⟩
  exact CoefficientRootTest.score_le hT hell (rootLevel_bounded S hγ hell)

theorem rootWideLevel_le_rootLevel (S : PacketSystem) {γ : ℝ} (α : ℝ)
    (hγ : 0 ≤ γ) (hell : 0 < S.ℓ) (hne : ((PacketSystem.rootWideValues S) γ α).Nonempty) :
    (PacketSystem.rootWideLevel S) γ α ≤ (PacketSystem.rootLevel S) γ := by
  apply csSup_le hne
  rintro x ⟨T, hT, hwide, rfl⟩
  exact CoefficientRootTest.score_le hT hell (rootLevel_bounded S hγ hell)

/-- The nearly-isotropic score estimate passes to the supremum over all
actual root aperture tests. This is the upper bound used to force a root gap
when a local cap maximum stays above the isotropic value. -/
theorem rootWideLevel_near_isotropic
    {S : PacketSystem} {B : ClassBounds} {γ α N m : ℝ}
    (hB : B.Valid) (hS : S.InClass B) (hγ : 0 ≤ γ) (hα : 0 ≤ α)
    (hN : 0 < N) (hm : 0 < m) (hco : ∃ i, S.co i ≠ 0)
    (hpop : ((Finset.univ.filter (fun i => S.co i ≠ 0)).card : ℝ) ≤ N)
    (hmass : ∀ i, S.co i ≠ 0 → ‖S.co i‖ ^ 2 ≤ m) :
    (PacketSystem.rootWideLevel S) γ α ≤
      (Real.log N + (3 / 2 : ℝ) * Real.log m +
        (S.HP / 2) * S.ℓ + 2 * α * S.ℓ +
          (1 / 2 : ℝ) * Real.log (18 ^ 4 * (B.J : ℝ))) / S.ℓ := by
  classical
  have hell := ℓ_pos_of_inClass hS
  have hHP : 0 ≤ S.HP :=
    (t_pos_of_inClass hB hS).le.trans hS.2.2.2.2.2.2.1
  apply csSup_le (rootWideValues_nonempty S γ hS.1 hHP hα hco)
  rintro x ⟨T, hT, hwide, rfl⟩
  have hrows : ((Finset.univ.filter (fun i => 0 < ∑ j, T.law i j)).card : ℝ) ≤ N := by
    have hsub : Finset.univ.filter (fun i => 0 < ∑ j, T.law i j) ⊆
        Finset.univ.filter (fun i => S.co i ≠ 0) := by
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        CoefficientRootTest.coefficient_ne_zero_of_pos_row hT (Finset.mem_filter.mp hi).2⟩
    have hcard : ((Finset.univ.filter (fun i => 0 < ∑ j, T.law i j)).card : ℝ) ≤
        (Finset.univ.filter (fun i => S.co i ≠ 0)).card := by
      exact_mod_cast Finset.card_le_card hsub
    exact hcard.trans hpop
  have hbound := rootScoreNat_near_isotropic_of_inClass hB hS hγ hα hN hm
    T.law T.frame T.z T.w T.b T.a hT.1 hT.2.1 hrows
    (fun i hi => hmass i (CoefficientRootTest.coefficient_ne_zero_of_pos_row hT hi))
    (fun j => ⟨hwide j, (hT.2.2.1 j).2⟩) hT.2.2.2
  exact div_le_div_of_nonneg_right hbound hell.le

end PacketSystem

end Submission.Obl.br3_critical_packet_forced_root_reduction
