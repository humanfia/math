/-
Adapted from this LOT tree, obligation o139, session x0504, branch x0504,
commit bb4ed41dae14dc461623b104317f3f4c1eecbcc8, file Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/RootGap.lean.
Earlier source attribution, where present, is preserved below.
-/

/-
Adapted from this LOT tree, obligation o111, session x0400, branch x0400
at 681a76dccef51c90264f9c2c0e1edfd7169cc3b9, file Submission/Obl/br3_critical_packet_repayment_chains/RootGap.lean.
The earlier provenance in the source is preserved below.
-/

import Submission.Obl.br3_critical_packet_forced_root_reduction.RootWide

/-!
The quantitative root gap in the forced-root alternative. The cap-maximum
excess and the local root comparison are evaluated at the actual least
coefficient certificate. The wide-root upper bound is derived from the
physical separation in `InClass`, rather than supplied as a hypothesis.
-/

namespace Submission.Obl.br3_critical_packet_forced_root_reduction

open scoped BigOperators

theorem root_gap_of_cap_excess
    {S : PacketSystem} {B : ClassBounds} {γ α N m g δ ζ : ℝ}
    (hB : B.Valid) (hS : S.InClass B) (hγ : 0 ≤ γ) (hα : 0 ≤ α)
    (hN : 0 < N) (hm : 0 < m) (hco : ∃ i, S.co i ≠ 0)
    (hpop : ((Finset.univ.filter (fun i => S.co i ≠ 0)).card : ℝ) ≤ N)
    (hmass : ∀ i, S.co i ≠ 0 → ‖S.co i‖ ^ 2 ≤ m)
    (hroot : Real.log N + (3 / 2 : ℝ) * Real.log m + (S.ℓ / 2) * g ≤
      (PacketSystem.rootLevel S) γ * S.ℓ + δ * S.ℓ)
    (hexcess : S.HP + ζ ≤ g)
    (hαsmall : α ≤ ζ / 16) (hδsmall : δ ≤ ζ / 16)
    (hconstant : Real.log (18 ^ 4 * (B.J : ℝ)) / S.ℓ ≤ ζ / 8) :
    ζ / 4 ≤ (PacketSystem.rootLevel S) γ - (PacketSystem.rootWideLevel S) γ α := by
  have hell := PacketSystem.ℓ_pos_of_inClass hS
  have hwide := (le_div_iff₀ hell).mp
    (PacketSystem.rootWideLevel_near_isotropic hB hS hγ hα hN hm hco hpop hmass)
  have hexcess' := mul_le_mul_of_nonneg_right hexcess hell.le
  have hα' := mul_le_mul_of_nonneg_right hαsmall hell.le
  have hδ' := mul_le_mul_of_nonneg_right hδsmall hell.le
  have hc := (div_le_iff₀ hell).mp hconstant
  apply (mul_le_mul_iff_right₀ hell).mp
  nlinarith

/-- For one fixed analytic class and cap-excess size, one precision
threshold suffices for every system, coefficient mass bin and root test.
The class may change in a later outer saturation row. -/
theorem exists_root_gap_precision (B : ClassBounds) (hB : B.Valid)
    (ζ : ℝ) (hζ : 0 < ζ) :
    ∃ e0 : ℝ, 0 < e0 ∧
      ∀ (S : PacketSystem) (γ α N m g δ : ℝ), S.InClass B → S.ε < e0 →
        0 ≤ γ → 0 ≤ α → α ≤ ζ / 16 → δ ≤ ζ / 16 → 0 < N → 0 < m →
        (∃ i, S.co i ≠ 0) →
        ((Finset.univ.filter (fun i => S.co i ≠ 0)).card : ℝ) ≤ N →
        (∀ i, S.co i ≠ 0 → ‖S.co i‖ ^ 2 ≤ m) →
        Real.log N + (3 / 2 : ℝ) * Real.log m + (S.ℓ / 2) * g ≤
          (PacketSystem.rootLevel S) γ * S.ℓ + δ * S.ℓ →
        S.HP + ζ ≤ g → ζ / 4 ≤ (PacketSystem.rootLevel S) γ - (PacketSystem.rootWideLevel S) γ α := by
  obtain ⟨e0, he0, hprecision⟩ :=
    Submission.Lib.BR3Transport.exists_precision_threshold
      (C := Real.log (18 ^ 4 * (B.J : ℝ))) (κ := ζ / 8) (by positivity)
  refine ⟨e0, he0, ?_⟩
  intro S γ α N m g δ hS he hγ hα hαsmall hδsmall hN hm hco hpop hmass hroot hexcess
  have hconstant : Real.log (18 ^ 4 * (B.J : ℝ)) / S.ℓ < ζ / 8 :=
    hprecision S.ε hS.1 (lt_min he hS.2.1)
  exact root_gap_of_cap_excess hB hS hγ hα hN hm hco hpop hmass hroot hexcess
    hαsmall hδsmall hconstant.le

end Submission.Obl.br3_critical_packet_forced_root_reduction
