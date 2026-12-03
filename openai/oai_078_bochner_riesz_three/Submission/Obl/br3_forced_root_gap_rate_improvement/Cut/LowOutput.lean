-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/Cut/LowOutput.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

/-
Adapted from this LOT tree, obligation o084, session x0308, branch x0308,
commit 162ca00bc3fea4eadfd3db04bc2998dc5f33a53a, file Submission/Obl/br3_gevrey_unit_population_moment/Packet/LowOutput.lean.
The adapter definitions for the legacy model were removed: all data now use
the accepted o110 model directly.
-/

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.Systems
import Submission.Obl.br3_packet_preliminary_rate.Main

/-! Low output masses are uniformly harmless relative to the actual root
bound. The counting and finite entropy bounds are imported from ACCEPTED
o110, rather than reproved. No sign assumption on the root bound is used. -/

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

open scoped BigOperators

namespace PacketSystem

/-- A valid law entirely below the fixed output floor scores at most the
root bound, even when that root bound is negative. The aperture alphabet
has no role in either the threshold or the estimate. -/
theorem low_output_score_le {S : PacketSystem} {B : ClassBounds}
    (hB : B.Valid) (hS : S.InClass B) {γ K : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hroot : S.RootBoundedS γ K)
    (hℓ : (1 / 2 : ℝ) * Real.log (2 * 180 ^ 2 * B.J * B.R ^ 4) ≤ S.ℓ)
    {k : ℕ} {π : Fin S.m → Fin k → ℝ} {D : Fin k → Aperture}
    (hπ : S.EndpointLaw π D)
    (hlow : ∀ O j, 0 < π O j →
      S.mass O ≤ S.ε ^ (4 * B.Hhi + 2) * (∑ i, ‖S.co i‖ ^ 2)) :
    S.scoreNat γ π D ≤ K * S.ℓ := by
  classical
  let T := S
  have hT : T.InClass B := hS
  have hB' := hB
  obtain ⟨O₀, j₀, hpos⟩ : ∃ O j, 0 < π O j := by
    by_contra! h
    have hnonpos : (∑ O, ∑ j, π O j) ≤ 0 :=
      Finset.sum_nonpos fun O _ => Finset.sum_nonpos fun j _ => h O j
    linarith [hπ.2.1]
  have hθ : 0 < S.ε ^ (4 * B.Hhi + 2) := Real.rpow_pos_of_pos hS.1 _
  have hE : 0 < ∑ i, ‖S.co i‖ ^ 2 := by
    have hprod := ((hπ.2.2 O₀ j₀ hpos).2.2).trans_le (hlow O₀ j₀ hpos)
    exact (mul_pos_iff_of_pos_left hθ).mp hprod
  have hbound := Submission.Obl.br3_packet_preliminary_rate.frozenScore_le_of_mass_bound
    π hπ.1 hπ.2.1 S.mass (fun j => apWeight γ (D j).b (D j).a) S.ℓ
    (Submission.Obl.br3_packet_preliminary_rate.PacketSystem.ell_pos hT).le
    (B := S.ε ^ (4 * B.Hhi + 2) * (∑ i, ‖S.co i‖ ^ 2))
    (W := S.HP - S.t) (mul_pos hθ hE)
    (fun O j hp => ⟨(hπ.2.2 O j hp).2.2, hlow O j hp⟩) ?_
  · rw [Fintype.card_fin] at hbound
    have hlow' := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.low_condition
      hB' hT O₀.pos hE hroot.2 hℓ
    exact hbound.trans hlow'
  · intro O j hp
    obtain ⟨hb, hba, ha⟩ := (hπ.2.2 O j hp).1
    have hw := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.apWeight_le
      hγ hγ1 hb hba
    change apWeight γ (D j).b (D j).a ≤ S.HP - S.t
    exact hw.trans (by linarith)

/-- The low-output estimate holds uniformly before all packet systems,
root bounds, populations, aperture alphabets and endpoint laws. -/
theorem uniform_low_output_score (B : ClassBounds) (hB : B.Valid) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ S : PacketSystem, S.InClass B → S.ε < ε₀ →
    ∀ γ K : ℝ, 0 ≤ γ → γ ≤ 1 → S.RootBoundedS γ K →
    ∀ (k : ℕ) (π : Fin S.m → Fin k → ℝ) (D : Fin k → Aperture), S.EndpointLaw π D →
    (∀ O j, 0 < π O j →
      S.mass O ≤ S.ε ^ (4 * B.Hhi + 2) * (∑ i, ‖S.co i‖ ^ 2)) →
    S.scoreNat γ π D ≤ K * S.ℓ := by
  let L := (1 / 2 : ℝ) * Real.log (2 * 180 ^ 2 * B.J * B.R ^ 4)
  refine ⟨Real.exp (-L), Real.exp_pos _, ?_⟩
  intro S hS he γ K hγ hγ1 hroot k π D hπ hlow
  have hlog : Real.log S.ε < -L := by
    rw [← Real.log_exp (-L)]
    exact Real.log_lt_log hS.1 he
  have heq := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.log_eps_eq
    (hS)
  change Real.log S.ε = -S.ℓ at heq
  rw [heq] at hlog
  exact low_output_score_le hB hS hγ hγ1 hroot (by dsimp [L] at hlog; linarith) hπ hlow

end PacketSystem

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
