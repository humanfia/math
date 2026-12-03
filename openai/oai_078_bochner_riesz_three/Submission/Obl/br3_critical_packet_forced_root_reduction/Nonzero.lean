/-
Adapted from this LOT tree, obligation o139, session x0504, branch x0504,
commit bb4ed41dae14dc461623b104317f3f4c1eecbcc8, file Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Nonzero.lean.
Earlier source attribution, where present, is preserved below.
-/

/-
Adapted from this LOT tree, obligation o111, session x0400, branch x0400
at 681a76dccef51c90264f9c2c0e1edfd7169cc3b9, file Submission/Obl/br3_critical_packet_repayment_chains/Nonzero.lean.
The earlier provenance in the source is preserved below.
-/

import Submission.Obl.br3_critical_packet_forced_root_reduction.Systems

namespace Submission.Obl.br3_critical_packet_forced_root_reduction

open scoped BigOperators

namespace PacketSystem

theorem nonzero_coeff_of_endpointLaw {S : PacketSystem} {k : ℕ}
    {π : Fin S.m → Fin k → ℝ} {D : Fin k → Aperture} (hπ : S.EndpointLaw π D) :
    ∃ i, S.co i ≠ 0 := by
  classical
  by_contra hco
  push Not at hco
  have hin : S.input = 0 := by
    funext v
    simp [input, synth, hco]
  have hm (O : Fin S.m) : S.mass O = 0 := by
    simp [mass, pairing, hin]
  have hsum : (0 : ℝ) < ∑ O, ∑ j, π O j := by rw [hπ.2.1]; norm_num
  obtain ⟨O, _, hO⟩ := (Finset.sum_pos_iff_of_nonneg
    (fun O _ => Finset.sum_nonneg (fun j _ => hπ.1 O j))).mp hsum
  obtain ⟨j, _, hj⟩ := (Finset.sum_pos_iff_of_nonneg (fun j _ => hπ.1 O j)).mp hO
  have hpos := (hπ.2.2 O j hj).2.2
  rw [hm O] at hpos
  exact lt_irrefl _ hpos

end PacketSystem

end Submission.Obl.br3_critical_packet_forced_root_reduction
