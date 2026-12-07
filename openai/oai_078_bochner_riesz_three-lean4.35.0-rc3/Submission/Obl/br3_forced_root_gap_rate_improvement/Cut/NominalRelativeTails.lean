-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/Cut/NominalRelativeTails.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

/-
Adapted from this LOT tree, obligation o084, session x0308, branch x0308,
commit 4aa12881fed00aaddda58f2018e8681590c62b22, file Submission/Obl/br3_gevrey_unit_population_moment/Packet/NominalRelativeTails.lean.
The packet model is imported from accepted o110 via aliases.
-/

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.NominalCutFactory
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.RelativeCutError

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

open scoped BigOperators

noncomputable def nominalRootFarInput (S : PacketSystem) (r bstar Cr : ℝ) (V X : E2)
    (R : NominalRootData) (s : ℝ) (O : Fin S.m) (F : Finset (Fin R.n)) (T : ℝ) : E2 → ℂ := by
  classical
  exact fun v => ∑ i ∈ F.filter (fun i => T * ((S.ε ^ r * S.ε ^ bstar) * s) ≤
      ‖S.Y O - (X + (S.ε ^ r * S.ε ^ bstar) • R.X i) -
        (S.c O - Cr) • localVelocity (S.ε ^ bstar) V (R.V i)‖),
    R.co i * timeAtom S.lam Cr (S.ε ^ bstar * s) S.Φ
      (localVelocity (S.ε ^ bstar) V (R.V i))
      (X + (S.ε ^ r * S.ε ^ bstar) • R.X i) (R.η i) v

/-- Every subset tail of the SAME returned cut family is a relative
amplitude error above the original output floor. The tail order/cutoff
are chosen later; neither the family nor its canonical coefficients change. -/
theorem relative_nominal_root_tail {S : PacketSystem} (r bstar Cr : ℝ) (V X : E2)
    (R : NominalRootData) (s N : ℝ) (H : ℕ → ℝ)
    (htail : HasNominalRootTails S r bstar Cr V X R s N H)
    (O : Fin S.m) (F : Finset (Fin R.n)) (T : ℝ) (hT : 2 ≤ T) (k : ℕ)
    (h ξ floorPower Kenergy Etotal : ℝ)
    (he : 0 < S.ε) (he1 : S.ε ≤ 1) (hΛ : S.ε ^ (-h) ≤ T)
    (hpower : floorPower / 2 + ξ + 1 ≤ h * ((k : ℝ) + 1))
    (hH : 0 ≤ H k) (hK : 0 ≤ Kenergy) (hN : 0 ≤ N) (hE : 0 ≤ Etotal)
    (henergy : N ^ 2 ≤ Kenergy * Etotal)
    (hfloor : S.ε ^ floorPower * Etotal ≤ S.mass O)
    (hsmall : (H k) ^ 2 * Kenergy * S.ε ^ 2 ≤ 1) :
    ‖S.pairing O (nominalRootFarInput S r bstar Cr V X R s O F T)‖ ≤
      S.ε ^ ξ * ‖S.pairing O S.input‖ :=
  relative_error_of_power_bound he he1 hΛ (by positivity) hpower hH hK hN hE henergy hfloor
    (htail O F T hT k) hsmall

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
