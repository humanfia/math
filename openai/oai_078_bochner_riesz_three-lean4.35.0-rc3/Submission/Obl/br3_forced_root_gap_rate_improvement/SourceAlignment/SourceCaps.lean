-- Adapted from this LOT tree, obligation o139, session x0595, commit 2109f78b175cba8dbe72a005a597dddcfcae3c94
-- Source: Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Cut/SourceCaps.lean
-- Earlier attributions are retained. Native o110 PacketSystem is unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.RootPacking
import Submission.Obl.br3_forced_root_gap_rate_improvement.ComplexCoordinates
import Submission.Obl.br3_packet_preliminary_rate.Cells

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

namespace PacketSystem

/-- The literal nonzero source atoms in a root cap. -/
noncomputable def activeRootCap (S : PacketSystem) (U : E2 →ₗᵢ[ℝ] E2)
    (z w : E2) (b a : ℝ) : Finset (Fin S.n) := by
  classical
  exact Finset.univ.filter fun i => S.co i ≠ 0 ∧
    InRect U z (S.ε ^ b) (S.ε ^ a) (S.V i) ∧
    InRect U w (S.ε ^ b) (S.ε ^ a) (S.X i)

end PacketSystem

end Submission.Obl.br3_forced_root_gap_rate_improvement
