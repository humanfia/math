-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/Cut/Atoms.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.Interface
import Submission.Obl.br3_packet_preliminary_rate.Atoms
import Submission.Obl.br3_mixed_packet_decay_and_tails.Interface

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

abbrev PacketWindow := Submission.Obl.br3_packet_preliminary_rate.IsModelWindow

noncomputable abbrev rootAtom (lam s : ℝ) (Φ : ℝ → E2 → E2 → ℝ)
    (V X : E2) (η : E2 → ℂ) : E2 → ℂ :=
  Submission.Obl.br3_mixed_packet_decay_and_tails.atom Φ lam s V X η

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
