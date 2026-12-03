/-
Adapted from this LOT tree, obligation o139, session x0504, branch x0504,
commit bb4ed41dae14dc461623b104317f3f4c1eecbcc8, file Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Helpers.lean.
Earlier source attribution, where present, is preserved below.
-/

/-
Adapted from this LOT tree, obligation o111, session x0400, branch x0400
at 681a76dccef51c90264f9c2c0e1edfd7169cc3b9, file Submission/Obl/br3_critical_packet_repayment_chains/Helpers.lean.
The earlier provenance in the source is preserved below.
-/

import Submission.Obl.br3_critical_packet_forced_root_reduction.CanonicalSaturation
import Submission.Obl.br3_critical_packet_forced_root_reduction.Iteration
import Submission.Obl.br3_critical_packet_forced_root_reduction.NearIsotropicRoot
import Submission.Obl.br3_critical_packet_forced_root_reduction.RootWide
import Submission.Obl.br3_critical_packet_forced_root_reduction.RootGap
import Submission.Obl.br3_critical_packet_forced_root_reduction.RootWitness
import Submission.Obl.br3_critical_packet_forced_root_reduction.RootConditioning
import Submission.Obl.br3_critical_packet_forced_root_reduction.RootThin
import Submission.Obl.br3_critical_packet_forced_root_reduction.RootWideReclock
import Submission.Obl.br3_critical_packet_forced_root_reduction.ForcedNormalization
import Submission.Obl.br3_critical_packet_forced_root_reduction.TimeAnchor

/-!
Prerequisites for the critical-cut construction: the exact rate interface,
unit-duration saturation with the least coefficient root bound, a uniform
finite error schedule, and the near-isotropic coefficient-root estimate.
The physical cut constructor and boundary alternatives remain separate work.
-/
