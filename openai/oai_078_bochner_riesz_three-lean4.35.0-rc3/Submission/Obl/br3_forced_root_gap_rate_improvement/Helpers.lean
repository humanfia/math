-- Adapted from this LOT tree, obligation o139, session x0506, commit bb4ed41dae14dc461623b104317f3f4c1eecbcc8
-- Source: Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Helpers.lean
-- Earlier provenance is retained below. The accepted o110 model is unchanged.

/-
Adapted from this LOT tree, obligation o111, session x0400, branch x0400
at 681a76dccef51c90264f9c2c0e1edfd7169cc3b9, file Submission/Obl/br3_critical_packet_repayment_chains/Helpers.lean.
The earlier provenance in the source is preserved below.
-/

import Submission.Obl.br3_forced_root_gap_rate_improvement.CanonicalSaturation
import Submission.Obl.br3_forced_root_gap_rate_improvement.Iteration
import Submission.Obl.br3_forced_root_gap_rate_improvement.NearIsotropicRoot
import Submission.Obl.br3_forced_root_gap_rate_improvement.RootWide
import Submission.Obl.br3_forced_root_gap_rate_improvement.RootGap
import Submission.Obl.br3_forced_root_gap_rate_improvement.RootWitness
import Submission.Obl.br3_forced_root_gap_rate_improvement.RootConditioning
import Submission.Obl.br3_forced_root_gap_rate_improvement.RootThin
import Submission.Obl.br3_forced_root_gap_rate_improvement.RootWideReclock
import Submission.Obl.br3_forced_root_gap_rate_improvement.ForcedNormalization
import Submission.Obl.br3_forced_root_gap_rate_improvement.TimeAnchor

/-!
Prerequisites for the critical-cut construction: the exact rate interface,
unit-duration saturation with the least coefficient root bound, a uniform
finite error schedule, and the near-isotropic coefficient-root estimate.
The physical cut constructor and boundary alternatives remain separate work.
-/
