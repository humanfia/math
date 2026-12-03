import Submission.Lib.BR3TwoSided.Normalization
import Submission.Lib.BR3TwoSided.Slopes
import Submission.Lib.BR3TwoSided.Buffers
import Submission.Lib.BR3TwoSided.LocalCover
import Submission.Lib.BR3TwoSided.ZoomCover
import Submission.Lib.BR3TwoSided.CoverRepair

/-!
# Two-sided retained planar incidence systems

Adapted from: here:o161

Finite original-incidence collision cuts, simultaneous retained-system
regularization with an exact common fibre size, lower population repair from
occupied-cell covering counts, local cover bounds, and slope normalization.

Own o161/x0586 proofs use the generic tree pruning of accepted o011, planar
packing from accepted o034, and cell/mesh tools from accepted o077/o098.
Those prerequisites are promoted here with file-level provenance, so this
package imports no obligation module.
-/
