import Submission.Lib.BR3PacketFinite.Schur
import Submission.Lib.BR3PacketFinite.Information
import Submission.Lib.BR3PacketFinite.Retained
import Submission.Lib.BR3PacketFinite.Composition
import Submission.Lib.BR3PacketFinite.Repayment
import Submission.Lib.BR3PacketFinite.InformationRepayment
import Submission.Lib.BR3PacketFinite.CoarseLabels
import Submission.Lib.BR3PacketFinite.Truncation
import Submission.Lib.BR3PacketFinite.Prediction
import Submission.Lib.BR3PacketFinite.RelativeEntropy

/-!
Adapted from: here:o033

Finite components of the packet argument: cap-localized Bessel comparison,
conditional information and its exact real-table formulas, and the retained
assigned-fiber score bound, composition-deficit budget and finite repayment chain.
Includes faithful-resampling information comparisons, finite-list entropy costs,
and orthogonal Fourier truncation with an explicit omitted-energy error bound.
The relative-entropy module proves data processing and the exact conditional
dependence cost of conditioning a conditional product law on an event.
These results do not assert analytic Gram decay,
packet decomposition, or the positive-transport-to-packet-growth implication.
-/
