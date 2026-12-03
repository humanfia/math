import Submission.Lib.BR3PacketCut.AlignmentEntropy
import Submission.Lib.BR3PacketCut.TwoColumnIntersection
import Submission.Lib.BR3PacketCut.IntersectionEntropy
import Submission.Lib.BR3PacketCut.ConditionalCopies
import Submission.Lib.BR3PacketCut.RetainedLaw
import Submission.Lib.BR3PacketCut.PacketEntry
import Submission.Lib.BR3PacketCut.IsotropicCoherence
import Submission.Lib.BR3PacketCut.RootSuprema
import Submission.Lib.BR3PacketCut.UniformPrecision
import Submission.Lib.BR3PacketCut.OutgoingLaw
import Submission.Lib.BR3PacketCut.TagSelection
import Submission.Lib.BR3PacketCut.TransportBuffer
import Submission.Lib.BR3PacketCut.ApertureReplacement

/-!
Adapted from: here:o044

Finite packet-cut interfaces: actual transport buffering, aperture replacement
information comparisons, returned uniform-class laws, quantified tag selection,
retained credit, elementary packet overlap/coherence, root suprema and uniform
precision. These do not construct an uncertainty-boundary alternative or an
entire repayment chain, and do not assert endpoint growth.
-/
