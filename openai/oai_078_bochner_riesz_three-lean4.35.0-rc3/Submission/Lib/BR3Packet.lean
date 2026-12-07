import Submission.Lib.BR3Packet.Endpoint
import Submission.Lib.BR3Packet.LogSum
import Submission.Lib.BR3Packet.Bessel
import Submission.Lib.BR3Packet.Trivial
import Submission.Lib.BR3Packet.PacketEstimate
import Submission.Lib.BR3Packet.RootSupport
import Submission.Lib.BR3Packet.RestrictedRoot

/-!
Adapted from: here:o023

Finite packet foundation for the Bochner--Riesz restricted estimate: root-score
log-sum bounds, endpoint moment extraction and L3 summation, and finite Bessel
bounds including independent sitewise suprema. The analytic Gram decay and the
projection-to-packet-growth implication are separate, unproved inputs.
-/
