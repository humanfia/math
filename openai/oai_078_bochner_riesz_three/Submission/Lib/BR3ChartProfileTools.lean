/-
# Charged pencil-tail selection and chart information compensation

Adapted from: here:o141

Own x0512 scalar proofs, from ChartChainCompensation.lean (46667ff8) and
PencilTailShift.lean (39ddbe61). The information module cancels the actual
outer information in the accepted chart cuts, including clipping and a
common finite-scale error. The pencil module selects an ORIGINAL integer
cut on the SAME final horizon, with its entire displacement charged to
actual pencil excess; a small charge preserves a known point excess.
No chart geometry or positive-gap theorem is assumed or asserted.
-/
import Submission.Lib.BR3ChartProfileTools.Information
import Submission.Lib.BR3ChartProfileTools.Pencil
