import Submission.Lib.BR3Homogenization.CountableHomogenization
import Submission.Lib.BR3Homogenization.BlockDiagonal
import Submission.Lib.BR3Homogenization.ProfileConvergence

/-!
# Finite conditioning and retained entropy profiles

Adapted from: here:o032
Session x0295, building on session x0226's finite conditioning and binning.
This library supplies uniform retained support, arbitrary finite observation
adapters, simultaneous homogenization, countable partitions, homogeneous
subsequence extraction inherited by every later subpower dominated law,
Lipschitz profiles with convergence uniform on compact sets, and block-scale
diagonal choices. It asserts no sharp positive-transport estimate or
geometric construction of the information profile.
-/
