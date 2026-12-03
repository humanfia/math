-- Packaged from this workspace: x0114-sampling_lib, commit 537c09190a12, Submission/Lib/BR3Sampling.lean.
import Submission.Lib.BR3AffineGain.SamplingCore.Sparse
import Submission.Lib.BR3AffineGain.SamplingCore.Intervals
import Submission.Lib.BR3AffineGain.SamplingCore.Boxes
import Submission.Lib.BR3AffineGain.SamplingCore.Scales
import Submission.Lib.BR3AffineGain.SamplingCore.Geometry
import Submission.Lib.BR3AffineGain.SamplingCore.Families
import Submission.Lib.BR3AffineGain.SamplingCore.Mass

/-!
# Global finite sampling and sparse Frostman normalization with simultaneous cardinality constraints

Adapted from: here:o005

The finite sampler, endpoint reductions, exponential scale budgets and planar
Frostman family normalization were proved in this tree by x0114. The two small
Bernoulli weight/sum identities retain their individual attribution to accepted
LOT tree WZ o171, retrieved through the permitted global search API.
No external code was used.

Main API in namespace `Submission.Lib.BR3AffineGain.SamplingCore`:
`exists_global_sample_with_size`, `exists_interval_sample`, `exists_box_sample`,
`sample_planar_families`, `sample_planar_population`,
`sparse_normalization_real`, `sparse_normalization`, `exists_power_exp_small`,
and `nonconcentrated_of_absolute`. The general family sampler takes polynomial
cardinality bounds as hypotheses. The bounded planar variants prove these
bounds using generic grid lemmas promoted from this tree's accepted o030.
No obligation module is imported.
-/
