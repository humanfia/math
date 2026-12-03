-- Packaged from this workspace: origin/x0093-affine_lib, commit 24b3c6c64b85, Submission/Lib/BR3AffineFurstenberg.lean.
import Submission.Lib.BR3AffineGain.Affine.EpsilonConclusion
import Submission.Lib.BR3AffineGain.Affine.GainEstimates
import Submission.Lib.BR3AffineGain.Affine.UniformGain
import Submission.Lib.BR3AffineGain.Affine.Sparsification

/-!
# Affine incidence gains from finite Furstenberg bushes

Adapted from: here:o005

The unit-normal chart and proportional-mass normalization were proved by x0114;
x0093 connected the complete bush proof and the sharp-form estimate wrappers.
Generic Bernoulli sampling and the bush theorem are imported from their shared
libraries. The finite packing and planar population normalization are imported from
BR3Sampling.
-/
