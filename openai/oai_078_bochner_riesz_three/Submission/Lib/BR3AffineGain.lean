import Submission.Lib.BR3AffineGain.Moments.Coarse
import Submission.Lib.BR3AffineGain.Energy.Frostman
import Submission.Lib.BR3AffineGain.Energy.Nearby
import Submission.Lib.BR3AffineGain.SamplingCore
import Submission.Lib.BR3AffineGain.Furstenberg
import Submission.Lib.BR3AffineGain.Affine
import Submission.Lib.BR3AffineGain.Affine.UniformConclusion

/-!
# Quantitative planar affine incidence gains

Adapted from: here:o005

This packages the already checked bush proof and its finite sampling and
unit-normal affine adapters into one importable dependency closure. The
sampling and affine geometry were proved in this workspace by x0114; x0093
adapted the full accepted LOT Wang-Zahl bush proof and connected its conclusion.
Every adapted bush declaration retains its exact LOT source attribution.
The accepted scalar and classical incidence foundations are imported.

Main APIs:
* `SamplingCore.sparse_normalization_real` and `sparse_normalization` preserve
  the union-to-fiber ratio while normalizing arbitrary Frostman populations.
* `Affine.NormalChart.dimension_gain_ge_one` gives a positive gain for
  every `0 < s < 1` and point dimension at least one, with arbitrary real M.
* `Affine.NormalChart.uniform_dimension_gain_interval` chooses one gain and
  all constants uniformly for a compact slope interval and point dimensions
  slightly below one and above.
* `Affine.NormalChart.estimate_at_two` gives the sharp estimate at d = 2.
* `Energy.near_affine_collisions_le_addEnergy` transfers real affine
  collisions to ordinary integer additive energy with loss `175 / c²`.
* `Energy.rounded_scaled_frostman` preserves the Frostman exponent under
  contraction and rounding at the same cutoff, with constant `8 * C / c²`.

* `Moments.coarsened_cell_moment_power` bounds actual coarse-tube cell
  second moments using fine-fiber spread and joint balancing, without a point
  dimension hypothesis.

The fixed epsilon estimate is a supporting result for the sharp Ren-Wang
problem; the sharp joint middle-range argument is not asserted here.
-/
