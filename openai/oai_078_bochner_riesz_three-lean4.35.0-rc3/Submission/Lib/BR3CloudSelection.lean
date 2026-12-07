import Submission.Lib.BR3CloudSelection.CloudCoordinates
import Submission.Lib.BR3CloudSelection.ColumnHeight
import Submission.Lib.BR3CloudSelection.CloudGraph
import Submission.Lib.BR3CloudSelection.CellRedistribution
import Submission.Lib.BR3CloudSelection.ProbabilityTransport
import Submission.Lib.BR3CloudSelection.CoarseExcess

/-!
# Actual pin-cloud selection and laws

Adapted from: here:o163
Own code of x0596, developed on o163. These helpers keep actual fine-line
labels through joint degree balancing, quantization, mixing and conditioning.
They were requested by the o163 split so that its raw chart child can import
the generic selection and law estimates without importing an ancestor.

* `cloud_graph_refinement`: near-biregular selection of actual assigned clouds,
  paying both total incidence retention and every surviving original cloud.
* `exists_joint_refinement`: arbitrary bounded finite families of joint point,
  fine-line and coarse-tube partitions on one retained set, with per-fine-cloud
  retention; losses are independent of the palette length.
* `cloudPush_event_rpow`, `cloudPush_longitudinal_bound`: exact pushforwards and
  whole-line mixtures with actual retained masses and explicit exponent costs.
* `uniformSplitPush_average_ge`, `uniformSplitPush_interval_le`: redistribute
  old-cell mass across refined representatives with one common actual law,
  preserving direction-dependent rich-cell averages and interval NC.
* `assigned_column_projection_count_le`: original fine projection bins are
  controlled by actual assigned degrees and a bounded-slope column budget.
-/
