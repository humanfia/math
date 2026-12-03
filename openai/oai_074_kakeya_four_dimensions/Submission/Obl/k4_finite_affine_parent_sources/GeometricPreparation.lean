-- Adapted from o232 (k4_finite_positive_prepared_models), session branches merged: x0891 1eea2098, x0807 96b53fe0, x0812 ed32fd12, x0923 e804508c; namespace and module path renamed to k4_finite_affine_parent_sources.
import Submission.Obl.k4_finite_affine_parent_sources.OriginalLabelGeometry
import Submission.Obl.k4_finite_affine_parent_sources.FullAxisPruning
import Submission.Obl.k4_finite_affine_parent_sources.RowPowerBudgets
import Submission.Obl.k4_finite_affine_parent_sources.OriginalScaleBounds
import Submission.Obl.k4_finite_affine_parent_sources.BaseLocalization
import Submission.Obl.k4_finite_affine_parent_sources.OriginalBaseLocalization
import Submission.Obl.k4_finite_affine_parent_sources.SourceLabelGeometry
import Submission.Obl.k4_finite_affine_parent_sources.SourceTrackingNumerics
import Submission.Obl.k4_finite_affine_parent_sources.SourceTrackingGeometry
import Submission.Obl.k4_finite_affine_parent_sources.SourceTracking
import Submission.Obl.k4_finite_affine_parent_sources.SourceTrackingSpec
import Submission.Obl.k4_finite_affine_parent_sources.SourceTrackingComponent
import Submission.Obl.k4_finite_affine_parent_sources.SourcePaletteGeometry
import Submission.Obl.k4_finite_affine_parent_sources.PathBaseLocalization
import Submission.Obl.k4_finite_affine_parent_sources.OriginalAxisCharge

/-!
Quantitative spatial preparation on the supplied original path.

`prune_original_full_axes` charges the simultaneous physical-fullness
deletion to original weighted incidence mass. The no-original-candidate
branch then supplies the upper relative rows. `original_label_geometric_rows`
produces the three frozen spatial tracking estimates and the five bounded
coefficients on the full old assignment, at common budget `16H^4`.
`relative_native_determinant_bounds` supplies both determinant bounds.

`sourceTrackingSpec` supplies the complete uniform tracking component on
the selected positive parent band and full-axis mask. The remaining
source-preparation input is `SourceSelectionSpec`, through
`sourcePreparation_of_selection`. `parent_palette_minor_column` supplies
the physical minor-column estimate for the angular palette.

The source full-prior floor is an input prepared with Source.J. It remains
separate from H, which may include fixed depth-grid rounding. Native pure
and joint caps, quadratic fits, palette estimates and final stage assembly
are supplied by the other preparation modules.
-/
