/- Adapted from this LOT tree, o092, session x0317, commit 9697971769c3.
   Original file: Submission/Obl/k4_scalar_tangent_isotropic_improvement/PreparationToolkit.lean -/
import Submission.Obl.k4_scalar_grid_parameter_preparation.ScalarRegularizedPreparation
import Submission.Obl.k4_scalar_grid_parameter_preparation.SequenceCoefficientCaps
import Submission.Obl.k4_scalar_grid_parameter_preparation.ScalarPhysicalPreparation
import Submission.Obl.k4_scalar_grid_parameter_preparation.SequencePaletteFloors
import Submission.Obl.k4_scalar_grid_parameter_preparation.AffineCoefficientCaps
import Submission.Obl.k4_scalar_grid_parameter_preparation.AffineConditionalSupport
import Submission.Obl.k4_scalar_grid_parameter_preparation.HiddenCoefficientBalls
import Submission.Obl.k4_scalar_grid_parameter_preparation.ScalarPacketAdapters
import Submission.Obl.k4_scalar_grid_parameter_preparation.ScalarGridAdapters
import Submission.Obl.k4_scalar_grid_parameter_preparation.PositiveCodeCore
import Submission.Obl.k4_scalar_grid_parameter_preparation.ClusteringSmallBins
import Submission.Obl.k4_scalar_grid_parameter_preparation.ScaledClustering
import Submission.Obl.k4_scalar_grid_parameter_preparation.BoundedHiddenCoefficients
import Submission.Obl.k4_scalar_grid_parameter_preparation.AffineClustering
import Submission.Obl.k4_scalar_grid_parameter_preparation.PriorComparability
import Submission.Obl.k4_scalar_grid_parameter_preparation.LightCodeRestriction
import Submission.Obl.k4_scalar_grid_parameter_preparation.PaletteCellMass
import Submission.Obl.k4_scalar_grid_parameter_preparation.SlowCoefficientFloors
import Submission.Obl.k4_scalar_grid_parameter_preparation.EntryStageProof
import Submission.Obl.k4_scalar_grid_parameter_preparation.AffineFrostman

/-!
# Preparation components

The original-law density/duration regularization and mixed coefficient upper caps,
the shared finite-grid physical support and hereditary counts, the original-palette
joint floors, finite conditional support and clustering kernels, uniform original
coefficient-deficiency bounds, common slowly relaxed coefficient floors, and common
current coefficient entries and list bounds are assembled in these modules.

The finite-stage physical certificate retains its original grid metadata. The
coefficient floors are pointwise on the retained mask and survive subsequent entry
pruning. Every pruning uses the unchanged prior and velocity palette. The frozen
preparation conclusion is assembled separately from these components.
-/
