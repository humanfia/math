import Submission.Lib.K4ModelReduction.PlankCaps
import Submission.Lib.K4ModelReduction.RawPlankCaps
import Submission.Lib.K4ModelReduction.NativeSmoothing
import Submission.Lib.K4ModelReduction.RawEventFormat
import Submission.Lib.K4ModelReduction.NativeBounds
import Submission.Lib.K4ModelReduction.IndexedSmoothing
import Submission.Lib.K4ModelReduction.RawCoefficients
import Submission.Lib.K4ModelReduction.RawFormat
import Submission.Lib.K4ModelReduction.RawSupport
import Submission.Lib.K4ModelReduction.RawIncidences
import Submission.Lib.K4ModelReduction.FiniteTable
import Submission.Lib.K4ModelReduction.AveragingComposition
import Submission.Lib.K4ModelReduction.CoordinateAveraging
import Submission.Lib.K4ModelReduction.CellConstancy
import Submission.Lib.K4ModelReduction.SupportedAveraging
import Submission.Lib.K4ModelReduction.BaseCellMass
import Submission.Lib.K4ModelReduction.CellMass
import Submission.Lib.K4ModelReduction.CellAveraging
import Submission.Lib.K4ModelReduction.BaseCellAveraging
import Submission.Lib.K4ModelReduction.FiberTranslation
import Submission.Lib.K4ModelReduction.PolynomialTranslation
import Submission.Lib.K4ModelReduction.BaseTranslation
import Submission.Lib.K4ModelReduction.DensityOperations
import Submission.Lib.K4ModelReduction.ObservationCover
import Submission.Lib.K4ModelReduction.PowerComparison
import Submission.Lib.K4ModelReduction.GraphSmoothing
import Submission.Lib.K4ModelReduction.ProjectionSmoothing
import Submission.Lib.K4ModelReduction.ShearDensity
import Submission.Lib.K4ModelReduction.SlopePacking
import Submission.Lib.K4ModelReduction.Diagonal
import Submission.Lib.K4ModelReduction.ProfileSelection
import Submission.Lib.K4ModelReduction.HorizonBound
import Submission.Lib.K4ModelReduction.Discrete
import Submission.Lib.K4ModelReduction.SlopeSmoothing
import Submission.Lib.K4ModelReduction.GraphCoordinates
import Submission.Lib.K4ModelReduction.Perturbation
import Submission.Lib.K4ModelReduction.DiscreteSmoothing
import Submission.Lib.K4ModelReduction.TrajectorySmoothing
import Submission.Lib.K4ModelReduction.LogLoss

/-!
# Finite and asymptotic model-reduction tools

Adapted from: here:o009

Original proofs of endpoint-profile selection, slow diagonals, the scalar
positive-horizon comparison, finite counterexample extraction, coefficient
smoothing, logarithmic-loss absorption, and polynomial fiber translation for the supplied Kakeya paper.
All theorems are in `Submission.Lib.K4ModelReduction`.
-/
