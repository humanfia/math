import Submission.Lib.K4MeshListRecovery.MeshListRecovery
import Submission.Lib.K4MeshListRecovery.MarginalVariation
import Submission.Lib.K4MeshListRecovery.MarginalAveraging
import Submission.Lib.K4MeshListRecovery.ComplexityGuard
import Submission.Lib.K4MeshListRecovery.MassDiagonal
import Submission.Lib.K4MeshListRecovery.MeasurableLists
import Submission.Lib.K4MeshListRecovery.PosteriorLists
import Submission.Lib.K4MeshListRecovery.PosteriorTableRecovery
import Submission.Lib.K4MeshListRecovery.MeshFormat

/-!
# Finite original-law mesh lists on arbitrary-dimensional bases

Adapted from: here:o064

Recover finite mesh and observed-tag list tables from unnormalized masked
success, with explicit error and table-count bounds independent of the mask
and fine list-rule complexity. Includes hidden-variable L1 contraction and
the uniform scenario-complexity guard, finite-stage mass/slack limits,
measurable posterior-neighbor list recovery, and exact mixed-mesh formats.
-/
