import Submission.Lib.HS304TestTopology.DerivedComparisonCoherence
import Submission.Lib.HS304TestTopology.CompactProductSheaf
import Submission.Lib.HS304TestTopology.DerivedCanonicalConstants
import Submission.Lib.HS304TestTopology.OpenSquareBaseChange
import Submission.Lib.HS304TestTopology.DerivedOpenBaseChange
import Submission.Lib.HS304TestTopology.SquareOrientation
import Submission.Lib.HS304TestTopology.OpenExtension
import Submission.Lib.HS304TestTopology.OpenFiber
import Submission.Lib.HS304TestTopology.EuclideanModel
import Submission.Lib.HS304TestTopology.RegionCharacterEquivalence
import Submission.Lib.HS304TestTopology.OpenBaseChange
import Submission.Lib.HS304TestTopology.FiniteRegion
import Submission.Lib.HS304TestTopology.BallPolyhedron
import Submission.Lib.HS304TestTopology.ContractibleBasis
import Submission.Lib.HS304TestTopology.ClosePairs
import Submission.Lib.HS304TestTopology.DiskTest

/-!
# Compact sphere tests and labelled-region coefficient geometry

Adapted from: here:o028

Finite uniform subdivisions, homotopic close-pair projections, and compact
sphere-disk tests with actual contractible open neighborhood bases. The
product test reduces homotopy invariance to comparing two homotopic maps.
The actual open restriction and ordinary direct-image comparisons identify
character kernel sheaves on labelled regions, where circle multipliers
preserve the real pairing and shift every finite character. Ordinary open
extension by zero is constructed and proved exact, so actual open
restriction preserves injective module sheaves. Actual bounded-below derived
open base change holds for every cartesian square of open embeddings, with
Mathlib's inverse-image functor as endpoint. Square homeomorphisms preserve
the seed's coherent integral local orientation on connected domains.
The canonical constant-coefficient map of a homeomorphism is invertible,
both on actual sheaves and after the actual degree-zero derived unit.
-/
