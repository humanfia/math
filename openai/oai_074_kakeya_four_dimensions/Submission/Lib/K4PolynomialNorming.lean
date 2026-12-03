/-
Adapted from: here:root
Original proofs by session x0001.
Polynomial norming, original-law switching, signed endpoint coordinates,
and substantial source families without post-selection normalization.
-/
import Submission.Lib.K4PolynomialNorming.PolynomialEncodings
import Submission.Lib.K4PolynomialNorming.PolynomialRemez
import Submission.Lib.K4PolynomialNorming.PolynomialRemezCoefficients
import Submission.Lib.K4PolynomialNorming.RemezPowers
import Submission.Lib.K4PolynomialNorming.RetainedObservedTrajectories
import Submission.Lib.K4PolynomialNorming.LiftedEndpointCoordinates
import Submission.Lib.K4PolynomialNorming.PosteriorTimeCap
import Submission.Lib.K4PolynomialNorming.TrajectoryGoodSteps
import Submission.Lib.K4PolynomialNorming.RemezCoordinates
import Submission.Lib.K4PolynomialNorming.GeneralPolynomialNorming
import Submission.Lib.K4PolynomialNorming.TimeIncrementCoordinates
import Submission.Lib.K4PolynomialNorming.RetainedPathObservation
import Submission.Lib.K4PolynomialNorming.PolynomialCellNorming
import Submission.Lib.K4PolynomialNorming.CellEndpointMass
import Submission.Lib.K4PolynomialNorming.MvPolynomialRemez
import Submission.Lib.K4PolynomialNorming.LargeFibers
import Submission.Lib.K4PolynomialNorming.RectangularTargetEnlargement
import Submission.Lib.K4PolynomialNorming.AnchorSeparation
import Submission.Lib.K4PolynomialNorming.LinearEndpointCoordinates
import Submission.Lib.K4PolynomialNorming.StationaryKernelPaths
import Submission.Lib.K4PolynomialNorming.ObservedProcessDomination
import Submission.Lib.K4PolynomialNorming.KernelDomination
import Submission.Lib.K4PolynomialNorming.BivariateRemez
import Submission.Lib.K4PolynomialNorming.NormalizedLabelRefresh
import Submission.Lib.K4PolynomialNorming.StationaryObservedCaps
import Submission.Lib.K4PolynomialNorming.TrivariateRemez
import Submission.Lib.K4PolynomialNorming.ThreeDimensionalTargetLift
import Submission.Lib.K4PolynomialNorming.SelectedEndpointCoordinates
import Submission.Lib.K4PolynomialNorming.LagrangeConditioning
import Submission.Lib.K4PolynomialNorming.NormingCoordinates
import Submission.Lib.K4PolynomialNorming.FullEndpointCoordinates
import Submission.Lib.K4PolynomialNorming.ConditionalRetentionBudget
import Submission.Lib.K4PolynomialNorming.RetainedTrajectorySupport
import Submission.Lib.K4PolynomialNorming.HistoryBasisPencils
import Submission.Lib.K4PolynomialNorming.ConditionedBasisPaths
import Submission.Lib.K4PolynomialNorming.StationaryWeightedSupport
import Submission.Lib.K4PolynomialNorming.NormalizedSwitchingCoordinates
import Submission.Lib.K4PolynomialNorming.SixSwitchCoordinates
import Submission.Lib.K4PolynomialNorming.StationarySixSwitchExperiment
import Submission.Lib.K4PolynomialNorming.ProductSectionMass
import Submission.Lib.K4PolynomialNorming.EndpointSourceSelection
import Submission.Lib.K4PolynomialNorming.SixSwitchCertificates
import Submission.Lib.K4PolynomialNorming.PathSimulation
import Submission.Lib.K4PolynomialNorming.AffineSwitchSimulation
import Submission.Lib.K4PolynomialNorming.ActualRetainedSwitching
import Submission.Lib.K4PolynomialNorming.OriginalEndpointSupport
import Submission.Lib.K4PolynomialNorming.SwitchedIntegralContinuity
import Submission.Lib.K4PolynomialNorming.AffineLineSimulation
import Submission.Lib.K4PolynomialNorming.FieldCurlStart
import Submission.Lib.K4PolynomialNorming.ActualNormalizedSwitching
import Submission.Lib.K4PolynomialNorming.CodedPencilPerturbation
import Submission.Lib.K4PolynomialNorming.OriginalIncidenceNormalization
import Submission.Lib.K4PolynomialNorming.OriginalSupportRelations
import Submission.Lib.K4PolynomialNorming.ConditionedBasisDeterminants
import Submission.Lib.K4PolynomialNorming.ActualSwitchedSupport
import Submission.Lib.K4PolynomialNorming.PublishedSwitchedPath
import Submission.Lib.K4PolynomialNorming.CodedSixSwitchEndpoint
import Submission.Lib.K4PolynomialNorming.StationarySixSwitchFamily
import Submission.Lib.K4PolynomialNorming.ActualSixSwitchFamily
import Submission.Lib.K4PolynomialNorming.ActualAffineLineSimulation
import Submission.Lib.K4PolynomialNorming.ActualSixSwitchSource
import Submission.Lib.K4PolynomialNorming.NormalizedOriginalIncidence
import Submission.Lib.K4PolynomialNorming.UniformCellNorming
import Submission.Lib.K4PolynomialNorming.PolynomialLineField
import Submission.Lib.K4PolynomialNorming.WholeBlockLineField
import Submission.Lib.K4PolynomialNorming.ActualQuadraticPointFitSimulation
import Submission.Lib.K4PolynomialNorming.OriginalCurlSublevel

/-!
# Original-measure switching workflow

The normalization, sampling and geometric estimates use the same original
incidence law. Native qualification and common-field selection supply the
field, original caps and original support cover required by these lemmas.

* `normalized_original_incidence_disintegration` starts with the assigned
  prior and a bounded incidence density. It constructs the normalized
  incidence law, its actual line marginal and its Markov time kernel. The
  short-row budget keeps the assigned prior and the original mass denominator.
* `actual_substantial_six_basis_switch_family` uses the genuine conditional
  state redraw followed by a line-preserving time refresh. Original rectangular
  palette caps and original conditional pencil avoidance supply the observed
  density and the six-step retention budget. The reference retains the
  original start law and six palette measures.
* `actual_quadratic_six_switch_endpoint_error_of_original_point_fit_ae`
  derives whole-block fits from original incidence-a.e. fits and physical
  long-line time ceilings, using Remez. It then simulates the explicit
  six-control polynomial endpoint of the native quadratic-height trajectories.
  Its base and height error bounds are separate. Shared-state geometry is
  required on an original almost-sure support; the intermediate redraw
  remains in that support.
* `quadratic_shared_state_error_of_point_time_error` supplies that geometric
  comparison from shared point-cell and time-cell errors, after evaluating
  the newly drawn line at the previous time.
* `actual_six_switch_polynomial_source` combines these errors with the original
  counted cover to give one measurable enlarged target and a measurable
  signed-duration family of substantial volume. Every member has the stated
  initial certificate, two conditioned direction bases and a polynomial
  endpoint in the enlarged target. In `splitHeadCoordinates 3`, the hidden
  height is the head coordinate and the three base coordinates form the tail;
  `splitHeadCoordinates_error_of_base_height` supplies the coordinate margins.
* The curl and potential consequences take an endpoint-mass upper bound and
  a strict numerical mass budget as inputs. The finite-cell versions retain
  the polynomial variation error `L * Δ` and work for singular original base
  laws. Their norming exponents are uniform before choosing the source and
  cell index types. The constructed potential has degree at most `D + 1`.

`ObservedProcessDomination` and `RetainedObservedTrajectories` expose the
arbitrary-length probability statements. `CodedSixSwitchEndpoint` identifies
the constructed physical displacement and signed field integrals with the
published polynomial endpoint. All sampled controls and signed increments
are coordinates of the actual retained history.
-/
