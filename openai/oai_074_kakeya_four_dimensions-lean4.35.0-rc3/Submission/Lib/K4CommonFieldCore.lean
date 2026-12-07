import Submission.Lib.K4CommonFieldCore.FieldPowers
import Submission.Lib.K4CommonFieldCore.FieldPowerReturn
import Submission.Lib.K4CommonFieldCore.FieldNormalization
import Submission.Lib.K4CommonFieldCore.FieldFrostmanScales
import Submission.Lib.K4CommonFieldCore.FieldPowerCalibration
import Submission.Lib.K4CommonFieldCore.FieldAsymptotics
import Submission.Lib.K4CommonFieldCore.FieldPrinciple
import Submission.Lib.K4CommonFieldCore.ConditionalFieldProof
import Submission.Lib.K4CommonFieldCore.CommonAffineAt
import Submission.Lib.K4CommonFieldCore.AffineFieldReturn
import Submission.Lib.K4CommonFieldCore.NearAxisExclusion
import Submission.Lib.K4CommonFieldCore.BilinearTransfer
import Submission.Lib.K4CommonFieldCore.BilinearFromWitnesses
import Submission.Lib.K4CommonFieldCore.FieldFromMenus
import Submission.Lib.K4CommonFieldCore.WholeStatePalette
import Submission.Lib.K4CommonFieldCore.MeasuredGridField
import Submission.Lib.K4CommonFieldCore.WholeStateChoices
import Submission.Lib.K4CommonFieldCore.StateRowMenus
import Submission.Lib.K4CommonFieldCore.GridCodes
import Submission.Lib.K4CommonFieldCore.GridNumerics
import Submission.Lib.K4CommonFieldCore.StateDirections
import Submission.Lib.K4CommonFieldCore.FiniteFieldCodes
import Submission.Lib.K4CommonFieldCore.FloorPalette
import Submission.Lib.K4CommonFieldCore.CodeDirections
import Submission.Lib.K4CommonFieldCore.MeasuredDirections
import Submission.Lib.K4CommonFieldCore.NearbyMenus
import Submission.Lib.K4CommonFieldCore.GridGeometry
import Submission.Lib.K4CommonFieldCore.PaletteDirections
import Submission.Lib.K4CommonFieldCore.SubprobDirections
import Submission.Lib.K4CommonFieldCore.LongLineMixed
import Submission.Lib.K4CommonFieldCore.MixedMenu
import Submission.Lib.K4CommonFieldCore.StateMasks
import Submission.Lib.K4CommonFieldCore.FieldCoordinates
import Submission.Lib.K4CommonFieldCore.GridOccurrences
import Submission.Lib.K4CommonFieldCore.GridField
import Submission.Lib.K4CommonFieldCore.TwoDirections
import Submission.Lib.K4CommonFieldCore.PaletteSupport
import Submission.Lib.K4CommonFieldCore.PlanarMesh

/-!
# Weighted common field interpolation and original state selection

Adapted from: here:o250
Session x0877, branch x0877. Original-law palette pruning and output support,
separated common witness directions, weighted anchor rows, bilinear field
interpolation, planar mesh caps, and removal of the mixed term on a retained third line.
Original internal-tree provenance is retained in the submodules.
-/
