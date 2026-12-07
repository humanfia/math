import Submission.Lib.BR3ABCTools.SimultaneousConditional
import Submission.Lib.BR3ABCTools.ConditionalPreparation
import Submission.Lib.BR3ABCTools.EventMass
import Submission.Lib.BR3ABCTools.LikelihoodNC
import Submission.Lib.BR3ABCTools.BufferedCells
import Submission.Lib.BR3ABCTools.MixtureNC
import Submission.Lib.BR3ABCTools.FiberMass
import Submission.Lib.BR3ABCTools.BufferedUnion
import Submission.Lib.BR3ABCTools.BufferedFibers
import Submission.Lib.BR3ABCTools.FiberUnion
import Submission.Lib.BR3ABCTools.WeightedDensityZoom
import Submission.Lib.BR3ABCTools.WeightedZoomScale
import Submission.Lib.BR3ABCTools.IntervalTransport
import Submission.Lib.BR3ABCTools.ABC
import Submission.Lib.BR3ABCTools.MostSlopes
import Submission.Lib.BR3ABCTools.WeightedOverlap
import Submission.Lib.BR3ABCTools.Trimming
import Submission.Lib.BR3ABCTools.CellNeighborhoods
import Submission.Lib.BR3ABCTools.ProductMass
import Submission.Lib.BR3ABCTools.AverageABC
import Submission.Lib.BR3ABCTools.StripProductMass
import Submission.Lib.BR3ABCTools.StripCoordinates
import Submission.Lib.BR3ABCTools.WeightedZoomConstant
import Submission.Lib.BR3ABCTools.TubeIntervals
import Submission.Lib.BR3ABCTools.RichTubeZoom

/-!
# Weighted finite projection and density-selection tools

Adapted from: here:o088

Tagged ABC models and exceptional slopes, weighted overlaps, robust cell
products, affine coordinates, interval nonconcentration transport, and actual
weighted density zooms, and likelihood truncation with conditional cell bounds.
All selections retain original masses, tag
multiplicities and explicit radii, including the rich thin-tube specialization.
-/
