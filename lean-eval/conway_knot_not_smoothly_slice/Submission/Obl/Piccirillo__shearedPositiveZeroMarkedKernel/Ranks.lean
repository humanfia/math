import Submission.Obl.Piccirillo__shearedPositiveZeroMarkedKernel.Faces
import Submission.Obl.Piccirillo__shearedPositiveZeroMarkedKernel.ChecksLow0
import Submission.Obl.Piccirillo__shearedPositiveZeroMarkedKernel.ChecksLow1
import Submission.Obl.Piccirillo__shearedPositiveZeroMarkedKernel.ChecksLow2
import Submission.Obl.Piccirillo__shearedPositiveZeroMarkedKernel.ChecksLow3
import Submission.Obl.Piccirillo__shearedPositiveZeroMarkedKernel.ChecksLow4
import Submission.Obl.Piccirillo__shearedPositiveZeroMarkedKernel.ChecksHigh0
import Submission.Obl.Piccirillo__shearedPositiveZeroMarkedKernel.ChecksHigh1
import Submission.Obl.Piccirillo__shearedPositiveZeroMarkedKernel.ChecksHigh2
import Submission.Obl.Piccirillo__shearedPositiveZeroMarkedKernel.ChecksHigh3
import Submission.Obl.Piccirillo__shearedPositiveZeroMarkedKernel.ChecksHigh4
import Submission.Obl.Piccirillo__shearedPositiveZeroMarkedKernel.ChecksHigh5
import Submission.Obl.Piccirillo__shearedPositiveZeroMarkedKernel.ChecksHigh6
import Submission.Obl.Piccirillo__shearedPositiveZeroMarkedKernel.ChecksHigh7
import Submission.Obl.Piccirillo__shearedPositiveZeroMarkedKernel.ChecksHigh8

/-! The successive positive crossings in each half of the upper region. -/

namespace Submission.Obl.Piccirillo__shearedPositiveZeroMarkedKernel
open Submission.Obl.Piccirillo__shearedDoubleZeroExact
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem raisedLow : EnoughRaised lowFace := by
  refine split_positive _ 39 (by decide) ?_ layerLow0
  refine split_positive _ 33 (by decide) ?_ layerLow1
  refine split_positive _ 16 (by decide) ?_ layerLow2
  refine split_positive _ 30 (by decide) ?_ layerLow3
  refine split_positive _ 47 (by decide) ?_ layerLow4
  refine split_positive _ 22 (by decide) ?_ layerLow5
  refine split_positive _ 43 (by decide) ?_ layerLow6
  refine split_positive _ 40 (by decide) ?_ layerLow7
  refine split_positive _ 32 (by decide) ?_ layerLow8
  refine split_positive _ 24 (by decide) ?_ layerLow9
  refine split_positive _ 23 (by decide) ?_ layerLow10
  refine split_positive _ 48 (by decide) ?_ layerLow11
  refine split_positive _ 17 (by decide) ?_ layerLow12
  refine split_positive _ 31 (by decide) ?_ layerLow13
  refine split_positive _ 20 (by decide) ?_ layerLow14
  refine split_positive _ 9 (by decide) ?_ layerLow15
  refine split_positive _ 10 (by decide) ?_ layerLow16
  refine split_positive _ 18 (by decide) ?_ layerLow17
  refine split_positive _ 19 (by decide) ?_ layerLow18
  refine split_positive _ 21 (by decide) ?_ layerLow19
  refine split_positive _ 42 (by decide) ?_ layerLow20
  exact end_positive _ (by decide +kernel)

theorem raisedHigh : EnoughRaised highFace := by
  refine split_positive _ 16 (by decide) ?_ layerHigh0
  refine split_positive _ 39 (by decide) ?_ layerHigh1
  refine split_positive _ 20 (by decide) ?_ layerHigh2
  refine split_positive _ 40 (by decide) ?_ layerHigh3
  refine split_positive _ 21 (by decide) ?_ layerHigh4
  refine split_positive _ 43 (by decide) ?_ layerHigh5
  refine split_positive _ 48 (by decide) ?_ layerHigh6
  refine split_positive _ 47 (by decide) ?_ layerHigh7
  refine split_positive _ 19 (by decide) ?_ layerHigh8
  refine split_positive _ 17 (by decide) ?_ layerHigh9
  refine split_positive _ 18 (by decide) ?_ layerHigh10
  refine split_positive _ 22 (by decide) ?_ layerHigh11
  refine split_positive _ 42 (by decide) ?_ layerHigh12
  refine split_positive _ 30 (by decide) ?_ layerHigh13
  refine split_positive _ 33 (by decide) ?_ layerHigh14
  refine split_positive _ 10 (by decide) ?_ layerHigh15
  refine split_positive _ 9 (by decide) ?_ layerHigh16
  refine split_positive _ 24 (by decide) ?_ layerHigh17
  refine split_positive _ 23 (by decide) ?_ layerHigh18
  refine split_positive _ 32 (by decide) ?_ layerHigh19
  refine split_positive _ 31 (by decide) ?_ layerHigh20
  exact end_positive _ (by decide +kernel)

theorem upper_enough : (cube braid).Enough Upper := join_faces raisedLow raisedHigh

end Submission.Obl.Piccirillo__shearedPositiveZeroMarkedKernel
