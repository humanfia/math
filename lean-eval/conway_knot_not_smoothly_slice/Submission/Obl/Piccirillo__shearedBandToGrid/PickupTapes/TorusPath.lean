-- Adapted from LOT o059/x0206, 1098471, Submission/Obl/Piccirillo__conwayCompanionPictures/PickupTapes/TorusPath.lean.
import Submission.Obl.Piccirillo__shearedBandToGrid.PickupTapes.TorusBlocks0
import Submission.Obl.Piccirillo__shearedBandToGrid.PickupTapes.TorusBlocks4
import Submission.Obl.Piccirillo__shearedBandToGrid.PickupTapes.TorusBlocks8
import Submission.Obl.Piccirillo__shearedBandToGrid.PickupTapes.TorusBlocks12
import Submission.Obl.Piccirillo__shearedBandToGrid.PickupTapes.TorusBlocks16
import Submission.Obl.Piccirillo__shearedBandToGrid.PickupTapes.TorusBlocks20
import Submission.Obl.Piccirillo__shearedBandToGrid.PickupTapes.TorusBlocks24
import Submission.Obl.Piccirillo__shearedBandToGrid.PickupTapes.TorusBlocks28
import Submission.Obl.Piccirillo__shearedBandToGrid.PickupTapes.TorusBlocks32
import Submission.Obl.Piccirillo__shearedBandToGrid.PickupTapes.TorusBlocks36

namespace Submission.Obl.Piccirillo__shearedBandToGrid.PickupTapes.Torus

open Submission.Lib.KirbyBands Submission.Lib.IntegralPolygonMoves

theorem all_moves : Simple (diagram frame0) → Lib.IntegralPolygonMoves.Path (diagram frame0) (diagram frame40) := by
  apply append_paths step0
  apply append_paths step1
  apply append_paths step2
  apply append_paths step3
  apply append_paths step4
  apply append_paths step5
  apply append_paths step6
  apply append_paths step7
  apply append_paths step8
  apply append_paths step9
  apply append_paths step10
  apply append_paths step11
  apply append_paths step12
  apply append_paths step13
  apply append_paths step14
  apply append_paths step15
  apply append_paths step16
  apply append_paths step17
  apply append_paths step18
  apply append_paths step19
  apply append_paths step20
  apply append_paths step21
  apply append_paths step22
  apply append_paths step23
  apply append_paths step24
  apply append_paths step25
  apply append_paths step26
  apply append_paths step27
  apply append_paths step28
  apply append_paths step29
  apply append_paths step30
  apply append_paths step31
  apply append_paths step32
  apply append_paths step33
  apply append_paths step34
  apply append_paths step35
  apply append_paths step36
  apply append_paths step37
  apply append_paths step38
  exact step39

end Submission.Obl.Piccirillo__shearedBandToGrid.PickupTapes.Torus
