-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/Closing/Geometry30.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.Queries

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def shapes30 : List Matchings := [
  ⟨0xab8945672301,0xab8945672301,0xab8945672301,0xab8945672301⟩,
  ⟨0xab8967134052,0x158967a340b2,0x158967a340b2,0x158967a340b2⟩,
  ⟨0xab8967134052,0x158967a340b2,0x208967134b5a,0x208967134b5a⟩,
  ⟨0xab8967134052,0x158967a340b2,0xab8967134052,0xab8967134052⟩,
  ⟨0xab8967134052,0xab8967134052,0x208967134b5a,0x206789134b5a⟩,
  ⟨0xab8967134052,0xab8967134052,0xab8967134052,0x206789134b5a⟩,
  ⟨0xab8967234501,0x258967a34b01,0x258967a34b01,0x258967a34b01⟩,
  ⟨0xab8967234501,0xab6789134052,0xab6789234501,0xab6789234501⟩,
  ⟨0xab8967234501,0xab6789234501,0xab6789234501,0xab6789234501⟩,
  ⟨0xab8967452301,0x23896745ab01,0x23896745ab01,0x23896745ab01⟩,
  ⟨0xab8967452301,0xab8945672301,0xab8945672301,0xab8945672301⟩]

theorem shapes30_checked : shapes30.all (fun m => m.check 12) = true := by
  decide +kernel

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing
