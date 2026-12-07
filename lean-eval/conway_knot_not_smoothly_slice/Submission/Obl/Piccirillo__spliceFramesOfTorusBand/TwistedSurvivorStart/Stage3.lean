-- Adapted from LOT tree conway_knot_not_smoothly_slice, o148/x0353 at ecc2894,
-- Submission/Obl/Piccirillo__twistedClaspSurvivorToShearedBand/TwistedSurvivorStart/Stage3.lean.
-- Pickup polygons and individual separating axes from o132/x0289 at 27a098a.
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedSurvivorStart.Spatial.Groups

namespace Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedSurvivorStart

open FastPickup MeshCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 65536

open Spatial

private def initial : List ℕ := [261,263,265,266,267,269,270,271,274,275,276,277,280,281,282,284,285,286,288,289,291,292,295,2,5,8,10,13,16,19,29,32,34,37,40,43,48,52,57,60,64,67,69,72,77,81,82,83,84,85,86,88,91,94,97,102,105,108,112,114,116,119,121,122,125,128,131,138,152,157,164,169,174,178,179,180,186,199,201,203,206,208,210,212,214,217,219,221,223,224,227,231,233,235,238,240,242,243,244,247,257,259]

private def moves : List (FastPickup.Edit geometry) := [
  .rotate 1,
  .erase 264 ⟨[half0x10,half1x23,half3x9,half4x15,half5x10,half6x1,half7x7,half15x3,half21x8,half22x0,half23x8,half44x3],[(266,4),(64,8),(119,12),(261,1)]⟩,
  .rotate 2,
  .erase 268 ⟨[half0x3,half1x14,half2x5,half3x9,half5x20,half6x0,half14x8,half15x2,half19x1,half42x1],[(270,1),(266,7)]⟩,
  .rotate 2,
  .erase 272 ⟨[half1x12,half2x16,half4x17,half9x1,half25x0,half35x0],[(275,2),(270,7)]⟩,
  .erase 273 ⟨[half1x12,half2x7,half3x4,half4x11,half15x2,half24x2,half25x0,half35x0,half53x3],[(276,7),(16,12),(48,12),(77,12),(102,12),(108,13),(221,12),(227,13),(270,7)]⟩,
  .rotate 2,
  .erase 278 ⟨[half0x15,half1x20,half2x7,half7x6,half13x3,half19x1,half20x4,half23x9],[(281,1),(81,9),(108,8),(273,9),(276,0)]⟩,
  .erase 279 ⟨[half0x15,half1x7,half2x7,half7x2,half13x3,half19x2,half20x4,half23x9,half44x2,half65x0,half67x0],[(282,1),(108,8),(186,9),(273,9),(276,0)]⟩,
  .rotate 31,
  .erase 78 ⟨[half0x3,half1x7,half2x12,half4x1,half11x1,half13x3,half19x3,half20x2,half21x1,half23x3,half65x0],[(82,0),(97,7),(102,7),(108,6),(131,7),(227,7),(247,12),(273,6),(279,7),(72,7)]⟩,
  .rotate 65,
  .erase 283 ⟨[half0x39,half1x0,half4x0,half5x1,half6x14,half10x7,half20x11,half21x0,half23x9],[(285,14),(114,10),(138,12),(186,13),(217,11),(279,0)]⟩,
  .rotate 2,
  .erase 287 ⟨[half0x23,half1x10,half3x19,half4x21,half5x4,half7x3,half11x13,half20x7,half23x9,half55x1],[(289,0),(169,9),(285,1)]⟩,
  .rotate 1,
  .erase 290 ⟨[half0x10,half1x23,half3x8,half4x15,half5x11,half6x1,half7x7,half15x3,half23x9,half44x3],[(292,4),(64,8),(119,12),(266,11),(287,1)]⟩,
  .rotate 19,
  .erase 61 ⟨[half0x4,half1x14,half2x4,half3x14,half6x0,half10x2,half15x2,half19x1,half23x3,half27x0,half43x1,half52x0],[(67,2),(86,11),(91,13),(125,13),(206,12),(238,12),(242,10),(264,12),(290,12),(57,7)]⟩,
  .rotate 9,
  .erase 87 ⟨[half0x3,half1x19,half2x3,half3x13,half5x17,half6x0,half7x8,half13x3,half15x3,half43x1,half46x0],[(91,5),(125,9),(206,8),(238,8),(264,8),(290,8),(2,6),(34,6),(85,1)]⟩,
  .rotate 44,
  .erase 241 ⟨[half0x3,half1x18,half2x3,half3x10,half5x18,half6x0,half7x8,half13x3,half15x3,half43x1,half51x0],[(243,1),(264,11),(290,11),(2,7),(34,7),(87,7),(238,5)]⟩,
  .rotate 28,
  .erase 33 ⟨[half0x0,half1x28,half3x14,half5x16,half7x8,half11x10,half13x3,half38x0],[(37,1),(29,7)]⟩,
  .rotate 79,
  .erase 296 ⟨[half1x29,half2x6,half3x8,half5x15,half7x8,half11x10,half15x5,half79x0],[(5,1),(292,7)]⟩,
  .rotate 1]

theorem certificate2 : Checked geometry state2 state3 :=
  ⟨initial, moves, 0x9b773ceeaa009d4a89aa554a80041c42102100040926951242497e21291211092520092524, by rfl, by decide +kernel, by decide +kernel, by rfl, by rfl⟩

end Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedSurvivorStart
