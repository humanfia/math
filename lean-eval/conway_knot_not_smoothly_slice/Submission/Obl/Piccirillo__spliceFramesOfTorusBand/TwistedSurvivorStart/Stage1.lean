-- Adapted from LOT tree conway_knot_not_smoothly_slice, o148/x0353 at ecc2894,
-- Submission/Obl/Piccirillo__twistedClaspSurvivorToShearedBand/TwistedSurvivorStart/Stage1.lean.
-- Pickup polygons and individual separating axes from o132/x0289 at 27a098a.
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedSurvivorStart.Spatial.Groups

namespace Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedSurvivorStart

open FastPickup MeshCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 65536

open Spatial

private def initial : List ℕ := [0,1,2,3,6,7,8,9,11,12,14,15,17,18,20,24,25,26,27,30,31,32,34,35,38,39,40,41,44,45,46,49,50,51,53,55,56,58,59,62,63,65,66,68,69,70,73,74,75,79,80,81,82,83,84,85,86,88,89,92,93,94,95,98,99,100,103,104,105,106,109,110,111,113,114,115,117,118,120,121,122,123,126,127,128,129,132,133,134,139,140,141,146,147,148,149,150,151,153,154,158,159,160,161,165,166,167,168,170,171,175,176,177,178,179,180,181,187,188,191,192,194,195,196,197,198,200,201,202,204,205,207,208,209,211,212,213,215,216,218,219,220,222,223,224,225,228,229,230,232,233,234,236,237,239,240,242,243,244,245,248,251,253,254,255,256,258,259,260,262,263,265,266,267,269,270,271,274,275,276,277,280,281,282,284,285,286,288,289,291,292,293]

private def moves : List (FastPickup.Edit geometry) := [
  .rotate 191,
  .erase 294 ⟨[half1x30,half3x8,half5x21,half7x11,half35x1],[(1,6),(292,5)]⟩,
  .erase 295 ⟨[half1x32,half3x8],[(2,5),(292,1)]⟩,
  .rotate 2,
  .erase 4 ⟨[half0x11,half1x23,half2x2,half3x16,half4x15,half6x1,half21x14,half22x7],[(7,1),(2,4)]⟩,
  .erase 5 ⟨[half0x11,half1x22,half2x2,half3x16,half4x15,half6x5,half8x0,half14x1,half21x7,half22x7,half23x1,half29x0],[(8,1),(2,0)]⟩,
  .rotate 2,
  .erase 10 ⟨[half0x36,half1x0,half4x6,half5x1,half6x18,half12x11,half18x4,half20x8,half22x7,half23x0],[(12,3),(114,11),(216,10),(8,0)]⟩,
  .rotate 1,
  .erase 13 ⟨[half0x28,half1x0,half2x19,half5x25,half6x12,half22x7,half69x0],[(15,0),(10,16)]⟩,
  .rotate 1,
  .erase 16 ⟨[half0x22,half1x20,half2x7,half3x0,half4x9,half5x15,half7x5,half20x0,half22x7],[(18,0),(13,1)]⟩,
  .rotate 2,
  .erase 21 ⟨[half1x25,half2x14,half4x17,half11x9,half15x9,half25x1],[(25,1),(18,4)]⟩,
  .erase 22 ⟨[half1x12,half2x14,half4x17,half11x6,half15x3,half18x0,half25x1,half87x0],[(26,1),(18,4)]⟩,
  .erase 23 ⟨[half1x8,half2x14,half3x1,half4x17,half11x6,half13x1,half18x0,half25x1],[(27,14),(146,12),(192,13),(18,4)]⟩,
  .rotate 1,
  .erase 28 ⟨[half0x32,half1x8,half2x1,half3x7,half5x13,half13x1,half14x9],[(31,0),(23,16)]⟩,
  .erase 29 ⟨[half0x8,half1x8,half3x7,half5x13,half10x3,half11x6,half13x1,half14x9,half18x3],[(32,0),(85,13),(243,12),(23,16)]⟩,
  .rotate 3,
  .erase 36 ⟨[half0x11,half1x23,half3x15,half4x15,half6x1,half15x3,half21x13,half22x6,half23x2,half44x0],[(39,1),(34,4)]⟩,
  .erase 37 ⟨[half0x12,half1x22,half3x15,half4x15,half5x5,half6x4,half8x0,half14x1,half15x3,half21x6,half22x6,half23x2,half29x0],[(40,1),(34,0)]⟩,
  .rotate 2,
  .erase 42 ⟨[half0x36,half1x0,half4x5,half5x1,half6x17,half12x11,half14x3,half18x4,half20x8,half22x6,half23x2],[(45,3),(114,11),(216,10),(40,0)]⟩,
  .erase 43 ⟨[half0x36,half1x0,half4x1,half5x1,half6x17,half12x8,half13x0,half14x3,half20x8,half22x6,half23x2],[(46,14),(114,9),(216,8),(29,13),(40,0)]⟩,
  .rotate 1,
  .erase 47 ⟨[half0x23,half1x7,half2x15,half4x1,half5x24,half6x9,half11x5,half13x3,half19x3,half20x1,half22x6,half23x2,half51x2],[(50,0),(43,16)]⟩,
  .erase 48 ⟨[half0x21,half1x7,half2x7,half4x1,half5x17,half11x5,half12x3,half13x3,half18x1,half19x3,half20x1,half22x6,half23x2,half65x0],[(51,0),(43,18)]⟩,
  .rotate 2,
  .erase 54 ⟨[half1x31,half2x9,half7x0,half24x2,half34x0,half39x0],[(56,1),(51,6)]⟩,
  .rotate 1,
  .erase 57 ⟨[half0x1,half1x12,half2x5,half4x14,half6x10,half8x4,half12x9,half15x2,half24x1,half25x0],[(59,4),(270,10),(271,9),(54,0)]⟩,
  .rotate 1,
  .erase 60 ⟨[half0x4,half1x14,half2x5,half3x14,half5x19,half6x0,half14x7,half15x2,half19x1,half27x0,half42x0,half43x1],[(63,6),(57,5)]⟩,
  .rotate 1,
  .erase 64 ⟨[half0x4,half1x28,half2x4,half3x14,half4x10,half6x0,half7x9,half10x2,half15x4,half45x0],[(66,2),(86,13),(89,7),(123,7),(207,7),(239,7),(242,12),(265,7),(291,7),(2,6),(34,6),(60,7)]⟩,
  .rotate 1,
  .erase 67 ⟨[half0x11,half1x22,half3x17,half4x20,half5x6,half6x1,half8x0,half11x11,half14x1,half21x5,half22x5,half23x3,half29x0],[(69,1),(64,0)]⟩,
  .rotate 2,
  .erase 71 ⟨[half0x36,half1x0,half4x4,half5x1,half6x16,half12x11,half14x4,half18x4,half20x8,half22x5,half23x3],[(74,3),(114,11),(216,10),(69,0)]⟩,
  .erase 72 ⟨[half0x36,half1x0,half4x1,half5x1,half6x16,half12x7,half13x0,half14x4,half20x8,half22x5,half23x3],[(75,14),(114,9),(216,8),(29,13),(69,0)]⟩,
  .rotate 1,
  .erase 76 ⟨[half0x23,half1x7,half2x15,half4x1,half5x24,half6x8,half11x4,half13x4,half19x3,half20x1,half22x5,half23x3,half51x2],[(80,0),(72,16)]⟩,
  .erase 77 ⟨[half0x20,half1x7,half2x7,half4x1,half5x17,half11x4,half12x2,half13x3,half18x1,half19x3,half20x2,half22x5,half23x3,half65x0],[(81,0),(72,18)]⟩,
  .rotate 8,
  .erase 90 ⟨[half0x11,half1x23,half3x13,half4x15,half6x1,half7x7,half15x3,half21x12,half22x4,half23x4,half44x1],[(93,1),(64,9),(88,4)]⟩,
  .erase 91 ⟨[half0x13,half1x22,half3x13,half4x15,half5x7,half6x3,half7x7,half8x0,half14x1,half15x3,half21x4,half22x4,half23x4,half29x0],[(94,1),(88,0)]⟩,
  .rotate 2,
  .erase 96 ⟨[half0x36,half1x0,half4x3,half5x1,half6x15,half12x11,half14x5,half18x4,half20x8,half22x4,half23x4],[(99,3),(114,11),(216,10),(94,0)]⟩,
  .erase 97 ⟨[half0x36,half1x0,half4x1,half5x1,half6x15,half12x6,half13x0,half14x5,half20x8,half22x4,half23x4],[(100,14),(114,9),(216,8),(29,13),(94,0)]⟩,
  .rotate 1,
  .erase 101 ⟨[half0x23,half1x7,half2x15,half4x1,half5x24,half6x7,half11x3,half13x5,half19x3,half20x1,half22x4,half23x3,half51x2],[(104,0),(97,16)]⟩,
  .erase 102 ⟨[half0x19,half1x7,half2x7,half4x1,half5x17,half11x3,half12x1,half13x3,half18x1,half19x3,half20x2,half22x4,half23x4,half65x0],[(105,0),(81,10),(97,18)]⟩,
  .rotate 2,
  .erase 107 ⟨[half0x2,half1x30,half2x11,half3x2,half4x11,half5x15,half9x2,half11x8,half15x5,half24x1,half38x1,half46x0],[(110,1),(222,7),(105,6)]⟩,
  .erase 108 ⟨[half0x3,half1x16,half2x11,half3x1,half4x11,half5x15,half14x2,half15x3,half17x1,half19x4,half24x1,half35x0,half37x0,half38x1,half53x2],[(111,1),(220,11),(245,11),(16,13),(83,10),(105,6)]⟩,
  .rotate 1,
  .erase 112 ⟨[half0x30,half1x4,half2x18,half3x0,half5x23,half7x3,half10x9,half15x1,half16x0,half51x1,half64x0],[(114,1),(218,11),(13,11),(108,0)]⟩,
  .rotate 2,
  .erase 116 ⟨[half0x34,half2x2,half3x3,half4x13,half5x1,half6x19,half12x11,half22x8,half52x2,half53x0],[(118,0),(215,9),(114,3)]⟩,
  .rotate 1,
  .erase 119 ⟨[half0x5,half1x11,half2x2,half3x18,half4x19,half10x1,half11x12,half55x0],[(121,3),(126,13),(205,12),(211,11),(237,12),(263,12),(289,12),(5,13),(37,13),(67,13),(91,13),(116,1)]⟩,
  .rotate 3,
  .erase 124 ⟨[half0x11,half1x23,half3x12,half4x15,half6x1,half7x7,half15x3,half21x11,half22x3,half23x5,half44x2],[(127,1),(64,9),(119,13),(122,7)]⟩,
  .erase 125 ⟨[half0x14,half1x22,half3x12,half4x15,half5x8,half6x2,half7x7,half8x0,half14x1,half15x3,half21x3,half22x3,half23x5,half29x0],[(128,1),(119,13),(122,0)]⟩,
  .rotate 2,
  .erase 130 ⟨[half0x36,half1x0,half4x2,half5x1,half6x14,half12x11,half14x6,half18x4,half20x8,half22x3,half23x5],[(133,3),(216,10),(114,11),(128,0)]⟩,
  .erase 131 ⟨[half0x36,half1x0,half4x0,half5x1,half6x14,half12x5,half13x0,half14x6,half20x8,half22x3,half23x5],[(134,14),(216,8),(29,13),(114,9),(128,0)]⟩,
  .rotate 1,
  .erase 135 ⟨[half0x23,half1x7,half2x15,half4x0,half5x24,half6x6,half11x2,half13x6,half19x3,half20x1,half22x3,half23x3,half51x2],[(140,0),(131,16)]⟩,
  .erase 136 ⟨[half0x18,half1x7,half2x7,half4x0,half5x17,half11x2,half12x0,half13x3,half18x1,half19x3,half20x3,half22x3,half23x5,half65x0],[(141,0),(81,10),(108,9),(131,18)]⟩,
  .rotate 1,
  .erase 142 ⟨[half0x7,half1x27,half2x10,half3x4,half4x16,half5x14,half12x4,half13x3,half15x3,half21x16],[(147,3),(192,11),(18,7),(23,10),(136,1)]⟩]

theorem certificate0 : Checked geometry state0 state1 :=
  ⟨initial, moves, 0x3b773ceedde93db773ddbbb77d983f8de3c6fc3873cf6ee79cf37f8e76cdae73cdcf16dbcf, by rfl, by decide +kernel, by decide +kernel, by rfl, by rfl⟩

end Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedSurvivorStart
