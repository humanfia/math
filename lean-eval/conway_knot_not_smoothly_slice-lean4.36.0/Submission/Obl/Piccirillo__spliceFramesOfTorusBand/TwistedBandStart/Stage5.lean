-- Adapted from LOT tree conway_knot_not_smoothly_slice, o148/x0353 at ecc2894,
-- Submission/Obl/Piccirillo__twistedClaspSurvivorToShearedBand/TwistedBandStart/Stage5.lean.
-- Pickup polygons and individual separating axes from o132/x0289 at 27a098a.
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedBandStart.Spatial.Groups

namespace Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedBandStart

open FastPickup MeshCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 65536

open Spatial

private def initial : List ℕ := [408,410,415,416,417,418,419,423,424,425,427,430,432,436,8,17,30,43,50,62,69,73,80,86,91,105,113,120,128,137,143,151,157,161,168,177,194,254,262,268,274,284,291,299,307,315,322,328,331,337,342,355,358,366,375,382,388,394,401,405]

private def moves : List (FastPickup.Edit geometry) := [
  .rotate 59,
  .erase 406 ⟨[half1x61,half3x11,half4x19,half10x6,half13x12,half36x5],[(410,3),(30,12),(128,8),(168,8),(262,13),(274,13),(366,13),(401,1)]⟩,
  .rotate 1,
  .erase 411 ⟨[half1x41,half2x21,half5x22,half7x10,half13x12,half17x14,half61x13],[(416,1),(406,2)]⟩,
  .erase 412 ⟨[half1x35,half2x21,half5x22,half7x10,half13x7,half65x1],[(417,1),(73,6),(80,10),(128,6),(168,12),(274,6),(322,13),(328,6),(406,2)]⟩,
  .erase 413 ⟨[half1x34,half2x21,half3x0,half5x22,half7x11,half23x0,half29x1],[(418,1),(80,6),(128,6),(168,8),(274,6),(322,9),(406,2)]⟩,
  .erase 414 ⟨[half1x21,half2x21,half3x2,half5x22,half7x11,half13x4,half23x1],[(419,1),(80,8),(128,12),(168,12),(274,13),(322,13),(406,2)]⟩,
  .rotate 1,
  .erase 420 ⟨[half0x58,half2x13,half5x27,half7x11,half15x0,half17x6,half19x2,half22x3],[(424,2),(62,8),(414,0)]⟩,
  .rotate 12,
  .erase 63 ⟨[half0x40,half2x14,half3x0,half7x4,half8x9,half10x12,half12x12,half17x4,half21x4,half24x7,half61x7,half65x0],[(73,0),(113,9),(291,8),(331,7),(337,8),(420,8),(17,6),(50,2)]⟩,
  .rotate 28,
  .erase 332 ⟨[half0x43,half2x16,half3x0,half6x18,half7x4,half10x10,half21x4,half24x7,half61x8,half65x0],[(342,2),(17,7),(63,12),(113,10),(291,11),(328,0)]⟩,
  .rotate 5,
  .erase 376 ⟨[half0x38,half2x19,half6x18,half7x3,half10x10,half22x6,half24x7,half26x0,half74x2],[(388,2),(17,12),(113,10),(291,11),(366,0)]⟩,
  .rotate 6,
  .erase 421 ⟨[half0x58,half1x16,half2x12,half7x11,half17x6,half19x3],[(425,2),(63,8),(414,0)]⟩,
  .erase 422 ⟨[half0x58,half1x16,half6x16,half7x11,half15x1,half22x4,half57x2,half59x0,half61x8,half83x1],[(427,2),(63,8),(414,0)]⟩,
  .rotate 3,
  .erase 431 ⟨[half0x24,half1x41,half3x31,half4x24,half6x6,half7x25,half10x6,half13x8,half14x5,half24x1,half25x11],[(8,1),(430,6)]⟩,
  .rotate 47,
  .erase 428 ⟨[half0x29,half1x41,half3x31,half4x24,half7x25,half8x5,half25x11],[(8,1),(355,9),(427,1)]⟩,
  .erase 429 ⟨[half0x38,half3x15,half12x8,half16x17,half21x4,half23x6,half56x2,half60x5,half61x4],[(17,3),(151,9),(427,6)]⟩,
  .rotate 35,
  .erase 356 ⟨[half1x44,half3x23,half7x24,half10x5,half23x8,half56x2],[(366,3),(401,13),(30,12),(43,10),(342,1)]⟩,
  .rotate 9,
  .erase 426 ⟨[half0x38,half3x15,half12x10,half16x18,half21x4,half23x6,half56x2,half61x4,half80x4],[(17,3),(50,8),(151,11),(342,9),(422,6)]⟩,
  .rotate 38,
  .erase 389 ⟨[half0x38,half3x15,half5x14,half12x7,half16x14,half21x1,half23x5,half25x7,half56x2,half60x6,half61x5],[(401,0),(376,3)]⟩,
  .rotate 6]

theorem certificate4 : Checked geometry state4 state5 :=
  ⟨initial, moves, 0x114b8f85220410408040480042090408080808100410404000000000000004000201022080820101020200084102204004080040020100, by rfl, by decide +kernel, by decide +kernel, by rfl, by rfl⟩

end Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedBandStart
