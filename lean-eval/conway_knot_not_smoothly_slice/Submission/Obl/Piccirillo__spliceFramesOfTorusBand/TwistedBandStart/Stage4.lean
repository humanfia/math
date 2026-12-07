-- Adapted from LOT tree conway_knot_not_smoothly_slice, o148/x0353 at ecc2894,
-- Submission/Obl/Piccirillo__twistedClaspSurvivorToShearedBand/TwistedBandStart/Stage4.lean.
-- Pickup polygons and individual separating axes from o132/x0289 at 27a098a.
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedBandStart.Spatial.Groups

namespace Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedBandStart

open FastPickup MeshCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 65536

open Spatial

private def initial : List ℕ := [298,301,302,308,309,310,311,312,313,316,317,318,323,324,325,326,327,329,330,333,334,338,339,340,341,343,348,349,350,351,353,354,357,358,359,367,368,369,370,371,372,373,374,377,378,383,384,385,386,387,390,391,395,396,397,398,402,403,404,405,407,409,410,415,416,417,418,419,423,424,425,427,430,432,436,8,17,30,43,50,62,69,73,80,86,90,98,105,113,120,128,137,143,151,157,161,168,177,194,254,262,268,274,284,291]

private def moves : List (FastPickup.Edit geometry) := [
  .erase 299 ⟨[half0x66,half3x17,half14x11,half20x17],[(302,0),(98,6),(105,6),(291,3)]⟩,
  .rotate 1,
  .erase 303 ⟨[half0x40,half1x14,half3x23,half5x23,half7x15,half13x5,half17x8,half54x0,half55x3,half63x2],[(309,0),(299,1)]⟩,
  .erase 304 ⟨[half0x38,half1x14,half2x0,half3x23,half5x23,half7x15,half13x5,half17x8,half54x0,half55x3,half63x2],[(310,0),(299,1)]⟩,
  .erase 305 ⟨[half0x35,half1x14,half2x0,half3x23,half5x13,half6x8,half7x15,half13x5,half17x8,half54x0,half55x3,half63x2],[(311,0),(299,1)]⟩,
  .erase 306 ⟨[half0x26,half1x14,half2x4,half3x23,half6x12,half7x15,half13x5,half14x5,half16x11,half17x8,half54x0,half63x2,half77x0],[(312,0),(299,1)]⟩,
  .erase 307 ⟨[half0x21,half1x14,half2x4,half3x23,half6x11,half7x15,half13x5,half14x5,half16x11,half17x8,half54x0,half63x2,half77x0],[(313,0),(299,1)]⟩,
  .rotate 78,
  .erase 91 ⟨[half0x22,half1x13,half2x1,half3x23,half6x10,half13x4,half14x5,half16x12,half17x8,half54x1,half55x2],[(105,1),(151,11),(254,10),(299,9),(86,0)]⟩,
  .rotate 21,
  .erase 314 ⟨[half1x60,half3x17,half7x22,half9x12,half11x12,half22x4,half37x3,half45x1],[(317,0),(177,11),(307,1)]⟩,
  .erase 315 ⟨[half1x60,half3x15,half4x11,half7x22,half9x12,half20x2,half22x4,half23x4,half25x9,half28x2,half37x1,half43x4,half56x0,half57x4,half88x0],[(318,3),(80,7),(86,7),(137,6),(307,1)]⟩,
  .rotate 1,
  .erase 319 ⟨[half1x66,half2x15,half3x12,half5x26,half10x7,half17x15,half22x8,half63x6,half80x2],[(324,1),(315,2)]⟩,
  .erase 320 ⟨[half1x64,half2x15,half5x26,half10x7,half17x13,half22x8,half23x2,half56x0,half63x6,half82x0],[(325,1),(315,2)]⟩,
  .erase 321 ⟨[half1x48,half2x15,half5x23,half10x7,half13x8,half20x2,half22x8,half60x0,half61x11,half82x0],[(326,1),(372,9),(73,8),(315,2)]⟩,
  .erase 322 ⟨[half1x47,half2x15,half4x11,half5x23,half10x7,half13x8,half20x2,half22x6,half60x0,half61x11,half80x2,half82x0],[(327,1),(372,7),(73,7),(315,2)]⟩,
  .rotate 1,
  .erase 328 ⟨[half0x32,half1x39,half2x21,half3x0,half4x17,half5x10,half15x5,half16x7,half42x1,half75x0],[(330,1),(73,12),(168,8),(322,0)]⟩,
  .rotate 1,
  .erase 331 ⟨[half0x43,half1x31,half2x29,half3x0,half4x29,half7x4,half9x2,half11x2,half41x0],[(334,1),(328,0)]⟩,
  .rotate 1,
  .erase 335 ⟨[half0x51,half1x9,half2x21,half4x12,half6x20,half7x5,half8x12,half9x0,half11x0,half35x3,half50x1,half70x1],[(339,1),(331,0)]⟩,
  .erase 336 ⟨[half0x51,half2x19,half4x6,half6x18,half7x5,half8x12,half9x0,half11x0,half21x4,half24x8,half35x3,half64x0,half73x1],[(340,2),(113,8),(291,9),(331,0)]⟩,
  .erase 337 ⟨[half0x51,half2x16,half4x6,half6x18,half7x5,half9x1,half10x10,half21x4,half24x7,half35x3,half61x8],[(341,2),(17,7),(62,7),(113,8),(291,9),(331,0)]⟩,
  .rotate 2,
  .erase 344 ⟨[half0x62,half1x8,half3x20,half5x30,half12x13,half16x14,half17x5,half21x1,half58x1,half61x7],[(349,0),(341,1)]⟩,
  .erase 345 ⟨[half0x52,half1x8,half2x10,half3x20,half5x19,half16x14,half17x5,half21x4,half22x2,half29x5,half56x3,half57x1,half61x7],[(350,0),(341,1)]⟩,
  .erase 346 ⟨[half0x49,half1x8,half2x9,half3x20,half5x19,half16x15,half17x5,half21x4,half29x5,half56x3,half61x7],[(351,0),(341,1)]⟩,
  .rotate 1,
  .erase 352 ⟨[half0x36,half1x33,half3x19,half4x18,half6x7,half16x14,half21x5,half23x7,half55x1],[(354,0),(346,1)]⟩,
  .rotate 82,
  .erase 347 ⟨[half0x36,half1x8,half3x20,half6x7,half16x16,half17x3,half21x4,half29x5,half54x2,half56x3,half61x7],[(354,0),(50,7),(341,1)]⟩,
  .rotate 81,
  .erase 342 ⟨[half0x36,half3x18,half6x7,half16x17,half17x2,half21x4,half56x3,half61x7],[(354,0),(427,13),(50,7),(62,7),(337,3)]⟩,
  .rotate 1,
  .erase 355 ⟨[half0x27,half1x44,half3x34,half7x24,half25x12],[(358,0),(430,13),(43,11),(342,1)]⟩,
  .rotate 2,
  .erase 360 ⟨[half1x65,half3x15,half9x14,half10x5,half23x6,half29x3,half36x4,half56x1],[(368,3),(358,1)]⟩,
  .erase 361 ⟨[half1x65,half3x14,half10x5,half20x2,half23x5,half36x4,half53x1,half56x1],[(369,3),(358,1)]⟩,
  .erase 362 ⟨[half1x65,half3x13,half10x5,half14x3,half23x5,half36x4,half38x2,half56x1,half84x0],[(370,3),(358,1)]⟩,
  .erase 363 ⟨[half0x9,half1x64,half2x8,half3x10,half5x12,half10x5,half14x4,half20x6,half36x4,half38x4,half42x0,half84x0],[(371,1),(358,2)]⟩,
  .erase 364 ⟨[half0x13,half1x56,half2x8,half5x12,half10x5,half13x12,half16x5,half20x4,half36x4,half38x1,half42x0,half60x4,half84x0],[(372,1),(80,9),(358,2)]⟩,
  .erase 365 ⟨[half0x13,half1x53,half2x8,half5x12,half10x5,half13x12,half16x6,half36x4,half42x0,half80x2,half84x0],[(373,1),(80,10),(322,11),(358,2)]⟩,
  .erase 366 ⟨[half0x13,half1x42,half2x8,half4x22,half5x12,half7x9,half10x5,half13x8,half15x6,half16x7,half17x10,half36x4,half42x0,half43x3],[(374,1),(405,11),(358,2)]⟩,
  .rotate 1,
  .erase 375 ⟨[half0x38,half1x38,half2x31,half4x18,half26x0],[(378,1),(17,10),(366,0)]⟩,
  .rotate 1,
  .erase 379 ⟨[half0x44,half1x17,half2x27,half4x30,half6x22,half7x3,half10x10],[(384,1),(375,0)]⟩,
  .erase 380 ⟨[half0x44,half1x12,half2x21,half4x12,half6x21,half7x3,half10x10,half34x1,half68x0],[(385,1),(375,0)]⟩,
  .erase 381 ⟨[half0x44,half1x9,half2x21,half4x12,half6x21,half7x3,half10x10,half34x1,half68x0],[(386,1),(375,0)]⟩,
  .erase 382 ⟨[half0x44,half2x19,half4x11,half6x20,half7x3,half10x10,half24x7,half64x1],[(387,2),(113,12),(291,13),(375,0)]⟩,
  .rotate 1,
  .erase 388 ⟨[half0x68,half3x15,half5x30,half14x11,half20x15,half21x1,half24x7],[(391,0),(382,3)]⟩,
  .rotate 1,
  .erase 392 ⟨[half0x53,half2x8,half3x21,half5x28,half13x3,half16x14,half17x7,half19x0,half21x0,half61x5],[(396,0),(388,1)]⟩,
  .erase 393 ⟨[half0x47,half3x21,half5x19,half6x14,half13x3,half16x14,half17x7,half19x0,half21x0,half61x5],[(397,0),(388,1)]⟩,
  .erase 394 ⟨[half0x38,half3x21,half5x19,half13x3,half16x14,half17x6,half19x0,half21x0,half23x8,half61x5],[(398,0),(388,1)]⟩,
  .rotate 1,
  .erase 399 ⟨[half0x25,half1x41,half3x30,half6x6,half7x25,half10x6,half13x9,half14x5,half24x2,half32x0],[(403,0),(394,1)]⟩,
  .erase 400 ⟨[half0x23,half1x41,half3x28,half6x5,half7x25,half10x6,half13x9,half14x5,half24x2,half32x0],[(404,0),(394,1)]⟩,
  .erase 401 ⟨[half0x20,half1x41,half3x27,half6x5,half7x26,half8x4,half10x6,half13x9,half14x5,half24x3],[(405,0),(394,1)]⟩,
  .rotate 2,
  .erase 408 ⟨[half1x69,half2x15,half4x19,half10x7,half21x13,half39x2],[(410,1),(128,8),(274,9),(405,2)]⟩]

theorem certificate3 : Checked geometry state3 state4 :=
  ⟨initial, moves, 0x114b8f86bc78cf867f80e6f0bc66f873f06408100410404000000000000004000201022080820101020204044102204004080040020100, by rfl, by decide +kernel, by decide +kernel, by rfl, by rfl⟩

end Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedBandStart
