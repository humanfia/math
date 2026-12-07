-- Adapted from LOT tree conway_knot_not_smoothly_slice, o148/x0353 at ecc2894,
-- Submission/Obl/Piccirillo__twistedClaspSurvivorToShearedBand/TwistedBandStart/Stage1.lean.
-- Pickup polygons and individual separating axes from o132/x0289 at 27a098a.
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedBandStart.Spatial.Groups

namespace Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedBandStart

open FastPickup MeshCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 65536

open Spatial

private def initial : List ℕ := [0,1,2,3,9,10,11,12,13,14,18,19,22,23,25,26,27,31,32,37,38,39,40,41,42,44,45,51,52,53,54,56,57,58,64,65,66,67,68,70,71,74,75,76,81,82,83,84,85,87,88,92,93,94,99,100,101,102,103,106,107,108,114,115,116,117,118,119,121,122,129,130,131,132,133,134,135,138,139,140,144,145,146,147,152,153,154,155,156,158,159,162,163,164,169,170,171,172,173,178,179,180,181,182,195,196,197,198,199,200,201,202,203,204,210,211,212,213,223,224,225,226,227,228,229,230,231,232,234,235,241,242,243,244,245,246,249,250,251,255,256,257,258,263,264,265,266,267,269,270,275,276,277,278,281,282,283,285,286,292,293,294,295,296,297,300,301,302,308,309,310,311,312,313,316,317,318,323,324,325,326,327,329,330,333,334,338,339,340,341,343,348,349,350,351,353,354,357,358,359,367,368,369,370,371,372,373,374,377,378,383,384,385,386,387,390,391,395,396,397,398,402,403,404,405,407,409,410,415,416,417,418,419,423,424,425,427,430,432,433]

private def moves : List (FastPickup.Edit geometry) := [
  .rotate 239,
  .erase 434 ⟨[half0x24,half1x55,half2x2,half3x28,half4x31,half5x6,half7x23,half8x4,half23x9,half35x6],[(1,7),(432,1)]⟩,
  .erase 435 ⟨[half0x27,half1x54,half2x2,half3x31,half4x31,half5x6,half7x23,half12x5],[(2,1),(432,2)]⟩,
  .erase 436 ⟨[half0x28,half1x42,half3x32,half4x24,half5x7,half6x6,half7x25,half10x6,half13x8,half52x0,half53x0],[(3,1),(432,7)]⟩,
  .rotate 1,
  .erase 4 ⟨[half0x38,half1x27,half3x25,half4x12,half5x18,half12x8,half16x15,half20x14,half54x2],[(10,1),(436,0)]⟩,
  .erase 5 ⟨[half0x38,half1x19,half3x23,half4x5,half5x18,half7x15,half12x8,half13x5,half16x14,half18x11,half20x14,half23x10,half54x2,half57x1],[(11,1),(436,0)]⟩,
  .erase 6 ⟨[half0x38,half1x11,half3x17,half4x3,half5x18,half12x8,half13x3,half16x14,half18x11,half19x0,half20x14,half21x2,half23x8,half54x2,half56x4,half58x1,half59x1,half61x6],[(12,1),(436,0)]⟩,
  .erase 7 ⟨[half0x38,half1x7,half3x17,half4x3,half5x18,half12x8,half16x14,half17x2,half18x11,half20x14,half21x2,half25x8,half54x2,half56x3,half58x1,half60x6,half61x6],[(13,1),(436,0)]⟩,
  .erase 8 ⟨[half0x38,half1x3,half3x15,half4x7,half5x18,half7x8,half12x8,half13x1,half16x17,half17x1,half18x11,half20x14,half21x3,half25x6,half60x5,half63x3],[(14,3),(436,0)]⟩,
  .rotate 1,
  .erase 15 ⟨[half0x68,half1x3,half2x18,half4x11,half6x18,half7x4,half13x1,half17x1,half21x4,half65x0,half72x1],[(19,0),(65,12),(8,2)]⟩,
  .rotate 1,
  .erase 20 ⟨[half0x48,half1x13,half2x24,half4x12,half5x9,half6x21,half7x4,half8x12,half34x1,half66x0],[(23,0),(15,1)]⟩,
  .rotate 1,
  .erase 24 ⟨[half0x39,half1x35,half2x30,half4x11,half22x12,half24x12,half32x3,half40x2,half68x1],[(26,0),(20,1)]⟩,
  .rotate 228,
  .erase 21 ⟨[half0x39,half1x13,half2x24,half4x18,half5x9,half6x19,half7x4,half10x11,half24x10,half48x2,half65x0,half70x2,half74x3],[(26,0),(15,1)]⟩,
  .rotate 227,
  .erase 16 ⟨[half0x39,half1x3,half2x18,half4x11,half5x11,half6x19,half7x4,half9x0,half10x11,half13x1,half17x1,half21x4,half37x0,half48x2,half65x0,half72x1,half74x3],[(26,0),(65,12),(8,2)]⟩,
  .erase 17 ⟨[half0x38,half1x3,half2x18,half4x11,half5x11,half6x19,half7x8,half10x11,half13x1,half17x1,half21x4,half72x1,half74x3],[(27,0),(65,8),(8,2)]⟩,
  .rotate 1,
  .erase 28 ⟨[half0x25,half1x42,half2x21,half4x16,half11x3,half15x7,half16x7,half19x8,half21x12,half43x3,half76x2],[(32,0),(17,1)]⟩,
  .rotate 1,
  .erase 33 ⟨[half0x9,half1x58,half2x21,half3x8,half4x1,half5x23,half11x7,half14x5,half16x0,half18x5,half21x9,half25x3,half60x4,half62x1,half78x0],[(38,0),(28,1)]⟩,
  .erase 34 ⟨[half0x7,half1x58,half2x20,half3x8,half4x1,half5x23,half11x7,half14x3,half16x0,half18x4,half21x9,half25x4,half38x1,half43x3,half60x4,half76x1,half80x3],[(39,0),(28,1)]⟩,
  .erase 35 ⟨[half0x4,half1x58,half2x15,half3x8,half4x7,half5x23,half6x1,half8x2,half14x2,half16x3,half18x3,half21x12,half25x4,half60x0,half82x2],[(40,2),(28,1)]⟩,
  .erase 36 ⟨[half0x4,half1x58,half2x11,half3x8,half4x10,half5x23,half6x1,half10x6,half14x2,half16x4,half18x3,half25x4,half60x0,half82x2,half84x1],[(41,2),(28,1)]⟩,
  .rotate 220,
  .erase 29 ⟨[half0x9,half1x42,half2x11,half4x16,half5x10,half10x6,half11x3,half15x7,half16x7,half43x3,half76x2,half88x1],[(41,2),(405,8),(17,1)]⟩,
  .erase 30 ⟨[half0x9,half1x42,half2x7,half4x16,half5x10,half10x5,half11x3,half13x8,half15x7,half16x8,half43x2,half88x1],[(42,2),(358,8),(405,8),(17,1)]⟩,
  .rotate 1,
  .erase 43 ⟨[half0x16,half1x46,half3x15,half4x28,half5x6,half7x23,half9x10,half10x3,half11x10,half47x0],[(45,1),(357,6),(358,6),(30,3)]⟩,
  .rotate 1,
  .erase 46 ⟨[half0x34,half1x42,half3x35,half4x28,half6x7,half7x22,half13x8,half33x1],[(52,1),(43,0)]⟩,
  .erase 47 ⟨[half0x34,half1x32,half3x17,half4x20,half6x7,half7x16,half12x9,half16x12,half21x5,half55x0],[(53,1),(351,6),(353,6),(43,0)]⟩,
  .erase 48 ⟨[half0x34,half1x30,half3x17,half4x15,half6x8,half7x16,half12x9,half16x14,half19x3,half21x5,half55x0,half61x9,half79x1],[(54,1),(43,0)]⟩,
  .rotate 1,
  .erase 55 ⟨[half0x53,half1x10,half2x10,half3x17,half4x3,half5x24,half6x15,half16x14,half17x7,half19x0,half21x2,half22x2,half58x1,half61x8,half81x0],[(57,1),(348,7),(48,0)]⟩,
  .rotate 213,
  .erase 49 ⟨[half0x34,half1x10,half3x17,half4x3,half6x8,half12x9,half16x14,half19x0,half21x2,half22x1,half23x7,half28x1,half29x6,half54x3,half55x0,half58x2,half61x8],[(57,1),(350,7),(351,7),(43,0)]⟩,
  .erase 50 ⟨[half0x34,half1x8,half3x17,half4x3,half6x8,half12x9,half16x14,half21x2,half22x1,half28x1,half29x5,half54x4,half59x0,half61x7,half63x4,half82x3],[(58,1),(195,12),(343,7),(427,12),(43,0)]⟩,
  .rotate 1,
  .erase 59 ⟨[half0x70,half1x4,half2x15,half3x15,half5x31,half21x4],[(65,3),(340,6),(341,6),(50,0)]⟩,
  .erase 60 ⟨[half0x69,half1x4,half2x15,half5x21,half7x7,half10x13,half11x0,half12x14,half13x2,half21x4,half45x0,half61x7],[(66,0),(340,7),(341,7),(17,12),(50,2)]⟩,
  .erase 61 ⟨[half0x65,half1x8,half2x15,half4x6,half5x14,half6x17,half7x6,half10x13,half11x1,half21x4,half61x7,half63x4],[(67,0),(338,7),(419,12),(17,8),(50,2)]⟩,
  .erase 62 ⟨[half0x50,half1x8,half2x15,half4x6,half5x8,half6x17,half7x5,half9x1,half10x12,half11x1,half21x4,half35x3,half51x2,half61x7,half63x4],[(68,0),(334,7),(419,12),(423,7),(17,6),(50,2)]⟩,
  .rotate 1,
  .erase 69 ⟨[half0x42,half1x32,half2x29,half3x0,half4x30,half7x4,half9x2,half40x1],[(71,0),(62,1)]⟩,
  .rotate 1,
  .erase 72 ⟨[half0x32,half1x40,half2x26,half3x0,half4x18,half15x5,half21x11,half42x1,half43x2,half75x0],[(75,0),(69,1)]⟩,
  .erase 73 ⟨[half0x31,half1x40,half2x21,half3x0,half4x16,half15x5,half16x6,half18x7,half21x11,half42x1,half73x1],[(76,0),(329,10),(69,1)]⟩,
  .rotate 1,
  .erase 77 ⟨[half0x13,half1x49,half2x21,half3x7,half4x1,half5x21,half6x6,half14x5,half18x5,half20x5,half21x9,half24x11,half60x4,half62x0,half82x1],[(82,0),(324,6),(73,1)]⟩,
  .erase 78 ⟨[half0x8,half1x49,half2x21,half3x7,half4x1,half5x23,half16x0,half18x3,half21x9,half22x8,half25x2,half60x3,half80x0,half81x1,half84x2],[(83,0),(323,7),(324,7),(73,1)]⟩,
  .erase 79 ⟨[half0x0,half1x49,half2x17,half3x7,half4x10,half5x23,half8x1,half14x1,half16x1,half18x1,half20x2,half21x11,half22x8,half60x3,half61x10],[(84,2),(318,7),(372,12),(73,1)]⟩,
  .erase 80 ⟨[half0x0,half1x49,half2x14,half3x7,half4x13,half5x23,half6x0,half10x4,half14x1,half16x0,half18x1,half20x2,half21x11,half28x5,half60x3],[(85,2),(317,7),(318,8),(371,6),(372,12),(73,1)]⟩,
  .rotate 1,
  .erase 86 ⟨[half0x5,half1x59,half3x17,half5x5,half7x22,half9x12,half10x2,half11x11,half22x3,half23x5,half37x3,half44x0],[(88,1),(80,3)]⟩,
  .rotate 1,
  .erase 89 ⟨[half0x22,half1x45,half2x3,half3x29,half4x27,half5x1,half6x10,half8x3,half13x9,half42x0],[(93,1),(311,7),(86,0)]⟩,
  .erase 90 ⟨[half0x22,half1x42,half2x1,half3x29,half4x19,half5x5,half6x10,half7x22,half8x3,half13x10],[(94,1),(310,7),(86,0)]⟩,
  .rotate 1,
  .erase 95 ⟨[half0x38,half1x18,half2x1,half3x24,half4x2,half5x22,half6x10,half7x17,half12x6,half13x6,half17x8,half22x0,half57x0],[(100,1),(308,7),(309,7),(90,0)]⟩,
  .erase 96 ⟨[half0x38,half1x15,half2x1,half3x23,half5x22,half6x10,half7x15,half12x6,half13x5,half17x8,half18x10,half19x1,half22x0,half63x2],[(101,1),(302,7),(308,8),(90,0)]⟩,
  .erase 97 ⟨[half0x38,half1x14,half2x1,half3x23,half5x22,half6x10,half7x15,half12x6,half13x5,half17x8,half18x10,half22x0,half28x0,half61x3],[(102,1),(308,8),(90,0)]⟩]

theorem certificate0 : Checked geometry state0 state1 :=
  ⟨initial, moves, 0x34b8f86bc78cf867f80e6f0bc66f873f073f06e786f878e7e0dff803c1ff8007c3e1cdf0f1cfe06fc1cf871be1cdf077837e18ecc7e0f, by rfl, by decide +kernel, by decide +kernel, by rfl, by rfl⟩

end Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedBandStart
