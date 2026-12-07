-- Adapted from LOT tree conway_knot_not_smoothly_slice, o148/x0353 at ecc2894,
-- Submission/Obl/Piccirillo__twistedClaspSurvivorToShearedBand/TwistedSurvivorStart/Stage2.lean.
-- Pickup polygons and individual separating axes from o132/x0289 at 27a098a.
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedSurvivorStart.Spatial.Groups

namespace Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedSurvivorStart

open FastPickup MeshCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 65536

open Spatial

private def initial : List ℕ := [142,147,148,149,150,151,153,154,158,159,160,161,165,166,167,168,170,171,175,176,177,178,179,180,181,187,188,191,192,194,195,196,197,198,200,201,202,204,205,207,208,209,211,212,213,215,216,218,219,220,222,223,224,225,228,229,230,232,233,234,236,237,239,240,242,243,244,245,248,251,253,254,255,256,258,259,260,262,263,265,266,267,269,270,271,274,275,276,277,280,281,282,284,285,286,288,289,291,292,295,2,5,8,10,13,16,18,23,29,32,34,37,40,43,48,51,54,57,60,64,67,69,72,77,81,82,83,84,85,86,88,91,94,97,102,105,108,112,114,116,119,121,122,125,128,131,136]

private def moves : List (FastPickup.Edit geometry) := [
  .erase 143 ⟨[half0x10,half1x24,half2x10,half3x3,half4x15,half5x14,half15x3,half21x16,half24x0,half41x0,half59x0],[(148,1),(16,7),(18,7),(48,7),(51,7),(77,7),(81,7),(102,7),(105,7),(136,7)]⟩,
  .erase 144 ⟨[half0x18,half1x13,half2x7,half3x3,half5x17,half12x9,half13x2,half16x1,half19x1,half41x0,half61x0],[(149,1),(195,10),(225,10),(253,10),(277,10),(136,7)]⟩,
  .erase 145 ⟨[half0x18,half1x12,half2x7,half3x6,half5x17,half6x1,half7x4,half13x2,half18x3,half19x1,half41x0,half63x0],[(150,1),(195,10),(225,10),(253,10),(277,10),(136,7)]⟩,
  .rotate 143,
  .erase 137 ⟨[half0x18,half1x7,half2x7,half5x17,half6x1,half11x2,half13x3,half18x2,half19x1,half20x3,half23x5,half44x2,half50x0,half63x0,half65x0],[(150,4),(195,10),(225,10),(253,10),(277,10),(131,7)]⟩,
  .erase 138 ⟨[half0x33,half1x5,half2x16,half5x27,half43x0,half50x0,half65x0],[(151,1),(181,11),(198,12),(230,12),(256,12),(282,12),(131,5)]⟩,
  .rotate 1,
  .erase 152 ⟨[half0x40,half2x6,half3x3,half20x12,half68x1],[(154,2),(179,10),(180,6),(215,13),(116,12),(138,0)]⟩,
  .rotate 1,
  .erase 155 ⟨[half0x42,half2x0,half3x7,half4x26,half15x0,half72x0],[(159,0),(178,7),(152,3)]⟩,
  .erase 156 ⟨[half0x41,half2x0,half3x7,half4x26,half5x0,half15x0,half57x0,half70x0],[(160,0),(152,3)]⟩,
  .erase 157 ⟨[half0x38,half2x0,half3x8,half4x25,half5x0,half6x23,half15x0,half22x8,half52x1,half57x0,half70x0,half74x0],[(161,0),(152,3)]⟩,
  .rotate 1,
  .erase 162 ⟨[half0x27,half1x9,half2x0,half3x19,half4x22,half8x1,half9x3,half11x13,half19x0,half21x2,half28x0,half54x0,half77x0,half82x0],[(166,0),(157,1)]⟩,
  .erase 163 ⟨[half0x26,half1x9,half2x0,half3x19,half4x22,half9x3,half10x0,half11x13,half19x0,half21x2,half22x8,half77x0],[(167,0),(157,1)]⟩,
  .erase 164 ⟨[half0x25,half1x9,half2x0,half3x19,half4x22,half9x3,half11x13,half19x0,half21x2,half22x8,half77x0],[(168,4),(157,1)]⟩,
  .rotate 1,
  .erase 169 ⟨[half0x25,half1x17,half3x19,half4x22,half11x13,half83x0],[(171,1),(202,11),(234,11),(260,11),(286,11),(8,10),(40,10),(69,10),(94,10),(128,10),(164,6)]⟩,
  .rotate 1,
  .erase 172 ⟨[half0x29,half1x3,half2x0,half3x20,half4x21,half21x2,half53x0,half54x0,half76x0],[(176,1),(169,0)]⟩,
  .erase 173 ⟨[half0x29,half1x2,half2x0,half3x20,half4x21,half21x2,half53x1,half54x0,half76x0],[(177,1),(169,0)]⟩,
  .erase 174 ⟨[half0x29,half1x1,half2x0,half3x19,half4x21,half21x2,half43x2,half53x1,half54x0,half76x0],[(178,1),(169,0)]⟩,
  .rotate 4,
  .erase 182 ⟨[half0x31,half1x6,half2x16,half3x6,half5x25,half7x3,half9x0,half18x3],[(188,0),(180,1)]⟩,
  .rotate 1,
  .erase 189 ⟨[half0x9,half1x12,half2x16,half3x3,half5x14,half6x13,half13x2,half24x3,half36x0],[(192,0),(48,12),(77,12),(102,12),(182,1)]⟩,
  .rotate 1,
  .erase 193 ⟨[half0x6,half1x27,half2x9,half3x3,half4x16,half5x14,half12x4,half13x3,half15x3,half21x15],[(195,1),(18,6),(23,9),(189,6)]⟩,
  .rotate 127,
  .erase 190 ⟨[half0x9,half1x12,half2x9,half3x3,half5x14,half12x1,half13x2,half19x1,half24x0,half36x0,half41x0],[(195,6),(225,9),(253,9),(277,9),(16,6),(18,6),(48,6),(51,6),(77,6),(81,6),(102,6),(105,6),(182,1)]⟩,
  .rotate 77,
  .erase 19 ⟨[half1x8,half2x14,half3x7,half4x15,half11x6,half13x1,half21x2,half22x7,half25x1],[(29,6),(16,4)]⟩,
  .rotate 8,
  .erase 52 ⟨[half0x0,half1x26,half2x13,half4x11,half7x0,half11x9,half14x0,half15x3,half19x3,half21x17,half39x0],[(57,7),(48,1)]⟩,
  .rotate 39,
  .erase 183 ⟨[half0x17,half1x6,half2x7,half3x6,half7x3,half9x0,half13x2,half18x3,half23x3,half24x0,half41x0],[(195,6),(225,9),(253,9),(277,9),(180,1)]⟩,
  .erase 184 ⟨[half0x17,half1x6,half2x7,half3x6,half7x8,half9x0,half20x3,half23x6,half24x0,half62x0],[(196,6),(225,7),(253,7),(277,7),(81,11),(108,9),(180,1)]⟩,
  .erase 185 ⟨[half0x23,half1x6,half2x15,half3x0,half5x24,half7x6,half9x0,half13x7,half20x1,half23x3],[(197,3),(225,9),(228,7),(229,9),(253,9),(254,7),(255,9),(277,9),(280,7),(281,9),(180,1)]⟩,
  .erase 186 ⟨[half0x28,half1x6,half2x16,half5x26,half13x7,half17x2,half67x0],[(198,6),(228,9),(229,7),(230,9),(254,9),(255,7),(256,9),(280,9),(281,7),(282,9),(180,1)]⟩,
  .rotate 1,
  .erase 199 ⟨[half0x39,half1x0,half4x0,half5x1,half6x22,half8x5,half10x2,half20x9,half21x0,half22x2,half23x3],[(201,14),(216,11),(114,10),(138,12),(186,4)]⟩,
  .rotate 2,
  .erase 203 ⟨[half0x24,half1x10,half3x19,half4x24,half7x3,half11x13,half15x8,half22x2,half23x6,half55x1],[(205,0),(169,9),(201,1)]⟩,
  .rotate 1,
  .erase 206 ⟨[half0x10,half1x23,half3x11,half4x15,half6x1,half7x7,half15x3,half21x10,half22x2,half23x6,half44x2],[(208,6),(64,8),(119,12),(203,1)]⟩,
  .rotate 2,
  .erase 210 ⟨[half0x5,half1x21,half3x11,half4x18,half5x12,half7x10,half11x12],[(212,1),(119,7),(121,7),(208,4)]⟩,
  .rotate 2,
  .erase 214 ⟨[half0x35,half2x1,half3x5,half4x2,half5x1,half6x19,half8x3,half12x10,half22x8,half52x1,half53x0],[(216,3),(116,13),(152,13),(212,0)]⟩,
  .rotate 1,
  .erase 217 ⟨[half0x37,half2x17,half3x0,half5x22,half16x0,half18x3,half20x10,half43x0,half53x0,half68x0],[(219,0),(232,13),(258,13),(284,13),(10,12),(112,7),(114,7),(199,9),(214,2)]⟩,
  .rotate 2,
  .erase 221 ⟨[half0x2,half1x15,half2x14,half3x1,half4x12,half5x15,half15x3,half17x0,half19x4,half22x8,half35x0],[(223,2),(245,8),(83,9),(108,13),(219,1)]⟩,
  .rotate 3,
  .erase 226 ⟨[half0x16,half1x20,half2x7,half4x8,half5x15,half7x6,half13x3,half19x1,half20x3,half22x1,half23x6],[(229,1),(81,9),(108,8),(224,0)]⟩,
  .erase 227 ⟨[half0x16,half1x7,half2x7,half5x15,half7x1,half11x1,half13x3,half19x2,half20x3,half22x1,half23x7,half44x2,half65x0,half67x0],[(230,1),(108,8),(186,9),(224,0)]⟩,
  .rotate 1,
  .erase 231 ⟨[half0x39,half1x0,half4x0,half5x1,half6x21,half10x5,half20x9,half21x0,half22x1,half23x7],[(233,14),(114,10),(138,12),(186,13),(217,11),(227,0)]⟩,
  .rotate 2,
  .erase 235 ⟨[half0x24,half1x10,half3x19,half4x23,half5x2,half7x3,half11x13,half15x7,half20x5,half22x1,half23x7,half55x1],[(237,0),(169,9),(233,1)]⟩,
  .rotate 1,
  .erase 238 ⟨[half0x10,half1x23,half3x10,half4x15,half5x9,half6x1,half7x7,half15x3,half21x9,half22x1,half23x7,half44x2],[(240,4),(64,8),(119,12),(235,1)]⟩,
  .rotate 7,
  .erase 252 ⟨[half0x3,half1x24,half2x8,half3x6,half7x8,half11x7,half15x3,half20x4,half23x8,half26x0],[(254,1),(277,6),(81,7),(108,9),(248,0)]⟩,
  .rotate 107,
  .erase 249 ⟨[half0x2,half1x24,half2x8,half5x24,half10x4,half11x7,half13x8,half15x3,half23x0,half42x1],[(254,1),(277,10),(16,8),(245,3)]⟩,
  .erase 250 ⟨[half0x2,half1x20,half2x15,half4x7,half5x24,half7x6,half8x2,half13x8,half22x0,half23x0],[(255,1),(16,7),(245,7)]⟩,
  .rotate 105,
  .erase 246 ⟨[half0x2,half1x13,half2x18,half4x7,half10x4,half17x0,half19x5,half22x0,half24x3,half53x4],[(255,4),(13,7),(16,7),(83,7),(244,1)]⟩,
  .erase 247 ⟨[half0x28,half1x7,half2x19,half6x11,half8x5,half10x8,half11x0,half13x1,half22x0,half53x4],[(256,1),(13,8),(16,9),(43,13),(48,12),(72,13),(77,12),(97,13),(102,12),(131,13),(138,12),(186,13),(199,12),(227,13),(231,12),(244,7)]⟩,
  .rotate 1,
  .erase 257 ⟨[half0x39,half1x0,half4x0,half5x1,half6x20,half10x6,half20x10,half21x0,half22x0,half23x8],[(259,14),(114,10),(138,12),(186,13),(217,11),(247,0)]⟩,
  .rotate 2,
  .erase 261 ⟨[half0x24,half1x10,half3x19,half4x22,half5x3,half7x3,half11x13,half15x6,half20x6,half22x0,half23x8,half55x1],[(263,0),(169,9),(259,1)]⟩]

theorem certificate1 : Checked geometry state1 state2 :=
  ⟨initial, moves, 0x9b773ceedde93db773ddbbb77d983f8de3c6f8410926951242497e21291249092520852524, by rfl, by decide +kernel, by decide +kernel, by rfl, by rfl⟩

end Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedSurvivorStart
