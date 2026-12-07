-- Adapted from LOT tree conway_knot_not_smoothly_slice, o148/x0353 at ecc2894,
-- Submission/Obl/Piccirillo__twistedClaspSurvivorToShearedBand/TwistedBandStart/Stage3.lean.
-- Pickup polygons and individual separating axes from o132/x0289 at 27a098a.
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedBandStart.Spatial.Groups

namespace Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedBandStart

open FastPickup MeshCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 65536

open Spatial

private def initial : List ℕ := [205,211,212,213,223,224,225,226,227,228,229,230,231,232,234,235,241,242,243,244,245,246,249,250,251,255,256,257,258,263,264,265,266,267,269,270,275,276,277,278,281,282,283,285,286,292,293,294,295,296,297,300,301,302,308,309,310,311,312,313,316,317,318,323,324,325,326,327,329,330,333,334,338,339,340,341,343,348,349,350,351,353,354,357,358,359,367,368,369,370,371,372,373,374,377,378,383,384,385,386,387,390,391,395,396,397,398,402,403,404,405,407,409,410,415,416,417,418,419,423,424,425,427,430,432,436,8,17,30,43,50,62,69,73,80,86,90,98,105,113,120,128,137,143,151,157,161,168,177,191]

private def moves : List (FastPickup.Edit geometry) := [
  .erase 206 ⟨[half0x3,half1x42,half2x21,half4x1,half5x13,half6x4,half7x10,half12x1,half13x13,half17x14,half19x9,half28x6,half57x7,half61x13],[(212,0),(410,6),(415,12),(191,7)]⟩,
  .erase 207 ⟨[half0x0,half1x42,half2x17,half4x1,half6x3,half7x10,half12x1,half13x13,half17x12,half19x9,half22x10,half28x6,half57x7,half61x13],[(213,2),(410,6),(415,12),(191,6)]⟩,
  .rotate 1,
  .erase 214 ⟨[half0x0,half1x58,half3x15,half4x30,half9x11,half11x15,half37x5],[(224,1),(207,3)]⟩,
  .erase 215 ⟨[half0x0,half1x55,half2x2,half3x15,half4x30,half9x10,half11x15,half37x5],[(225,1),(207,3)]⟩,
  .erase 216 ⟨[half0x0,half1x47,half2x0,half3x15,half4x30,half11x15,half24x0,half40x0,half48x1,half51x3],[(226,6),(177,6),(207,3)]⟩,
  .erase 217 ⟨[half0x0,half1x47,half2x0,half3x15,half4x30,half11x15,half48x1,half51x3],[(227,7),(177,7),(207,3)]⟩,
  .erase 218 ⟨[half0x0,half1x52,half2x0,half3x15,half4x30,half9x10,half11x15,half37x4],[(228,6),(177,7),(207,3)]⟩,
  .erase 219 ⟨[half0x0,half1x53,half2x1,half3x15,half4x30,half9x11,half11x15],[(229,7),(177,8),(207,3)]⟩,
  .erase 220 ⟨[half0x0,half1x57,half3x15,half4x14,half9x13,half11x15],[(230,4),(177,7),(207,3)]⟩,
  .erase 221 ⟨[half1x72,half4x14,half9x15,half11x13],[(231,0),(177,7),(207,3)]⟩,
  .erase 222 ⟨[half1x73,half11x10,half15x9],[(232,3),(207,1)]⟩,
  .rotate 1,
  .erase 233 ⟨[half1x66,half2x15,half3x11,half5x28,half17x16,half23x3,half81x3],[(235,1),(168,7),(222,5)]⟩,
  .rotate 1,
  .erase 236 ⟨[half0x14,half1x44,half2x21,half3x5,half5x24,half10x8,half14x7,half18x6,half20x10],[(242,1),(191,8),(233,0)]⟩,
  .erase 237 ⟨[half0x14,half1x42,half2x21,half3x2,half5x21,half7x10,half9x8,half10x8,half14x7,half15x3,half18x6,half20x8,half25x1,half60x4],[(243,1),(191,6),(233,0)]⟩,
  .erase 238 ⟨[half0x14,half1x41,half2x21,half3x2,half5x13,half7x10,half9x7,half10x8,half11x5,half14x7,half18x6,half20x8,half25x1,half38x1,half60x4],[(244,1),(191,8),(233,0)]⟩,
  .erase 239 ⟨[half0x14,half1x28,half2x21,half3x3,half9x4,half10x8,half11x5,half14x7,half15x2,half18x6,half20x9,half25x1],[(245,1),(30,8),(161,10),(191,8),(233,0)]⟩,
  .erase 240 ⟨[half0x14,half1x25,half2x21,half3x4,half9x4,half10x8,half11x6,half14x7,half15x2,half18x6,half20x9,half25x1],[(246,1),(30,8),(191,8),(233,0)]⟩,
  .rotate 1,
  .erase 247 ⟨[half0x55,half2x20,half4x12,half5x2,half6x24,half7x0,half8x11,half34x2,half35x0],[(250,1),(240,0)]⟩,
  .erase 248 ⟨[half0x55,half2x19,half4x15,half5x2,half6x23,half7x0,half8x11,half17x0,half35x0],[(251,2),(151,7),(157,7),(240,0)]⟩,
  .rotate 1,
  .erase 252 ⟨[half0x71,half3x15,half4x12,half5x25,half16x19,half20x16,half21x0],[(256,0),(248,3)]⟩,
  .erase 253 ⟨[half0x64,half3x15,half5x25,half18x13,half20x16,half54x1,half61x0,half63x0,half79x0],[(257,0),(98,8),(248,3)]⟩,
  .erase 254 ⟨[half0x56,half3x15,half5x25,half14x10,half18x13,half25x9,half60x8,half61x0,half62x2,half63x0,half79x0],[(258,0),(98,7),(151,7),(248,3)]⟩,
  .rotate 1,
  .erase 259 ⟨[half0x37,half1x24,half2x0,half3x26,half5x24,half7x18,half17x8,half18x9,half55x4],[(264,0),(143,6),(254,1)]⟩,
  .erase 260 ⟨[half0x33,half1x24,half2x4,half3x26,half5x13,half7x18,half13x8,half17x9,half20x12,half24x5,half55x4],[(265,0),(143,6),(254,1)]⟩,
  .erase 261 ⟨[half0x18,half1x24,half2x5,half3x26,half6x9,half7x18,half8x7,half13x8,half17x9,half29x4,half55x4],[(266,0),(143,12),(254,1)]⟩,
  .erase 262 ⟨[half0x17,half1x24,half2x6,half3x26,half6x12,half7x18,half13x8,half17x9,half55x4],[(267,0),(137,8),(143,6),(177,8),(191,6),(254,1)]⟩,
  .rotate 1,
  .erase 268 ⟨[half0x1,half1x63,half3x15,half4x26,half11x14,half23x3,half28x4,half36x2,half57x6],[(270,3),(262,1)]⟩,
  .rotate 1,
  .erase 271 ⟨[half0x1,half1x70,half2x15,half4x14,half5x15,half6x2,half13x15,half17x12,half22x8,half39x2,half74x0],[(276,1),(128,12),(268,2)]⟩,
  .rotate 114,
  .erase 208 ⟨[half1x42,half2x16,half7x10,half13x13,half17x12,half19x9,half22x8,half57x5,half61x13],[(233,7),(271,7),(276,7),(409,7),(410,7),(415,7),(191,7)]⟩,
  .erase 209 ⟨[half1x42,half2x16,half5x28,half7x10,half13x13,half17x16,half22x8],[(240,7),(168,10),(191,7)]⟩,
  .rotate 6,
  .erase 272 ⟨[half1x68,half2x15,half3x10,half4x8,half5x15,half6x2,half7x19,half12x0,half16x1,half17x12,half22x9,half29x2,half55x5],[(277,1),(128,12),(168,8),(268,2)]⟩,
  .erase 273 ⟨[half1x67,half2x15,half3x10,half4x8,half5x15,half6x2,half7x19,half12x0,half16x1,half17x12,half22x9,half29x2,half55x5],[(278,1),(128,8),(168,8),(268,2)]⟩,
  .rotate 1,
  .erase 279 ⟨[half0x12,half1x50,half2x23,half5x32,half13x14,half16x0,half17x14,half21x7,half61x12],[(282,1),(273,0)]⟩,
  .erase 280 ⟨[half0x12,half1x42,half2x23,half3x0,half4x5,half5x29,half7x12,half21x7,half22x11,half57x6,half60x0,half61x12],[(283,1),(191,10),(273,0)]⟩,
  .rotate 108,
  .erase 192 ⟨[half0x14,half1x42,half2x0,half6x13,half7x10,half17x5,half19x6,half20x3,half28x3,half29x0,half38x4],[(240,7),(262,12),(324,7),(325,7),(370,7),(371,7),(416,8),(30,7),(177,7)]⟩,
  .erase 193 ⟨[half0x14,half1x25,half2x0,half3x5,half6x13,half9x4,half11x6,half15x2,half17x5,half18x6,half19x6,half20x10,half28x3],[(248,1),(262,8),(30,6),(177,6)]⟩,
  .rotate 5,
  .erase 274 ⟨[half1x42,half2x16,half3x0,half4x8,half5x15,half6x2,half7x13,half12x0,half13x10,half16x1,half17x11,half22x9,half60x1,half61x12],[(283,1),(407,13),(128,7),(168,7),(268,2)]⟩,
  .rotate 1,
  .erase 284 ⟨[half0x38,half1x36,half2x21,half3x0,half4x11,half5x17,half7x10,half8x8,half10x10,half12x4,half14x9,half20x9,half38x3],[(286,1),(113,8),(274,0)]⟩,
  .rotate 1,
  .erase 287 ⟨[half0x46,half1x20,half2x21,half3x6,half4x25,half9x6,half11x4,half14x9],[(293,1),(284,0)]⟩,
  .erase 288 ⟨[half0x46,half1x19,half2x21,half3x6,half4x25,half9x5,half11x4,half14x9],[(294,1),(284,0)]⟩,
  .erase 289 ⟨[half0x46,half1x16,half2x21,half3x6,half4x25,half9x3,half11x4,half14x9,half75x1],[(295,1),(284,0)]⟩,
  .erase 290 ⟨[half0x46,half2x19,half3x6,half4x22,half5x3,half22x7,half69x0,half71x0,half73x1],[(296,1),(62,12),(113,12),(157,7),(248,7),(284,0)]⟩,
  .erase 291 ⟨[half0x46,half2x17,half3x6,half4x16,half5x15,half22x7,half43x0,half69x0,half71x0,half73x2],[(297,2),(62,8),(113,7),(151,8),(157,8),(248,9),(284,0)]⟩,
  .rotate 100,
  .erase 194 ⟨[half0x30,half2x0,half3x5,half4x15,half6x13,half12x11,half16x10,half21x1,half22x5,half25x5,half28x3,half57x3,half71x1,half73x3],[(254,4),(291,7),(113,8),(151,7),(157,7),(177,0)]⟩,
  .rotate 7,
  .erase 298 ⟨[half0x71,half3x17,half4x12,half12x15,half20x17,half25x10],[(301,0),(291,3)]⟩]

theorem certificate2 : Checked geometry state2 state3 :=
  ⟨initial, moves, 0x114b8f86bc78cf867f80e6f0bc66f873f073f06e786f878e7e0dff80382000800201022080820101020204044102204004080040020100, by rfl, by decide +kernel, by decide +kernel, by rfl, by rfl⟩

end Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedBandStart
