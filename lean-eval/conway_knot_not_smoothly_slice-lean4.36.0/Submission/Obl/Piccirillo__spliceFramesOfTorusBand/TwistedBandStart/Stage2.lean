-- Adapted from LOT tree conway_knot_not_smoothly_slice, o148/x0353 at ecc2894,
-- Submission/Obl/Piccirillo__twistedClaspSurvivorToShearedBand/TwistedBandStart/Stage2.lean.
-- Pickup polygons and individual separating axes from o132/x0289 at 27a098a.
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedBandStart.Spatial.Groups

namespace Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedBandStart

open FastPickup MeshCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 65536

open Spatial

private def initial : List ℕ := [97,102,103,106,107,108,114,115,116,117,118,119,121,122,129,130,131,132,133,134,135,138,139,140,144,145,146,147,152,153,154,155,156,158,159,162,163,164,169,170,171,172,173,178,179,180,181,182,195,196,197,198,199,200,201,202,203,204,210,211,212,213,223,224,225,226,227,228,229,230,231,232,234,235,241,242,243,244,245,246,249,250,251,255,256,257,258,263,264,265,266,267,269,270,275,276,277,278,281,282,283,285,286,292,293,294,295,296,297,300,301,302,308,309,310,311,312,313,316,317,318,323,324,325,326,327,329,330,333,334,338,339,340,341,343,348,349,350,351,353,354,357,358,359,367,368,369,370,371,372,373,374,377,378,383,384,385,386,387,390,391,395,396,397,398,402,403,404,405,407,409,410,415,416,417,418,419,423,424,425,427,430,432,436,8,17,30,43,50,62,69,73,80,86,90]

private def moves : List (FastPickup.Edit geometry) := [
  .erase 98 ⟨[half0x38,half1x13,half2x1,half3x23,half5x22,half6x10,half12x6,half13x4,half17x8,half18x10,half20x13,half22x0,half23x11,half28x0,half61x2,half83x0],[(103,1),(308,8),(90,0)]⟩,
  .rotate 1,
  .erase 104 ⟨[half0x67,half1x2,half3x19,half14x11,half18x14,half20x17,half72x0,half78x2],[(107,1),(301,6),(98,0)]⟩,
  .erase 105 ⟨[half0x67,half1x1,half3x16,half14x11,half17x0,half18x14,half20x17,half24x6,half32x1],[(108,3),(297,6),(98,0)]⟩,
  .rotate 1,
  .erase 109 ⟨[half0x63,half1x1,half2x18,half3x9,half4x16,half5x4,half6x22,half12x14,half32x2],[(115,0),(156,6),(249,6),(295,7),(105,2)]⟩,
  .erase 110 ⟨[half0x61,half1x1,half2x18,half3x6,half4x16,half6x22,half17x0,half25x5,half36x6,half51x0,half74x1],[(116,0),(156,8),(158,9),(246,8),(249,9),(105,2)]⟩,
  .erase 111 ⟨[half0x60,half1x1,half2x18,half3x6,half4x16,half6x22,half17x0,half25x5,half51x1,half74x1],[(117,0),(156,6),(158,6),(246,6),(249,6),(292,7),(105,2)]⟩,
  .erase 112 ⟨[half0x59,half1x1,half2x18,half3x6,half4x16,half5x1,half6x22,half7x0,half8x10,half17x0,half25x5,half35x2],[(118,0),(292,7),(105,2)]⟩,
  .erase 113 ⟨[half0x45,half1x1,half2x18,half3x6,half4x16,half5x2,half6x17,half7x1,half17x0,half22x7,half35x2,half69x0,half70x0,half71x0,half73x2],[(119,0),(285,8),(286,7),(62,13),(105,2)]⟩,
  .rotate 1,
  .erase 120 ⟨[half0x38,half1x37,half2x21,half3x1,half4x12,half5x13,half7x10,half8x8,half10x10,half12x4,half14x9,half39x0],[(122,0),(113,1)]⟩,
  .rotate 1,
  .erase 123 ⟨[half0x16,half1x42,half2x24,half3x1,half5x28,half7x12,half9x6,half10x9,half16x0,half18x5,half20x8,half21x8,half27x0,half78x1],[(130,0),(281,7),(282,7),(120,1)]⟩,
  .erase 124 ⟨[half0x11,half1x42,half2x23,half3x1,half5x28,half7x12,half9x6,half16x0,half21x8,half25x0,half27x0,half60x2,half61x12,half73x0],[(131,0),(278,7),(120,1)]⟩,
  .erase 125 ⟨[half0x10,half1x42,half2x23,half3x1,half4x9,half5x28,half7x12,half16x0,half21x10,half60x2,half61x12],[(132,0),(120,1)]⟩,
  .erase 126 ⟨[half0x6,half1x42,half2x22,half3x1,half4x9,half5x27,half7x12,half16x1,half21x10,half60x0,half61x12],[(133,0),(276,7),(120,1)]⟩,
  .erase 127 ⟨[half0x2,half1x42,half2x21,half3x1,half4x12,half5x24,half7x10,half16x2,half17x11,half20x1,half21x10,half60x0,half61x12],[(134,0),(275,7),(276,7),(120,1)]⟩,
  .erase 128 ⟨[half0x1,half1x42,half2x17,half3x1,half4x12,half5x16,half6x2,half7x12,half13x10,half16x4,half17x11,half20x0,half21x10,half60x0,half61x12],[(135,2),(270,7),(407,12),(409,7),(120,1)]⟩,
  .rotate 1,
  .erase 136 ⟨[half0x1,half1x63,half3x15,half4x18,half10x2,half11x13,half18x2,half28x4,half35x5,half36x3,half75x2],[(139,1),(128,3)]⟩,
  .erase 137 ⟨[half0x1,half1x62,half3x15,half4x18,half9x9,half10x2,half11x12,half18x2,half22x4,half36x3,half75x2],[(140,1),(266,7),(128,3)]⟩,
  .rotate 1,
  .erase 141 ⟨[half0x19,half1x43,half2x3,half3x26,half5x5,half6x9,half8x5,half11x8,half13x11,half33x0],[(145,1),(265,6),(137,0)]⟩,
  .erase 142 ⟨[half0x19,half1x42,half2x0,half3x26,half4x14,half5x5,half6x6,half7x21,half8x6,half12x4,half13x11,half24x4,half33x0,half58x0],[(146,1),(137,0)]⟩,
  .erase 143 ⟨[half0x19,half1x23,half2x0,half3x26,half4x4,half5x5,half6x6,half7x18,half8x6,half12x4,half13x8,half17x8,half24x4,half55x4],[(147,1),(258,6),(263,6),(264,6),(137,0)]⟩,
  .rotate 1,
  .erase 148 ⟨[half0x57,half1x6,half3x21,half5x29,half14x10,half16x13,half18x12,half25x10,half38x5,half60x8,half61x1,half62x2,half79x0],[(153,1),(257,7),(98,6),(143,0)]⟩,
  .erase 149 ⟨[half0x57,half1x5,half3x21,half4x4,half5x28,half14x10,half16x13,half18x12,half21x1,half25x9,half38x5,half60x8,half63x1],[(154,1),(98,9),(143,0)]⟩,
  .erase 150 ⟨[half0x57,half3x15,half4x4,half5x26,half14x10,half16x13,half18x12,half21x1,half25x9,half60x8,half61x2,half63x1],[(155,3),(98,9),(143,0)]⟩,
  .erase 151 ⟨[half0x57,half3x13,half4x4,half5x24,half7x2,half13x0,half14x10,half16x13,half17x0,half18x12,half21x2,half25x9,half60x7,half62x2,half63x1],[(156,3),(98,9),(113,9),(143,0)]⟩,
  .rotate 1,
  .erase 157 ⟨[half0x54,half1x0,half2x20,half4x12,half5x3,half6x23,half7x0,half8x11,half35x1],[(159,0),(151,2)]⟩,
  .rotate 1,
  .erase 160 ⟨[half0x41,half1x26,half2x28,half3x3,half4x23,half9x3,half11x5,half14x8,half24x9],[(163,0),(244,7),(157,1)]⟩,
  .erase 161 ⟨[half0x38,half1x26,half2x28,half3x3,half4x21,half5x3,half6x17,half9x3,half11x5,half14x8,half39x1],[(164,0),(244,8),(157,1)]⟩,
  .rotate 1,
  .erase 165 ⟨[half0x36,half1x42,half2x21,half3x3,half4x16,half5x20,half7x10,half9x8,half12x4,half15x4,half16x8,half20x7,half21x7],[(170,0),(242,7),(161,1)]⟩,
  .erase 166 ⟨[half0x15,half1x42,half2x21,half3x3,half4x0,half5x20,half7x10,half9x8,half10x8,half14x7,half15x4,half16x0,half18x6,half20x7,half24x13,half25x1,half60x4],[(171,0),(235,7),(241,7),(242,7),(161,1)]⟩,
  .erase 167 ⟨[half0x14,half1x42,half2x21,half3x3,half5x20,half7x10,half9x8,half14x6,half15x4,half18x5,half19x7,half20x7,half24x13,half25x1,half60x4,half76x0],[(172,0),(234,7),(235,8),(161,1)]⟩,
  .erase 168 ⟨[half1x42,half2x17,half3x3,half5x20,half7x10,half8x0,half9x8,half13x10,half15x4,half18x0,half19x7,half20x1,half22x7,half24x7,half25x1,half38x0,half43x1,half60x0,half63x5,half80x0,half81x2],[(173,2),(232,7),(235,8),(324,6),(325,6),(327,12),(73,11),(128,13),(161,1)]⟩,
  .rotate 1,
  .erase 174 ⟨[half1x71,half3x15,half5x17,half7x27,half10x1,half14x0,half34x0,half80x1],[(179,1),(168,3)]⟩,
  .erase 175 ⟨[half1x56,half3x15,half4x11,half5x2,half9x13,half11x9,half14x0,half20x1,half22x4,half23x4,half28x2,half34x0,half36x1,half37x2,half56x0,half57x5,half80x1,half89x0],[(180,1),(313,12),(316,13),(137,11),(168,3)]⟩,
  .erase 176 ⟨[half1x53,half2x0,half3x15,half4x11,half5x0,half7x20,half8x0,half9x11,half10x0,half11x9,half14x0,half15x8,half20x1,half22x4,half23x4,half28x2,half36x0,half37x2,half56x0,half57x5,half80x1,half89x0],[(181,1),(228,7),(229,7),(313,6),(316,9),(137,9),(168,3)]⟩,
  .erase 177 ⟨[half1x51,half2x0,half3x15,half4x11,half8x0,half9x10,half11x9,half14x0,half15x8,half20x1,half22x4,half23x4,half28x3,half35x4,half36x0,half37x2,half48x0,half56x0,half57x5,half80x1,half89x0],[(182,1),(227,7),(228,8),(266,6),(313,6),(316,9),(137,9),(168,3)]⟩,
  .rotate 1,
  .erase 183 ⟨[half0x30,half1x42,half3x33,half4x32,half6x10],[(196,1),(50,10),(177,0)]⟩,
  .erase 184 ⟨[half0x30,half1x35,half3x23,half4x30,half6x13,half12x11,half58x3],[(197,1),(177,0)]⟩,
  .erase 185 ⟨[half0x30,half1x22,half2x0,half3x22,half4x18,half6x13,half12x11,half19x5,half21x6,half83x1],[(198,1),(177,0)]⟩,
  .erase 186 ⟨[half0x30,half1x21,half2x0,half3x22,half4x15,half6x13,half12x11,half15x1,half17x5,half19x6],[(199,1),(177,0)]⟩,
  .erase 187 ⟨[half0x30,half1x11,half2x0,half3x15,half4x5,half6x13,half7x13,half12x11,half15x0,half17x5,half19x4,half22x3],[(200,3),(177,0)]⟩,
  .erase 188 ⟨[half0x30,half1x11,half2x0,half3x7,half6x13,half7x13,half12x7,half15x0,half16x9,half17x5,half19x4,half20x11,half22x3,half28x3,half50x0],[(201,3),(177,0)]⟩,
  .erase 189 ⟨[half0x30,half1x22,half2x0,half3x4,half6x13,half7x14,half12x4,half13x7,half16x7,half17x5,half18x8,half19x6,half20x11,half28x3,half50x0],[(202,3),(177,0)]⟩,
  .erase 190 ⟨[half0x30,half1x29,half2x0,half3x2,half6x13,half7x14,half12x3,half13x7,half16x6,half17x5,half18x8,half19x6,half20x11,half28x3,half50x0],[(203,3),(177,0)]⟩,
  .erase 191 ⟨[half0x30,half1x34,half2x0,half6x13,half7x10,half12x2,half13x7,half17x5,half19x6,half20x3,half28x3,half29x0,half38x4,half50x0],[(204,6),(235,12),(282,12),(325,6),(416,7),(417,7),(418,7),(30,13),(177,0)]⟩,
  .rotate 1,
  .erase 205 ⟨[half0x11,half1x42,half2x25,half5x24,half7x10,half13x13,half17x17],[(211,0),(191,7)]⟩]

theorem certificate1 : Checked geometry state1 state2 :=
  ⟨initial, moves, 0x114b8f86bc78cf867f80e6f0bc66f873f073f06e786f878e7e0dff803c1ff8007c3e1cdf0f1cfe06fc1cc2044102204004080040020100, by rfl, by decide +kernel, by decide +kernel, by rfl, by rfl⟩

end Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedBandStart
