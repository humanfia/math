import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalParameterCover

open Submission.Obl.relative_characteristic_wake Submission.Obl.localized_attachment_neutral_data
open Complex Set Filter Topology Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalParameterCover

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalBox5120 (h : ∀ c : ℂ, ‖c - (⟨(235257 / 262144), (196507 / 131072), (2578010857022246787 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((2578010857022246787 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(29407 / 32768), (117629 / 131072), (98253 / 65536), (49127 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(235257 / 262144), (196507 / 131072), (2578010857022246787 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5121 (h : ∀ c : ℂ, ‖c - (⟨(235259 / 262144), (196507 / 131072), (2578010857022246787 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((2578010857022246787 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(117629 / 131072), (58815 / 65536), (98253 / 65536), (49127 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(235259 / 262144), (196507 / 131072), (2578010857022246787 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5122 (h : IntegerParameterRepelling ⟨897453308105, 1499214172363, 11005389⟩) : (⟨(58815 / 65536), (919 / 1024), (24563 / 16384), (98253 / 65536)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5123 (h : IntegerParameterRepelling ⟨897453308105, 1499229431152, 11005389⟩) : (⟨(58815 / 65536), (919 / 1024), (98253 / 65536), (49127 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5124 (h : ∀ c : ℂ, ‖c - (⟨(235257 / 262144), (196509 / 131072), (2578010857022246787 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((2578010857022246787 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(29407 / 32768), (117629 / 131072), (49127 / 32768), (98255 / 65536)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(235257 / 262144), (196509 / 131072), (2578010857022246787 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5125 (h : ∀ c : ℂ, ‖c - (⟨(235259 / 262144), (196509 / 131072), (2578010857022246787 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((2578010857022246787 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(117629 / 131072), (58815 / 65536), (49127 / 32768), (98255 / 65536)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(235259 / 262144), (196509 / 131072), (2578010857022246787 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5126 (h : ∀ c : ℂ, ‖c - (⟨(235257 / 262144), (196511 / 131072), (2578010857022246787 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((2578010857022246787 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(29407 / 32768), (117629 / 131072), (98255 / 65536), (6141 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(235257 / 262144), (196511 / 131072), (2578010857022246787 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5127 (h : ∀ c : ℂ, ‖c - (⟨(235259 / 262144), (196511 / 131072), (2578010857022246787 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((2578010857022246787 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(117629 / 131072), (58815 / 65536), (98255 / 65536), (6141 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(235259 / 262144), (196511 / 131072), (2578010857022246787 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5128 (h : IntegerParameterRepelling ⟨897453308105, 1499244689941, 11005389⟩) : (⟨(58815 / 65536), (919 / 1024), (49127 / 32768), (98255 / 65536)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5129 (h : ∀ c : ℂ, ‖c - (⟨(235261 / 262144), (196511 / 131072), (2578010857022246787 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((2578010857022246787 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(58815 / 65536), (117631 / 131072), (98255 / 65536), (6141 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(235261 / 262144), (196511 / 131072), (2578010857022246787 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5130 (h : IntegerParameterNotCommon ⟨897574300599, 1499330668289, 1000000100⟩) : (⟨(117631 / 131072), (919 / 1024), (98255 / 65536), (6141 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.notCommon (by decide +kernel) h

theorem globalBox5131 (h : IntegerParameterNotCommon ⟨897574300599, 1499330668289, 1000000100⟩) : (⟨(3675 / 4096), (919 / 1024), (6141 / 4096), (3071 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.notCommon (by decide +kernel) h

theorem globalBox5132 (h : IntegerParameterNotCommon ⟨897574300599, 1499330668289, 1000000100⟩) : (⟨(1837 / 2048), (919 / 1024), (3071 / 2048), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.notCommon (by decide +kernel) h

theorem globalBox5133 (h : IntegerParameterRepelling ⟨897705078125, 1498291015625, 352172326⟩) : (⟨(919 / 1024), (1839 / 2048), (767 / 512), (3069 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5134 (h : IntegerParameterNotCommon ⟨897574300599, 1499330668289, 1000000100⟩) : (⟨(919 / 1024), (1839 / 2048), (3069 / 2048), (1535 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.notCommon (by decide +kernel) h

theorem globalBox5135 (h : IntegerParameterRepelling ⟨898193359375, 1498291015625, 352172326⟩) : (⟨(1839 / 2048), (115 / 128), (767 / 512), (3069 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5136 (h : IntegerParameterRepelling ⟨898193359375, 1498779296875, 352172326⟩) : (⟨(1839 / 2048), (115 / 128), (3069 / 2048), (1535 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5137 (h : IntegerParameterNotCommon ⟨897574300599, 1499330668289, 1000000100⟩) : (⟨(919 / 1024), (1839 / 2048), (1535 / 1024), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.notCommon (by decide +kernel) h

theorem globalBox5138 (h : IntegerParameterNotCommon ⟨897574300599, 1499330668289, 1000000100⟩) : (⟨(1839 / 2048), (115 / 128), (1535 / 1024), (3071 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.notCommon (by decide +kernel) h

theorem globalBox5139 (h : IntegerParameterRepelling ⟨898193359375, 1499755859375, 352172326⟩) : (⟨(1839 / 2048), (115 / 128), (3071 / 2048), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5140 (h : ∀ c : ℂ, ‖c - (⟨(921 / 1024), (1521 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(115 / 128), (461 / 512), (95 / 64), (761 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(921 / 1024), (1521 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5141 (h : IntegerParameterRepelling ⟨899414062500, 1487304687500, 1408689294⟩) : (⟨(115 / 128), (461 / 512), (761 / 512), (381 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5142 (h : ∀ c : ℂ, ‖c - (⟨(923 / 1024), (1521 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(461 / 512), (231 / 256), (95 / 64), (761 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(923 / 1024), (1521 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5143 (h : IntegerParameterRepelling ⟨901367187500, 1487304687500, 1408689294⟩) : (⟨(461 / 512), (231 / 256), (761 / 512), (381 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5144 (h : IntegerParameterRepelling ⟨899414062500, 1489257812500, 1408689294⟩) : (⟨(115 / 128), (461 / 512), (381 / 256), (763 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5145 (h : IntegerParameterRepelling ⟨899414062500, 1491210937500, 1408689294⟩) : (⟨(115 / 128), (461 / 512), (763 / 512), (191 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5146 (h : IntegerParameterRepelling ⟨901367187500, 1489257812500, 1408689294⟩) : (⟨(461 / 512), (231 / 256), (381 / 256), (763 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5147 (h : IntegerParameterRepelling ⟨901367187500, 1491210937500, 1408689294⟩) : (⟨(461 / 512), (231 / 256), (763 / 512), (191 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5148 (h : IntegerParameterRepelling ⟨904296875000, 1486328125000, 2817378585⟩) : (⟨(231 / 256), (29 / 32), (95 / 64), (381 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5149 (h : IntegerParameterRepelling ⟨904296875000, 1490234375000, 2817378585⟩) : (⟨(231 / 256), (29 / 32), (381 / 256), (191 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5150 (h : IntegerParameterRepelling ⟨899414062500, 1493164062500, 1408689294⟩) : (⟨(115 / 128), (461 / 512), (191 / 128), (765 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5151 (h : IntegerParameterRepelling ⟨899414062500, 1495117187500, 1408689294⟩) : (⟨(115 / 128), (461 / 512), (765 / 512), (383 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5152 (h : IntegerParameterRepelling ⟨901367187500, 1493164062500, 1408689294⟩) : (⟨(461 / 512), (231 / 256), (191 / 128), (765 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5153 (h : IntegerParameterRepelling ⟨901367187500, 1495117187500, 1408689294⟩) : (⟨(461 / 512), (231 / 256), (765 / 512), (383 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5154 (h : IntegerParameterRepelling ⟨899414062500, 1497070312500, 1408689294⟩) : (⟨(115 / 128), (461 / 512), (383 / 256), (767 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5155 (h : IntegerParameterRepelling ⟨898925781250, 1498535156250, 704344649⟩) : (⟨(115 / 128), (921 / 1024), (767 / 512), (1535 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5156 (h : IntegerParameterRepelling ⟨898925781250, 1499511718750, 704344649⟩) : (⟨(115 / 128), (921 / 1024), (1535 / 1024), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5157 (h : IntegerParameterRepelling ⟨899902343750, 1498535156250, 704344649⟩) : (⟨(921 / 1024), (461 / 512), (767 / 512), (1535 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5158 (h : IntegerParameterRepelling ⟨899902343750, 1499511718750, 704344649⟩) : (⟨(921 / 1024), (461 / 512), (1535 / 1024), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5159 (h : IntegerParameterRepelling ⟨901367187500, 1497070312500, 1408689294⟩) : (⟨(461 / 512), (231 / 256), (383 / 256), (767 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5160 (h : IntegerParameterRepelling ⟨901367187500, 1499023437500, 1408689294⟩) : (⟨(461 / 512), (231 / 256), (767 / 512), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5161 (h : IntegerParameterRepelling ⟨904296875000, 1494140625000, 2817378585⟩) : (⟨(231 / 256), (29 / 32), (191 / 128), (383 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5162 (h : IntegerParameterRepelling ⟨904296875000, 1498046875000, 2817378585⟩) : (⟨(231 / 256), (29 / 32), (383 / 256), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5163 (h : ∀ c : ℂ, ‖c - (⟨(233 / 256), (369 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(29 / 32), (117 / 128), (23 / 16), (185 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(233 / 256), (369 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5164 (h : ∀ c : ℂ, ‖c - (⟨(233 / 256), (371 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(29 / 32), (117 / 128), (185 / 128), (93 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(233 / 256), (371 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5165 (h : ∀ c : ℂ, ‖c - (⟨(235 / 256), (185 / 128), (10559532470363122838505 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((10559532470363122838505 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(117 / 128), (59 / 64), (23 / 16), (93 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(235 / 256), (185 / 128), (10559532470363122838505 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5166 (h : ∀ c : ℂ, ‖c - (⟨(233 / 256), (373 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(29 / 32), (117 / 128), (93 / 64), (187 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(233 / 256), (373 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5167 (h : ∀ c : ℂ, ‖c - (⟨(233 / 256), (375 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(29 / 32), (117 / 128), (187 / 128), (47 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(233 / 256), (375 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5168 (h : ∀ c : ℂ, ‖c - (⟨(235 / 256), (373 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(117 / 128), (59 / 64), (93 / 64), (187 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(235 / 256), (373 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5169 (h : ∀ c : ℂ, ‖c - (⟨(235 / 256), (375 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(117 / 128), (59 / 64), (187 / 128), (47 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(235 / 256), (375 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5170 (h : ∀ c : ℂ, ‖c - (⟨(119 / 128), (185 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(59 / 64), (15 / 16), (23 / 16), (93 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(119 / 128), (185 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5171 (h : ∀ c : ℂ, ‖c - (⟨(119 / 128), (187 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(59 / 64), (15 / 16), (93 / 64), (47 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(119 / 128), (187 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5172 (h : ∀ c : ℂ, ‖c - (⟨(465 / 512), (753 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(29 / 32), (233 / 256), (47 / 32), (377 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(465 / 512), (753 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5173 (h : ∀ c : ℂ, ‖c - (⟨(465 / 512), (755 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(29 / 32), (233 / 256), (377 / 256), (189 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(465 / 512), (755 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5174 (h : ∀ c : ℂ, ‖c - (⟨(467 / 512), (377 / 256), (5279766235181561419253 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((5279766235181561419253 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(233 / 256), (117 / 128), (47 / 32), (189 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(467 / 512), (377 / 256), (5279766235181561419253 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5175 (h : IntegerParameterRepelling ⟨910156250000, 1480468750000, 5634757166⟩) : (⟨(29 / 32), (117 / 128), (189 / 128), (95 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5176 (h : ∀ c : ℂ, ‖c - (⟨(235 / 256), (377 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(117 / 128), (59 / 64), (47 / 32), (189 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(235 / 256), (377 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5177 (h : ∀ c : ℂ, ‖c - (⟨(235 / 256), (379 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(117 / 128), (59 / 64), (189 / 128), (95 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(235 / 256), (379 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5178 (h : IntegerParameterRepelling ⟨910156250000, 1488281250000, 5634757166⟩) : (⟨(29 / 32), (117 / 128), (95 / 64), (191 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5179 (h : IntegerParameterRepelling ⟨910156250000, 1496093750000, 5634757166⟩) : (⟨(29 / 32), (117 / 128), (191 / 128), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5180 (h : ∀ c : ℂ, ‖c - (⟨(235 / 256), (381 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(117 / 128), (59 / 64), (95 / 64), (191 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(235 / 256), (381 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5181 (h : IntegerParameterRepelling ⟨917968750000, 1496093750000, 5634757166⟩) : (⟨(117 / 128), (59 / 64), (191 / 128), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5182 (h : ∀ c : ℂ, ‖c - (⟨(119 / 128), (189 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(59 / 64), (15 / 16), (47 / 32), (95 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(119 / 128), (189 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5183 (h : IntegerParameterRepelling ⟨929687500000, 1492187500000, 11269514329⟩) : (⟨(59 / 64), (15 / 16), (95 / 64), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5184 (h : ∀ c : ℂ, ‖c - (⟨(61 / 64), (89 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(15 / 16), (31 / 32), (11 / 8), (45 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(61 / 64), (89 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5185 (h : ∀ c : ℂ, ‖c - (⟨(61 / 64), (91 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(15 / 16), (31 / 32), (45 / 32), (23 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(61 / 64), (91 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5186 (h : ∀ c : ℂ, ‖c - (⟨(63 / 64), (89 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(31 / 32), 1, (11 / 8), (45 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(63 / 64), (89 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5187 (h : ∀ c : ℂ, ‖c - (⟨(63 / 64), (91 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(31 / 32), 1, (45 / 32), (23 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(63 / 64), (91 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5188 (h : ∀ c : ℂ, ‖c - (⟨(121 / 128), (93 / 64), (1319941558795390354813 / 75557863725914323419136)⟩ : RationalRayDisk).center‖ ≤ ((1319941558795390354813 / 75557863725914323419136) : ℝ) → c ∉ Mandelbar) : (⟨(15 / 16), (61 / 64), (23 / 16), (47 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(121 / 128), (93 / 64), (1319941558795390354813 / 75557863725914323419136)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5189 (h : ∀ c : ℂ, ‖c - (⟨(123 / 128), (93 / 64), (1319941558795390354813 / 75557863725914323419136)⟩ : RationalRayDisk).center‖ ≤ ((1319941558795390354813 / 75557863725914323419136) : ℝ) → c ∉ Mandelbar) : (⟨(61 / 64), (31 / 32), (23 / 16), (47 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(123 / 128), (93 / 64), (1319941558795390354813 / 75557863725914323419136)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5190 (h : ∀ c : ℂ, ‖c - (⟨(121 / 128), (189 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(15 / 16), (61 / 64), (47 / 32), (95 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(121 / 128), (189 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5191 (h : ∀ c : ℂ, ‖c - (⟨(121 / 128), (191 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(15 / 16), (61 / 64), (95 / 64), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(121 / 128), (191 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5192 (h : ∀ c : ℂ, ‖c - (⟨(123 / 128), (95 / 64), (1319941558795390354813 / 75557863725914323419136)⟩ : RationalRayDisk).center‖ ≤ ((1319941558795390354813 / 75557863725914323419136) : ℝ) → c ∉ Mandelbar) : (⟨(61 / 64), (31 / 32), (47 / 32), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(123 / 128), (95 / 64), (1319941558795390354813 / 75557863725914323419136)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5193 (h : ∀ c : ℂ, ‖c - (⟨(63 / 64), (93 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(31 / 32), 1, (23 / 16), (47 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(63 / 64), (93 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5194 (h : ∀ c : ℂ, ‖c - (⟨(63 / 64), (95 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(31 / 32), 1, (47 / 32), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(63 / 64), (95 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5195 (h : ∀ c : ℂ, ‖c - (⟨(17 / 32), (25 / 16), (84476259762904982708027 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((84476259762904982708027 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1 / 2), (9 / 16), (3 / 2), (13 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(17 / 32), (25 / 16), (84476259762904982708027 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5196 (h : ∀ c : ℂ, ‖c - (⟨(19 / 32), (49 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((53427477812563075941785 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(9 / 16), (5 / 8), (3 / 2), (25 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(19 / 32), (49 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5197 (h : ∀ c : ℂ, ‖c - (⟨(19 / 32), (51 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((53427477812563075941785 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(9 / 16), (5 / 8), (25 / 16), (13 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(19 / 32), (51 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5198 (h : ∀ c : ℂ, ‖c - (⟨(9 / 16), (27 / 16), (106854955625126151883569 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((106854955625126151883569 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1 / 2), (5 / 8), (13 / 8), (7 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(9 / 16), (27 / 16), (106854955625126151883569 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5199 (h : IntegerParameterRepelling ⟨687500000000, 1562500000000, 90156114605⟩) : (⟨(5 / 8), (3 / 4), (3 / 2), (13 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5200 (h : IntegerParameterRepelling ⟨687500000000, 1687500000000, 90156114605⟩) : (⟨(5 / 8), (3 / 4), (13 / 8), (7 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5201 (h : ∀ c : ℂ, ‖c - (⟨(9 / 16), (15 / 8), (168952519525809965416053 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((168952519525809965416053 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1 / 2), (5 / 8), (7 / 4), 2⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(9 / 16), (15 / 8), (168952519525809965416053 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5202 (h : ∀ c : ℂ, ‖c - (⟨(11 / 16), (29 / 16), (106854955625126151883569 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((106854955625126151883569 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(5 / 8), (3 / 4), (7 / 4), (15 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(11 / 16), (29 / 16), (106854955625126151883569 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5203 (h : ∀ c : ℂ, ‖c - (⟨(11 / 16), (31 / 16), (106854955625126151883569 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((106854955625126151883569 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(5 / 8), (3 / 4), (15 / 8), 2⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(11 / 16), (31 / 16), (106854955625126151883569 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5204 (h : IntegerParameterRepelling ⟨781250000000, 1531250000000, 45078057304⟩) : (⟨(3 / 4), (13 / 16), (3 / 2), (25 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5205 (h : IntegerParameterRepelling ⟨781250000000, 1593750000000, 45078057304⟩) : (⟨(3 / 4), (13 / 16), (25 / 16), (13 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5206 (h : IntegerParameterRepelling ⟨828125000000, 1515625000000, 22539028654⟩) : (⟨(13 / 16), (27 / 32), (3 / 2), (49 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5207 (h : IntegerParameterRepelling ⟨828125000000, 1546875000000, 22539028654⟩) : (⟨(13 / 16), (27 / 32), (49 / 32), (25 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5208 (h : IntegerParameterRepelling ⟨859375000000, 1515625000000, 22539028654⟩) : (⟨(27 / 32), (7 / 8), (3 / 2), (49 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5209 (h : IntegerParameterRepelling ⟨859375000000, 1546875000000, 22539028654⟩) : (⟨(27 / 32), (7 / 8), (49 / 32), (25 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5210 (h : IntegerParameterRepelling ⟨828125000000, 1578125000000, 22539028654⟩) : (⟨(13 / 16), (27 / 32), (25 / 16), (51 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5211 (h : ∀ c : ℂ, ‖c - (⟨(53 / 64), (103 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(13 / 16), (27 / 32), (51 / 32), (13 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(53 / 64), (103 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5212 (h : IntegerParameterRepelling ⟨859375000000, 1578125000000, 22539028654⟩) : (⟨(27 / 32), (7 / 8), (25 / 16), (51 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5213 (h : IntegerParameterRepelling ⟨859375000000, 1609375000000, 22539028654⟩) : (⟨(27 / 32), (7 / 8), (51 / 32), (13 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5214 (h : IntegerParameterRepelling ⟨781250000000, 1656250000000, 45078057304⟩) : (⟨(3 / 4), (13 / 16), (13 / 8), (27 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5215 (h : ∀ c : ℂ, ‖c - (⟨(25 / 32), (55 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((53427477812563075941785 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(3 / 4), (13 / 16), (27 / 16), (7 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(25 / 32), (55 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5216 (h : ∀ c : ℂ, ‖c - (⟨(53 / 64), (105 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(13 / 16), (27 / 32), (13 / 8), (53 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(53 / 64), (105 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5217 (h : ∀ c : ℂ, ‖c - (⟨(53 / 64), (107 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(13 / 16), (27 / 32), (53 / 32), (27 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(53 / 64), (107 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5218 (h : IntegerParameterRepelling ⟨859375000000, 1640625000000, 22539028654⟩) : (⟨(27 / 32), (7 / 8), (13 / 8), (53 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5219 (h : ∀ c : ℂ, ‖c - (⟨(55 / 64), (107 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(27 / 32), (7 / 8), (53 / 32), (27 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(55 / 64), (107 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5220 (h : ∀ c : ℂ, ‖c - (⟨(53 / 64), (55 / 32), (21119064940726245677007 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((21119064940726245677007 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(13 / 16), (27 / 32), (27 / 16), (7 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(53 / 64), (55 / 32), (21119064940726245677007 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5221 (h : ∀ c : ℂ, ‖c - (⟨(55 / 64), (55 / 32), (21119064940726245677007 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((21119064940726245677007 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(27 / 32), (7 / 8), (27 / 16), (7 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(55 / 64), (55 / 32), (21119064940726245677007 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5222 (h : IntegerParameterRepelling ⟨882812500000, 1507812500000, 11269514329⟩) : (⟨(7 / 8), (57 / 64), (3 / 2), (97 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5223 (h : IntegerParameterRepelling ⟨882812500000, 1523437500000, 11269514329⟩) : (⟨(7 / 8), (57 / 64), (97 / 64), (49 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5224 (h : IntegerParameterRepelling ⟨892578125000, 1501953125000, 2817378585⟩) : (⟨(57 / 64), (229 / 256), (3 / 2), (385 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5225 (h : IntegerParameterRepelling ⟨892578125000, 1505859375000, 2817378585⟩) : (⟨(57 / 64), (229 / 256), (385 / 256), (193 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5226 (h : IntegerParameterRepelling ⟨895507812500, 1500976562500, 1408689294⟩) : (⟨(229 / 256), (459 / 512), (3 / 2), (769 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5227 (h : IntegerParameterRepelling ⟨895507812500, 1502929687500, 1408689294⟩) : (⟨(229 / 256), (459 / 512), (769 / 512), (385 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5228 (h : IntegerParameterRepelling ⟨896728515625, 1500244140625, 352172326⟩) : (⟨(459 / 512), (1837 / 2048), (3 / 2), (3073 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5229 (h : IntegerParameterRepelling ⟨896728515625, 1500732421875, 352172326⟩) : (⟨(459 / 512), (1837 / 2048), (3073 / 2048), (1537 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5230 (h : IntegerParameterRepelling ⟨897216796875, 1500244140625, 352172326⟩) : (⟨(1837 / 2048), (919 / 1024), (3 / 2), (3073 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5231 (h : IntegerParameterRepelling ⟨897216796875, 1500732421875, 352172326⟩) : (⟨(1837 / 2048), (919 / 1024), (3073 / 2048), (1537 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5232 (h : IntegerParameterRepelling ⟨896972656250, 1501464843750, 704344649⟩) : (⟨(459 / 512), (919 / 1024), (1537 / 1024), (769 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5233 (h : IntegerParameterNotCommon ⟨897574300599, 1499330668289, 1000000100⟩) : (⟨(919 / 1024), (3677 / 4096), (3 / 2), (6145 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.notCommon (by decide +kernel) h

theorem globalBox5234 (h : IntegerParameterRepelling ⟨897583007812, 1500366210938, 176086165⟩) : (⟨(919 / 1024), (3677 / 4096), (6145 / 4096), (3073 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5235 (h : IntegerParameterNotCommon ⟨897574300599, 1499330668289, 1000000100⟩) : (⟨(3677 / 4096), (1839 / 2048), (3 / 2), (6145 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.notCommon (by decide +kernel) h

theorem globalBox5236 (h : IntegerParameterRepelling ⟨897827148438, 1500366210938, 176086165⟩) : (⟨(3677 / 4096), (1839 / 2048), (6145 / 4096), (3073 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5237 (h : IntegerParameterRepelling ⟨897705078125, 1500732421875, 352172326⟩) : (⟨(919 / 1024), (1839 / 2048), (3073 / 2048), (1537 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5238 (h : IntegerParameterRepelling ⟨898193359375, 1500244140625, 352172326⟩) : (⟨(1839 / 2048), (115 / 128), (3 / 2), (3073 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5239 (h : IntegerParameterRepelling ⟨898193359375, 1500732421875, 352172326⟩) : (⟨(1839 / 2048), (115 / 128), (3073 / 2048), (1537 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5240 (h : IntegerParameterRepelling ⟨897949218750, 1501464843750, 704344649⟩) : (⟨(919 / 1024), (115 / 128), (1537 / 1024), (769 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5241 (h : IntegerParameterRepelling ⟨896972656250, 1502441406250, 704344649⟩) : (⟨(459 / 512), (919 / 1024), (769 / 512), (1539 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5242 (h : IntegerParameterRepelling ⟨896972656250, 1503417968750, 704344649⟩) : (⟨(459 / 512), (919 / 1024), (1539 / 1024), (385 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5243 (h : IntegerParameterRepelling ⟨897949218750, 1502441406250, 704344649⟩) : (⟨(919 / 1024), (115 / 128), (769 / 512), (1539 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5244 (h : IntegerParameterRepelling ⟨897949218750, 1503417968750, 704344649⟩) : (⟨(919 / 1024), (115 / 128), (1539 / 1024), (385 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5245 (h : IntegerParameterRepelling ⟨895507812500, 1504882812500, 1408689294⟩) : (⟨(229 / 256), (459 / 512), (385 / 256), (771 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5246 (h : IntegerParameterRepelling ⟨895507812500, 1506835937500, 1408689294⟩) : (⟨(229 / 256), (459 / 512), (771 / 512), (193 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5247 (h : IntegerParameterRepelling ⟨897460937500, 1504882812500, 1408689294⟩) : (⟨(459 / 512), (115 / 128), (385 / 256), (771 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

end Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalParameterCover
