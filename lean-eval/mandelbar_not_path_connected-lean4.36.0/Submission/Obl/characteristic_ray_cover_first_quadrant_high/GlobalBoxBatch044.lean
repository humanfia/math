import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalParameterCover

open Submission.Obl.relative_characteristic_wake Submission.Obl.localized_attachment_neutral_data
open Complex Set Filter Topology Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalParameterCover

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalBox5632 (h : ∀ c : ℂ, ‖c - (⟨(1923 / 2048), (3345 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(961 / 1024), (481 / 512), (209 / 128), (1673 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1923 / 2048), (3345 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5633 (h : ∀ c : ℂ, ‖c - (⟨(1923 / 2048), (3347 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(961 / 1024), (481 / 512), (1673 / 1024), (837 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1923 / 2048), (3347 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5634 (h : IntegerParameterRepelling ⟨938476562500, 1635742187500, 1408689294⟩) : (⟨(15 / 16), (481 / 512), (837 / 512), (419 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5635 (h : IntegerParameterRepelling ⟨940429687500, 1633789062500, 1408689294⟩) : (⟨(481 / 512), (241 / 256), (209 / 128), (837 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5636 (h : IntegerParameterRepelling ⟨940429687500, 1635742187500, 1408689294⟩) : (⟨(481 / 512), (241 / 256), (837 / 512), (419 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5637 (h : IntegerParameterRepelling ⟨939453125000, 1638671875000, 2817378585⟩) : (⟨(15 / 16), (241 / 256), (419 / 256), (105 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5638 (h : IntegerParameterRepelling ⟨942382812500, 1633789062500, 1408689294⟩) : (⟨(241 / 256), (483 / 512), (209 / 128), (837 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5639 (h : IntegerParameterRepelling ⟨942382812500, 1635742187500, 1408689294⟩) : (⟨(241 / 256), (483 / 512), (837 / 512), (419 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5640 (h : IntegerParameterRepelling ⟨944335937500, 1633789062500, 1408689294⟩) : (⟨(483 / 512), (121 / 128), (209 / 128), (837 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5641 (h : IntegerParameterRepelling ⟨944335937500, 1635742187500, 1408689294⟩) : (⟨(483 / 512), (121 / 128), (837 / 512), (419 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5642 (h : IntegerParameterRepelling ⟨943359375000, 1638671875000, 2817378585⟩) : (⟨(241 / 256), (121 / 128), (419 / 256), (105 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5643 (h : IntegerParameterRepelling ⟨949218750000, 1628906250000, 5634757166⟩) : (⟨(121 / 128), (61 / 64), (13 / 8), (209 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5644 (h : IntegerParameterRepelling ⟨947265625000, 1634765625000, 2817378585⟩) : (⟨(121 / 128), (243 / 256), (209 / 128), (419 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5645 (h : IntegerParameterRepelling ⟨947265625000, 1638671875000, 2817378585⟩) : (⟨(121 / 128), (243 / 256), (419 / 256), (105 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5646 (h : IntegerParameterRepelling ⟨951171875000, 1634765625000, 2817378585⟩) : (⟨(243 / 256), (61 / 64), (209 / 128), (419 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5647 (h : IntegerParameterRepelling ⟨951171875000, 1638671875000, 2817378585⟩) : (⟨(243 / 256), (61 / 64), (419 / 256), (105 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5648 (h : IntegerParameterRepelling ⟨939453125000, 1642578125000, 2817378585⟩) : (⟨(15 / 16), (241 / 256), (105 / 64), (421 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5649 (h : IntegerParameterRepelling ⟨939453125000, 1646484375000, 2817378585⟩) : (⟨(15 / 16), (241 / 256), (421 / 256), (211 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5650 (h : IntegerParameterRepelling ⟨943359375000, 1642578125000, 2817378585⟩) : (⟨(241 / 256), (121 / 128), (105 / 64), (421 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5651 (h : IntegerParameterRepelling ⟨943359375000, 1646484375000, 2817378585⟩) : (⟨(241 / 256), (121 / 128), (421 / 256), (211 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5652 (h : IntegerParameterRepelling ⟨941406250000, 1652343750000, 5634757166⟩) : (⟨(15 / 16), (121 / 128), (211 / 128), (53 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5653 (h : IntegerParameterRepelling ⟨949218750000, 1644531250000, 5634757166⟩) : (⟨(121 / 128), (61 / 64), (105 / 64), (211 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5654 (h : IntegerParameterRepelling ⟨949218750000, 1652343750000, 5634757166⟩) : (⟨(121 / 128), (61 / 64), (211 / 128), (53 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5655 (h : IntegerParameterRepelling ⟨960937500000, 1632812500000, 11269514329⟩) : (⟨(61 / 64), (31 / 32), (13 / 8), (105 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5656 (h : IntegerParameterRepelling ⟨960937500000, 1648437500000, 11269514329⟩) : (⟨(61 / 64), (31 / 32), (105 / 64), (53 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5657 (h : IntegerParameterRepelling ⟨945312500000, 1664062500000, 11269514329⟩) : (⟨(15 / 16), (61 / 64), (53 / 32), (107 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5658 (h : IntegerParameterRepelling ⟨945312500000, 1679687500000, 11269514329⟩) : (⟨(15 / 16), (61 / 64), (107 / 64), (27 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5659 (h : IntegerParameterRepelling ⟨960937500000, 1664062500000, 11269514329⟩) : (⟨(61 / 64), (31 / 32), (53 / 32), (107 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5660 (h : IntegerParameterRepelling ⟨960937500000, 1679687500000, 11269514329⟩) : (⟨(61 / 64), (31 / 32), (107 / 64), (27 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5661 (h : IntegerParameterRepelling ⟨984375000000, 1640625000000, 22539028654⟩) : (⟨(31 / 32), 1, (13 / 8), (53 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5662 (h : IntegerParameterRepelling ⟨984375000000, 1671875000000, 22539028654⟩) : (⟨(31 / 32), 1, (53 / 32), (27 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5663 (h : IntegerParameterRepelling ⟨953125000000, 1703125000000, 22539028654⟩) : (⟨(15 / 16), (31 / 32), (27 / 16), (55 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5664 (h : IntegerParameterRepelling ⟨953125000000, 1734375000000, 22539028654⟩) : (⟨(15 / 16), (31 / 32), (55 / 32), (7 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5665 (h : IntegerParameterRepelling ⟨984375000000, 1703125000000, 22539028654⟩) : (⟨(31 / 32), 1, (27 / 16), (55 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5666 (h : IntegerParameterRepelling ⟨984375000000, 1734375000000, 22539028654⟩) : (⟨(31 / 32), 1, (55 / 32), (7 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5667 (h : ∀ c : ℂ, ‖c - (⟨(25 / 32), (29 / 16), (84476259762904982708027 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((84476259762904982708027 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(3 / 4), (13 / 16), (7 / 4), (15 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(25 / 32), (29 / 16), (84476259762904982708027 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5668 (h : ∀ c : ℂ, ‖c - (⟨(27 / 32), (57 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((53427477812563075941785 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(13 / 16), (7 / 8), (7 / 4), (29 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(27 / 32), (57 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5669 (h : ∀ c : ℂ, ‖c - (⟨(27 / 32), (59 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((53427477812563075941785 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(13 / 16), (7 / 8), (29 / 16), (15 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(27 / 32), (59 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5670 : (⟨(3 / 4), (7 / 8), (15 / 8), 2⟩ : Rectangle).Covered :=
  Rectangle.Covered.outside (by decide +kernel)

theorem globalBox5671 (h : ∀ c : ℂ, ‖c - (⟨(57 / 64), (57 / 32), (21119064940726245677007 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((21119064940726245677007 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(7 / 8), (29 / 32), (7 / 4), (29 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(57 / 64), (57 / 32), (21119064940726245677007 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5672 (h : ∀ c : ℂ, ‖c - (⟨(59 / 64), (57 / 32), (21119064940726245677007 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((21119064940726245677007 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(29 / 32), (15 / 16), (7 / 4), (29 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(59 / 64), (57 / 32), (21119064940726245677007 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5673 : (⟨(7 / 8), (15 / 16), (29 / 16), (15 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.outside (by decide +kernel)

theorem globalBox5674 (h : IntegerParameterRepelling ⟨968750000000, 1781250000000, 45078057304⟩) : (⟨(15 / 16), 1, (7 / 4), (29 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5675 : (⟨(15 / 16), 1, (29 / 16), (15 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.outside (by decide +kernel)

theorem globalBox5676 : (⟨(7 / 8), 1, (15 / 8), 2⟩ : Rectangle).Covered :=
  Rectangle.Covered.outside (by decide +kernel)

theorem globalBox5686 (h : IntegerParameterRepelling ⟨1125000000000, 1125000000000, 180312229206⟩) : (⟨1, (5 / 4), 1, (5 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5687 (h : ∀ c : ℂ, ‖c - (⟨(33 / 32), (41 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((53427477812563075941785 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨1, (17 / 16), (5 / 4), (21 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(33 / 32), (41 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5688 (h : ∀ c : ℂ, ‖c - (⟨(33 / 32), (43 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((53427477812563075941785 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨1, (17 / 16), (21 / 16), (11 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(33 / 32), (43 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5689 (h : ∀ c : ℂ, ‖c - (⟨(35 / 32), (21 / 16), (84476259762904982708027 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((84476259762904982708027 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(17 / 16), (9 / 8), (5 / 4), (11 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(35 / 32), (21 / 16), (84476259762904982708027 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5690 (h : ∀ c : ℂ, ‖c - (⟨(33 / 32), (45 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((53427477812563075941785 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨1, (17 / 16), (11 / 8), (23 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(33 / 32), (45 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5691 (h : ∀ c : ℂ, ‖c - (⟨(65 / 64), (47 / 32), (21119064940726245677007 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((21119064940726245677007 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨1, (33 / 32), (23 / 16), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(65 / 64), (47 / 32), (21119064940726245677007 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5692 (h : ∀ c : ℂ, ‖c - (⟨(67 / 64), (47 / 32), (21119064940726245677007 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((21119064940726245677007 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(33 / 32), (17 / 16), (23 / 16), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(67 / 64), (47 / 32), (21119064940726245677007 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5693 (h : ∀ c : ℂ, ‖c - (⟨(35 / 32), (45 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((53427477812563075941785 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(17 / 16), (9 / 8), (11 / 8), (23 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(35 / 32), (45 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5694 (h : ∀ c : ℂ, ‖c - (⟨(35 / 32), (47 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((53427477812563075941785 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(17 / 16), (9 / 8), (23 / 16), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(35 / 32), (47 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5695 (h : ∀ c : ℂ, ‖c - (⟨(19 / 16), (21 / 16), (106854955625126151883569 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((106854955625126151883569 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(9 / 8), (5 / 4), (5 / 4), (11 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(19 / 16), (21 / 16), (106854955625126151883569 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5696 (h : ∀ c : ℂ, ‖c - (⟨(19 / 16), (23 / 16), (106854955625126151883569 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((106854955625126151883569 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(9 / 8), (5 / 4), (11 / 8), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(19 / 16), (23 / 16), (106854955625126151883569 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5697 (h : ∀ c : ℂ, ‖c - (⟨(11 / 8), (9 / 8), (213709911250252303767137 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((213709911250252303767137 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(5 / 4), (3 / 2), 1, (5 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(11 / 8), (9 / 8), (213709911250252303767137 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5698 (h : ∀ c : ℂ, ‖c - (⟨(11 / 8), (11 / 8), (213709911250252303767137 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((213709911250252303767137 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(5 / 4), (3 / 2), (5 / 4), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(11 / 8), (11 / 8), (213709911250252303767137 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5699 (h : ∀ c : ℂ, ‖c - (⟨(65 / 64), (97 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨1, (33 / 32), (3 / 2), (49 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(65 / 64), (97 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5700 (h : ∀ c : ℂ, ‖c - (⟨(65 / 64), (99 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨1, (33 / 32), (49 / 32), (25 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(65 / 64), (99 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5701 (h : ∀ c : ℂ, ‖c - (⟨(67 / 64), (49 / 32), (21119064940726245677007 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((21119064940726245677007 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(33 / 32), (17 / 16), (3 / 2), (25 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(67 / 64), (49 / 32), (21119064940726245677007 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5702 (h : IntegerParameterRepelling ⟨1031250000000, 1593750000000, 45078057304⟩) : (⟨1, (17 / 16), (25 / 16), (13 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5703 (h : ∀ c : ℂ, ‖c - (⟨(35 / 32), (49 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((53427477812563075941785 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(17 / 16), (9 / 8), (3 / 2), (25 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(35 / 32), (49 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5704 (h : ∀ c : ℂ, ‖c - (⟨(35 / 32), (51 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((53427477812563075941785 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(17 / 16), (9 / 8), (25 / 16), (13 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(35 / 32), (51 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5705 (h : IntegerParameterRepelling ⟨1031250000000, 1656250000000, 45078057304⟩) : (⟨1, (17 / 16), (13 / 8), (27 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5706 (h : IntegerParameterRepelling ⟨1031250000000, 1718750000000, 45078057304⟩) : (⟨1, (17 / 16), (27 / 16), (7 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5707 (h : IntegerParameterRepelling ⟨1093750000000, 1656250000000, 45078057304⟩) : (⟨(17 / 16), (9 / 8), (13 / 8), (27 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5708 (h : IntegerParameterRepelling ⟨1093750000000, 1718750000000, 45078057304⟩) : (⟨(17 / 16), (9 / 8), (27 / 16), (7 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5709 (h : ∀ c : ℂ, ‖c - (⟨(37 / 32), (49 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((53427477812563075941785 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(9 / 8), (19 / 16), (3 / 2), (25 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(37 / 32), (49 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5710 (h : ∀ c : ℂ, ‖c - (⟨(37 / 32), (51 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((53427477812563075941785 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(9 / 8), (19 / 16), (25 / 16), (13 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(37 / 32), (51 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5711 (h : ∀ c : ℂ, ‖c - (⟨(39 / 32), (25 / 16), (84476259762904982708027 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((84476259762904982708027 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(19 / 16), (5 / 4), (3 / 2), (13 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(39 / 32), (25 / 16), (84476259762904982708027 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5712 (h : ∀ c : ℂ, ‖c - (⟨(37 / 32), (53 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((53427477812563075941785 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(9 / 8), (19 / 16), (13 / 8), (27 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(37 / 32), (53 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5713 : (⟨(9 / 8), (19 / 16), (27 / 16), (7 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.outside (by decide +kernel)

theorem globalBox5714 : (⟨(19 / 16), (5 / 4), (13 / 8), (7 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.outside (by decide +kernel)

theorem globalBox5715 : (⟨1, (5 / 4), (7 / 4), 2⟩ : Rectangle).Covered :=
  Rectangle.Covered.outside (by decide +kernel)

theorem globalBox5716 (h : ∀ c : ℂ, ‖c - (⟨(21 / 16), (25 / 16), (106854955625126151883569 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((106854955625126151883569 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(5 / 4), (11 / 8), (3 / 2), (13 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(21 / 16), (25 / 16), (106854955625126151883569 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5717 : (⟨(5 / 4), (11 / 8), (13 / 8), (7 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.outside (by decide +kernel)

theorem globalBox5718 : (⟨(11 / 8), (3 / 2), (3 / 2), (7 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.outside (by decide +kernel)

theorem globalBox5719 : (⟨(5 / 4), (3 / 2), (7 / 4), 2⟩ : Rectangle).Covered :=
  Rectangle.Covered.outside (by decide +kernel)

theorem globalBox5720 (h : ∀ c : ℂ, ‖c - (⟨(7 / 4), (5 / 4), (6678434726570384492723 / 18889465931478580854784)⟩ : RationalRayDisk).center‖ ≤ ((6678434726570384492723 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar) : (⟨(3 / 2), 2, 1, (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7 / 4), (5 / 4), (6678434726570384492723 / 18889465931478580854784)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5721 : (⟨(3 / 2), 2, (3 / 2), 2⟩ : Rectangle).Covered :=
  Rectangle.Covered.outside (by decide +kernel)

end Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalParameterCover
