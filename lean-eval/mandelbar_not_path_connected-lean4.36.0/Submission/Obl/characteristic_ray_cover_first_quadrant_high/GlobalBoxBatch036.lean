import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalParameterCover

open Submission.Obl.relative_characteristic_wake Submission.Obl.localized_attachment_neutral_data
open Complex Set Filter Topology Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalParameterCover

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalBox4608 (h : ∀ c : ℂ, ‖c - (⟨(123 / 256), (157 / 128), (10559532470363122838505 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((10559532470363122838505 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(61 / 128), (31 / 64), (39 / 32), (79 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(123 / 256), (157 / 128), (10559532470363122838505 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4609 (h : ∀ c : ℂ, ‖c - (⟨(61 / 128), (159 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(15 / 32), (31 / 64), (79 / 64), (5 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(61 / 128), (159 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4610 (h : ∀ c : ℂ, ‖c - (⟨(125 / 256), (157 / 128), (10559532470363122838505 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((10559532470363122838505 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(31 / 64), (63 / 128), (39 / 32), (79 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(125 / 256), (157 / 128), (10559532470363122838505 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4611 (h : ∀ c : ℂ, ‖c - (⟨(127 / 256), (157 / 128), (10559532470363122838505 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((10559532470363122838505 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(63 / 128), (1 / 2), (39 / 32), (79 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(127 / 256), (157 / 128), (10559532470363122838505 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4612 (h : ∀ c : ℂ, ‖c - (⟨(63 / 128), (159 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(31 / 64), (1 / 2), (79 / 64), (5 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(63 / 128), (159 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4613 (h : ∀ c : ℂ, ‖c - (⟨(5 / 16), (21 / 16), (106854955625126151883569 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((106854955625126151883569 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1 / 4), (3 / 8), (5 / 4), (11 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(5 / 16), (21 / 16), (106854955625126151883569 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4614 (h : ∀ c : ℂ, ‖c - (⟨(5 / 16), (23 / 16), (106854955625126151883569 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((106854955625126151883569 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1 / 4), (3 / 8), (11 / 8), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(5 / 16), (23 / 16), (106854955625126151883569 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4615 (h : ∀ c : ℂ, ‖c - (⟨(25 / 64), (41 / 32), (21119064940726245677007 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((21119064940726245677007 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(3 / 8), (13 / 32), (5 / 4), (21 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(25 / 64), (41 / 32), (21119064940726245677007 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4616 (h : ∀ c : ℂ, ‖c - (⟨(27 / 64), (41 / 32), (21119064940726245677007 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((21119064940726245677007 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(13 / 32), (7 / 16), (5 / 4), (21 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(27 / 64), (41 / 32), (21119064940726245677007 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4617 (h : ∀ c : ℂ, ‖c - (⟨(13 / 32), (43 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((53427477812563075941785 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(3 / 8), (7 / 16), (21 / 16), (11 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(13 / 32), (43 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4618 (h : ∀ c : ℂ, ‖c - (⟨(57 / 128), (81 / 64), (1319941558795390354813 / 75557863725914323419136)⟩ : RationalRayDisk).center‖ ≤ ((1319941558795390354813 / 75557863725914323419136) : ℝ) → c ∉ Mandelbar) : (⟨(7 / 16), (29 / 64), (5 / 4), (41 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(57 / 128), (81 / 64), (1319941558795390354813 / 75557863725914323419136)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4619 (h : ∀ c : ℂ, ‖c - (⟨(59 / 128), (81 / 64), (1319941558795390354813 / 75557863725914323419136)⟩ : RationalRayDisk).center‖ ≤ ((1319941558795390354813 / 75557863725914323419136) : ℝ) → c ∉ Mandelbar) : (⟨(29 / 64), (15 / 32), (5 / 4), (41 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(59 / 128), (81 / 64), (1319941558795390354813 / 75557863725914323419136)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4620 (h : ∀ c : ℂ, ‖c - (⟨(29 / 64), (83 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(7 / 16), (15 / 32), (41 / 32), (21 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29 / 64), (83 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4621 (h : ∀ c : ℂ, ‖c - (⟨(61 / 128), (81 / 64), (1319941558795390354813 / 75557863725914323419136)⟩ : RationalRayDisk).center‖ ≤ ((1319941558795390354813 / 75557863725914323419136) : ℝ) → c ∉ Mandelbar) : (⟨(15 / 32), (31 / 64), (5 / 4), (41 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(61 / 128), (81 / 64), (1319941558795390354813 / 75557863725914323419136)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4622 (h : ∀ c : ℂ, ‖c - (⟨(63 / 128), (161 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(31 / 64), (1 / 2), (5 / 4), (81 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(63 / 128), (161 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4623 (h : ∀ c : ℂ, ‖c - (⟨(63 / 128), (163 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(31 / 64), (1 / 2), (81 / 64), (41 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(63 / 128), (163 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4624 (h : ∀ c : ℂ, ‖c - (⟨(31 / 64), (83 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(15 / 32), (1 / 2), (41 / 32), (21 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(31 / 64), (83 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4625 (h : ∀ c : ℂ, ‖c - (⟨(29 / 64), (43 / 32), (21119064940726245677007 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((21119064940726245677007 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(7 / 16), (15 / 32), (21 / 16), (11 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29 / 64), (43 / 32), (21119064940726245677007 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4626 (h : ∀ c : ℂ, ‖c - (⟨(31 / 64), (85 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(15 / 32), (1 / 2), (21 / 16), (43 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(31 / 64), (85 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4627 (h : ∀ c : ℂ, ‖c - (⟨(31 / 64), (87 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(15 / 32), (1 / 2), (43 / 32), (11 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(31 / 64), (87 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4628 (h : ∀ c : ℂ, ‖c - (⟨(13 / 32), (23 / 16), (84476259762904982708027 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((84476259762904982708027 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(3 / 8), (7 / 16), (11 / 8), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(13 / 32), (23 / 16), (84476259762904982708027 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4629 (h : ∀ c : ℂ, ‖c - (⟨(15 / 32), (45 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((53427477812563075941785 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(7 / 16), (1 / 2), (11 / 8), (23 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(15 / 32), (45 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4630 (h : ∀ c : ℂ, ‖c - (⟨(15 / 32), (47 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((53427477812563075941785 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(7 / 16), (1 / 2), (23 / 16), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(15 / 32), (47 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4631 (h : ∀ c : ℂ, ‖c - (⟨(1 / 8), (13 / 8), (213709911250252303767137 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((213709911250252303767137 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨0, (1 / 4), (3 / 2), (7 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1 / 8), (13 / 8), (213709911250252303767137 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4632 (h : ∀ c : ℂ, ‖c - (⟨(1 / 8), (15 / 8), (213709911250252303767137 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((213709911250252303767137 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨0, (1 / 4), (7 / 4), 2⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1 / 8), (15 / 8), (213709911250252303767137 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4633 (h : ∀ c : ℂ, ‖c - (⟨(5 / 16), (13 / 8), (168952519525809965416053 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((168952519525809965416053 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1 / 4), (3 / 8), (3 / 2), (7 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(5 / 16), (13 / 8), (168952519525809965416053 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4634 (h : ∀ c : ℂ, ‖c - (⟨(7 / 16), (25 / 16), (106854955625126151883569 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((106854955625126151883569 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(3 / 8), (1 / 2), (3 / 2), (13 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7 / 16), (25 / 16), (106854955625126151883569 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4635 (h : ∀ c : ℂ, ‖c - (⟨(7 / 16), (27 / 16), (106854955625126151883569 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((106854955625126151883569 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(3 / 8), (1 / 2), (13 / 8), (7 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7 / 16), (27 / 16), (106854955625126151883569 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4636 (h : ∀ c : ℂ, ‖c - (⟨(3 / 8), (15 / 8), (213709911250252303767137 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((213709911250252303767137 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1 / 4), (1 / 2), (7 / 4), 2⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(3 / 8), (15 / 8), (213709911250252303767137 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4637 (h : IntegerParameterRepelling ⟨531250000000, 1031250000000, 45078057304⟩) : (⟨(1 / 2), (9 / 16), 1, (17 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4638 (h : IntegerParameterRepelling ⟨531250000000, 1093750000000, 45078057304⟩) : (⟨(1 / 2), (9 / 16), (17 / 16), (9 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4639 (h : IntegerParameterRepelling ⟨593750000000, 1031250000000, 45078057304⟩) : (⟨(9 / 16), (5 / 8), 1, (17 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4640 (h : IntegerParameterRepelling ⟨593750000000, 1093750000000, 45078057304⟩) : (⟨(9 / 16), (5 / 8), (17 / 16), (9 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4641 (h : IntegerParameterRepelling ⟨515625000000, 1140625000000, 22539028654⟩) : (⟨(1 / 2), (17 / 32), (9 / 8), (37 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4642 (h : IntegerParameterRepelling ⟨515625000000, 1171875000000, 22539028654⟩) : (⟨(1 / 2), (17 / 32), (37 / 32), (19 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4643 (h : IntegerParameterRepelling ⟨546875000000, 1140625000000, 22539028654⟩) : (⟨(17 / 32), (9 / 16), (9 / 8), (37 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4644 (h : IntegerParameterRepelling ⟨546875000000, 1171875000000, 22539028654⟩) : (⟨(17 / 32), (9 / 16), (37 / 32), (19 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4645 (h : IntegerParameterRepelling ⟨507812500000, 1195312500000, 11269514329⟩) : (⟨(1 / 2), (33 / 64), (19 / 16), (77 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4646 (h : IntegerParameterRepelling ⟨507812500000, 1210937500000, 11269514329⟩) : (⟨(1 / 2), (33 / 64), (77 / 64), (39 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4647 (h : IntegerParameterRepelling ⟨523437500000, 1195312500000, 11269514329⟩) : (⟨(33 / 64), (17 / 32), (19 / 16), (77 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4648 (h : IntegerParameterRepelling ⟨523437500000, 1210937500000, 11269514329⟩) : (⟨(33 / 64), (17 / 32), (77 / 64), (39 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4649 (h : ∀ c : ℂ, ‖c - (⟨(129 / 256), (157 / 128), (10559532470363122838505 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((10559532470363122838505 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1 / 2), (65 / 128), (39 / 32), (79 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(129 / 256), (157 / 128), (10559532470363122838505 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4650 (h : ∀ c : ℂ, ‖c - (⟨(131 / 256), (157 / 128), (10559532470363122838505 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((10559532470363122838505 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(65 / 128), (33 / 64), (39 / 32), (79 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(131 / 256), (157 / 128), (10559532470363122838505 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4651 (h : ∀ c : ℂ, ‖c - (⟨(65 / 128), (159 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1 / 2), (33 / 64), (79 / 64), (5 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(65 / 128), (159 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4652 (h : IntegerParameterRepelling ⟨523437500000, 1226562500000, 11269514329⟩) : (⟨(33 / 64), (17 / 32), (39 / 32), (79 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4653 (h : ∀ c : ℂ, ‖c - (⟨(67 / 128), (159 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(33 / 64), (17 / 32), (79 / 64), (5 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(67 / 128), (159 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4654 (h : IntegerParameterRepelling ⟨546875000000, 1203125000000, 22539028654⟩) : (⟨(17 / 32), (9 / 16), (19 / 16), (39 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4655 (h : IntegerParameterRepelling ⟨546875000000, 1234375000000, 22539028654⟩) : (⟨(17 / 32), (9 / 16), (39 / 32), (5 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4656 (h : IntegerParameterRepelling ⟨593750000000, 1156250000000, 45078057304⟩) : (⟨(9 / 16), (5 / 8), (9 / 8), (19 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4657 (h : IntegerParameterRepelling ⟨593750000000, 1218750000000, 45078057304⟩) : (⟨(9 / 16), (5 / 8), (19 / 16), (5 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4658 (h : IntegerParameterRepelling ⟨687500000000, 1062500000000, 90156114605⟩) : (⟨(5 / 8), (3 / 4), 1, (9 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4659 (h : IntegerParameterRepelling ⟨687500000000, 1187500000000, 90156114605⟩) : (⟨(5 / 8), (3 / 4), (9 / 8), (5 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4660 (h : ∀ c : ℂ, ‖c - (⟨(65 / 128), (161 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1 / 2), (33 / 64), (5 / 4), (81 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(65 / 128), (161 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4661 (h : ∀ c : ℂ, ‖c - (⟨(65 / 128), (163 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1 / 2), (33 / 64), (81 / 64), (41 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(65 / 128), (163 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4662 (h : ∀ c : ℂ, ‖c - (⟨(67 / 128), (161 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(33 / 64), (17 / 32), (5 / 4), (81 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(67 / 128), (161 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4663 (h : ∀ c : ℂ, ‖c - (⟨(67 / 128), (163 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(33 / 64), (17 / 32), (81 / 64), (41 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(67 / 128), (163 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4664 (h : ∀ c : ℂ, ‖c - (⟨(65 / 128), (83 / 64), (1319941558795390354813 / 75557863725914323419136)⟩ : RationalRayDisk).center‖ ≤ ((1319941558795390354813 / 75557863725914323419136) : ℝ) → c ∉ Mandelbar) : (⟨(1 / 2), (33 / 64), (41 / 32), (21 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(65 / 128), (83 / 64), (1319941558795390354813 / 75557863725914323419136)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4665 (h : ∀ c : ℂ, ‖c - (⟨(67 / 128), (83 / 64), (1319941558795390354813 / 75557863725914323419136)⟩ : RationalRayDisk).center‖ ≤ ((1319941558795390354813 / 75557863725914323419136) : ℝ) → c ∉ Mandelbar) : (⟨(33 / 64), (17 / 32), (41 / 32), (21 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(67 / 128), (83 / 64), (1319941558795390354813 / 75557863725914323419136)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4666 (h : IntegerParameterRepelling ⟨546875000000, 1265625000000, 22539028654⟩) : (⟨(17 / 32), (9 / 16), (5 / 4), (41 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4667 (h : IntegerParameterRepelling ⟨546875000000, 1296875000000, 22539028654⟩) : (⟨(17 / 32), (9 / 16), (41 / 32), (21 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4668 (h : ∀ c : ℂ, ‖c - (⟨(33 / 64), (85 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1 / 2), (17 / 32), (21 / 16), (43 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(33 / 64), (85 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4669 (h : ∀ c : ℂ, ‖c - (⟨(33 / 64), (87 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1 / 2), (17 / 32), (43 / 32), (11 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(33 / 64), (87 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4670 (h : IntegerParameterRepelling ⟨546875000000, 1328125000000, 22539028654⟩) : (⟨(17 / 32), (9 / 16), (21 / 16), (43 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4671 (h : ∀ c : ℂ, ‖c - (⟨(35 / 64), (87 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(17 / 32), (9 / 16), (43 / 32), (11 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(35 / 64), (87 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4672 (h : IntegerParameterRepelling ⟨593750000000, 1281250000000, 45078057304⟩) : (⟨(9 / 16), (5 / 8), (5 / 4), (21 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4673 (h : IntegerParameterRepelling ⟨593750000000, 1343750000000, 45078057304⟩) : (⟨(9 / 16), (5 / 8), (21 / 16), (11 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4674 (h : ∀ c : ℂ, ‖c - (⟨(33 / 64), (45 / 32), (21119064940726245677007 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((21119064940726245677007 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(1 / 2), (17 / 32), (11 / 8), (23 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(33 / 64), (45 / 32), (21119064940726245677007 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4675 (h : ∀ c : ℂ, ‖c - (⟨(35 / 64), (89 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(17 / 32), (9 / 16), (11 / 8), (45 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(35 / 64), (89 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4676 (h : ∀ c : ℂ, ‖c - (⟨(35 / 64), (91 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(17 / 32), (9 / 16), (45 / 32), (23 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(35 / 64), (91 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4677 (h : ∀ c : ℂ, ‖c - (⟨(17 / 32), (47 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((53427477812563075941785 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1 / 2), (9 / 16), (23 / 16), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(17 / 32), (47 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4678 (h : IntegerParameterRepelling ⟨593750000000, 1406250000000, 45078057304⟩) : (⟨(9 / 16), (5 / 8), (11 / 8), (23 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4679 (h : IntegerParameterRepelling ⟨593750000000, 1468750000000, 45078057304⟩) : (⟨(9 / 16), (5 / 8), (23 / 16), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4680 (h : IntegerParameterRepelling ⟨656250000000, 1281250000000, 45078057304⟩) : (⟨(5 / 8), (11 / 16), (5 / 4), (21 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4681 (h : IntegerParameterRepelling ⟨656250000000, 1343750000000, 45078057304⟩) : (⟨(5 / 8), (11 / 16), (21 / 16), (11 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4682 (h : IntegerParameterRepelling ⟨718750000000, 1281250000000, 45078057304⟩) : (⟨(11 / 16), (3 / 4), (5 / 4), (21 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4683 (h : IntegerParameterRepelling ⟨718750000000, 1343750000000, 45078057304⟩) : (⟨(11 / 16), (3 / 4), (21 / 16), (11 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4684 (h : IntegerParameterRepelling ⟨687500000000, 1437500000000, 90156114605⟩) : (⟨(5 / 8), (3 / 4), (11 / 8), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4685 (h : IntegerParameterRepelling ⟨812500000000, 1062500000000, 90156114605⟩) : (⟨(3 / 4), (7 / 8), 1, (9 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4686 (h : IntegerParameterRepelling ⟨812500000000, 1187500000000, 90156114605⟩) : (⟨(3 / 4), (7 / 8), (9 / 8), (5 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4687 (h : IntegerParameterRepelling ⟨937500000000, 1062500000000, 90156114605⟩) : (⟨(7 / 8), 1, 1, (9 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4688 (h : IntegerParameterRepelling ⟨937500000000, 1187500000000, 90156114605⟩) : (⟨(7 / 8), 1, (9 / 8), (5 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4689 (h : IntegerParameterRepelling ⟨781250000000, 1281250000000, 45078057304⟩) : (⟨(3 / 4), (13 / 16), (5 / 4), (21 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4690 (h : IntegerParameterRepelling ⟨781250000000, 1343750000000, 45078057304⟩) : (⟨(3 / 4), (13 / 16), (21 / 16), (11 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4691 (h : IntegerParameterRepelling ⟨843750000000, 1281250000000, 45078057304⟩) : (⟨(13 / 16), (7 / 8), (5 / 4), (21 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4692 (h : IntegerParameterRepelling ⟨843750000000, 1343750000000, 45078057304⟩) : (⟨(13 / 16), (7 / 8), (21 / 16), (11 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4693 (h : IntegerParameterRepelling ⟨781250000000, 1406250000000, 45078057304⟩) : (⟨(3 / 4), (13 / 16), (11 / 8), (23 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4694 (h : IntegerParameterRepelling ⟨781250000000, 1468750000000, 45078057304⟩) : (⟨(3 / 4), (13 / 16), (23 / 16), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4695 (h : IntegerParameterRepelling ⟨828125000000, 1390625000000, 22539028654⟩) : (⟨(13 / 16), (27 / 32), (11 / 8), (45 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4696 (h : IntegerParameterRepelling ⟨828125000000, 1421875000000, 22539028654⟩) : (⟨(13 / 16), (27 / 32), (45 / 32), (23 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4697 (h : IntegerParameterRepelling ⟨859375000000, 1390625000000, 22539028654⟩) : (⟨(27 / 32), (7 / 8), (11 / 8), (45 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4698 (h : IntegerParameterRepelling ⟨859375000000, 1421875000000, 22539028654⟩) : (⟨(27 / 32), (7 / 8), (45 / 32), (23 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4699 (h : IntegerParameterRepelling ⟨828125000000, 1453125000000, 22539028654⟩) : (⟨(13 / 16), (27 / 32), (23 / 16), (47 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4700 (h : IntegerParameterRepelling ⟨828125000000, 1484375000000, 22539028654⟩) : (⟨(13 / 16), (27 / 32), (47 / 32), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4701 (h : IntegerParameterRepelling ⟨859375000000, 1453125000000, 22539028654⟩) : (⟨(27 / 32), (7 / 8), (23 / 16), (47 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4702 (h : IntegerParameterRepelling ⟨859375000000, 1484375000000, 22539028654⟩) : (⟨(27 / 32), (7 / 8), (47 / 32), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4703 (h : IntegerParameterRepelling ⟨906250000000, 1281250000000, 45078057304⟩) : (⟨(7 / 8), (15 / 16), (5 / 4), (21 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4704 (h : IntegerParameterRepelling ⟨906250000000, 1343750000000, 45078057304⟩) : (⟨(7 / 8), (15 / 16), (21 / 16), (11 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4705 (h : IntegerParameterRepelling ⟨968750000000, 1281250000000, 45078057304⟩) : (⟨(15 / 16), 1, (5 / 4), (21 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4706 (h : IntegerParameterRepelling ⟨968750000000, 1343750000000, 45078057304⟩) : (⟨(15 / 16), 1, (21 / 16), (11 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4707 (h : IntegerParameterRepelling ⟨890625000000, 1390625000000, 22539028654⟩) : (⟨(7 / 8), (29 / 32), (11 / 8), (45 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4708 (h : IntegerParameterRepelling ⟨882812500000, 1414062500000, 11269514329⟩) : (⟨(7 / 8), (57 / 64), (45 / 32), (91 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4709 (h : IntegerParameterRepelling ⟨882812500000, 1429687500000, 11269514329⟩) : (⟨(7 / 8), (57 / 64), (91 / 64), (23 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4710 (h : IntegerParameterRepelling ⟨898437500000, 1414062500000, 11269514329⟩) : (⟨(57 / 64), (29 / 32), (45 / 32), (91 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4711 (h : IntegerParameterRepelling ⟨898437500000, 1429687500000, 11269514329⟩) : (⟨(57 / 64), (29 / 32), (91 / 64), (23 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4712 (h : IntegerParameterRepelling ⟨921875000000, 1390625000000, 22539028654⟩) : (⟨(29 / 32), (15 / 16), (11 / 8), (45 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4713 (h : ∀ c : ℂ, ‖c - (⟨(117 / 128), (181 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(29 / 32), (59 / 64), (45 / 32), (91 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(117 / 128), (181 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4714 (h : ∀ c : ℂ, ‖c - (⟨(233 / 256), (183 / 128), (10559532470363122838505 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((10559532470363122838505 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(29 / 32), (117 / 128), (91 / 64), (23 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(233 / 256), (183 / 128), (10559532470363122838505 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4715 (h : ∀ c : ℂ, ‖c - (⟨(235 / 256), (183 / 128), (10559532470363122838505 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((10559532470363122838505 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(117 / 128), (59 / 64), (91 / 64), (23 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(235 / 256), (183 / 128), (10559532470363122838505 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4716 (h : ∀ c : ℂ, ‖c - (⟨(119 / 128), (181 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(59 / 64), (15 / 16), (45 / 32), (91 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(119 / 128), (181 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4717 (h : ∀ c : ℂ, ‖c - (⟨(119 / 128), (183 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(59 / 64), (15 / 16), (91 / 64), (23 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(119 / 128), (183 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4718 (h : IntegerParameterRepelling ⟨882812500000, 1445312500000, 11269514329⟩) : (⟨(7 / 8), (57 / 64), (23 / 16), (93 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4719 (h : IntegerParameterRepelling ⟨878906250000, 1457031250000, 5634757166⟩) : (⟨(7 / 8), (113 / 128), (93 / 64), (187 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4720 (h : IntegerParameterRepelling ⟨878906250000, 1464843750000, 5634757166⟩) : (⟨(7 / 8), (113 / 128), (187 / 128), (47 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4721 (h : IntegerParameterRepelling ⟨886718750000, 1457031250000, 5634757166⟩) : (⟨(113 / 128), (57 / 64), (93 / 64), (187 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4722 (h : IntegerParameterRepelling ⟨886718750000, 1464843750000, 5634757166⟩) : (⟨(113 / 128), (57 / 64), (187 / 128), (47 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4723 (h : IntegerParameterRepelling ⟨894531250000, 1441406250000, 5634757166⟩) : (⟨(57 / 64), (115 / 128), (23 / 16), (185 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4724 (h : IntegerParameterRepelling ⟨894531250000, 1449218750000, 5634757166⟩) : (⟨(57 / 64), (115 / 128), (185 / 128), (93 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4725 (h : ∀ c : ℂ, ‖c - (⟨(231 / 256), (369 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(115 / 128), (29 / 32), (23 / 16), (185 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(231 / 256), (369 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4726 (h : ∀ c : ℂ, ‖c - (⟨(231 / 256), (371 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(115 / 128), (29 / 32), (185 / 128), (93 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(231 / 256), (371 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4727 (h : ∀ c : ℂ, ‖c - (⟨(457 / 512), (373 / 256), (5279766235181561419253 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((5279766235181561419253 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(57 / 64), (229 / 256), (93 / 64), (187 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(457 / 512), (373 / 256), (5279766235181561419253 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4728 (h : ∀ c : ℂ, ‖c - (⟨(459 / 512), (373 / 256), (5279766235181561419253 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((5279766235181561419253 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(229 / 256), (115 / 128), (93 / 64), (187 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(459 / 512), (373 / 256), (5279766235181561419253 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4729 (h : ∀ c : ℂ, ‖c - (⟨(457 / 512), (749 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(57 / 64), (229 / 256), (187 / 128), (375 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(457 / 512), (749 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4730 (h : ∀ c : ℂ, ‖c - (⟨(457 / 512), (751 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(57 / 64), (229 / 256), (375 / 256), (47 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(457 / 512), (751 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4731 (h : ∀ c : ℂ, ‖c - (⟨(459 / 512), (749 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(229 / 256), (115 / 128), (187 / 128), (375 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(459 / 512), (749 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4732 (h : ∀ c : ℂ, ‖c - (⟨(459 / 512), (751 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(229 / 256), (115 / 128), (375 / 256), (47 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(459 / 512), (751 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4733 (h : ∀ c : ℂ, ‖c - (⟨(461 / 512), (373 / 256), (5279766235181561419253 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((5279766235181561419253 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(115 / 128), (231 / 256), (93 / 64), (187 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(461 / 512), (373 / 256), (5279766235181561419253 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4734 (h : ∀ c : ℂ, ‖c - (⟨(463 / 512), (373 / 256), (5279766235181561419253 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((5279766235181561419253 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(231 / 256), (29 / 32), (93 / 64), (187 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(463 / 512), (373 / 256), (5279766235181561419253 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4735 (h : ∀ c : ℂ, ‖c - (⟨(461 / 512), (749 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(115 / 128), (231 / 256), (187 / 128), (375 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(461 / 512), (749 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

end Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalParameterCover
