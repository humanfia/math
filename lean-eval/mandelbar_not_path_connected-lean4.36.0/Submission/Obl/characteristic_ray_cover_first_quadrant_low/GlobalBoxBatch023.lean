import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.RegionCover

open Submission.Obl.attachment_periodic_access_height
open Complex Set Filter Topology Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalParameterCover

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalBox2944 (h : IntegerParameterRepelling ⟨93750000000, 593750000000, 45078057304⟩) : (⟨(1 / 16), (1 / 8), (9 / 16), (5 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2945 (h : IntegerParameterRepelling ⟨31250000000, 656250000000, 45078057304⟩) : (⟨0, (1 / 16), (5 / 8), (11 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2946 (h : ∀ c : ℂ, ‖c - (⟨(1 / 64), (23 / 32), (21119064940726245677007 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((21119064940726245677007 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨0, (1 / 32), (11 / 16), (3 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1 / 64), (23 / 32), (21119064940726245677007 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2947 (h : ∀ c : ℂ, ‖c - (⟨(3 / 64), (23 / 32), (21119064940726245677007 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((21119064940726245677007 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(1 / 32), (1 / 16), (11 / 16), (3 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(3 / 64), (23 / 32), (21119064940726245677007 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2948 (h : IntegerParameterRepelling ⟨93750000000, 656250000000, 45078057304⟩) : (⟨(1 / 16), (1 / 8), (5 / 8), (11 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2949 (h : ∀ c : ℂ, ‖c - (⟨(5 / 64), (45 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1 / 16), (3 / 32), (11 / 16), (23 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(5 / 64), (45 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2950 (h : ∀ c : ℂ, ‖c - (⟨(5 / 64), (47 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1 / 16), (3 / 32), (23 / 32), (3 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(5 / 64), (47 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2951 (h : IntegerParameterRepelling ⟨109375000000, 703125000000, 22539028654⟩) : (⟨(3 / 32), (1 / 8), (11 / 16), (23 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2952 (h : ∀ c : ℂ, ‖c - (⟨(7 / 64), (47 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(3 / 32), (1 / 8), (23 / 32), (3 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7 / 64), (47 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2953 (h : IntegerParameterRepelling ⟨187500000000, 562500000000, 90156114605⟩) : (⟨(1 / 8), (1 / 4), (1 / 2), (5 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2954 (h : IntegerParameterRepelling ⟨156250000000, 656250000000, 45078057304⟩) : (⟨(1 / 8), (3 / 16), (5 / 8), (11 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2955 (h : IntegerParameterRepelling ⟨156250000000, 718750000000, 45078057304⟩) : (⟨(1 / 8), (3 / 16), (11 / 16), (3 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2956 (h : IntegerParameterRepelling ⟨218750000000, 656250000000, 45078057304⟩) : (⟨(3 / 16), (1 / 4), (5 / 8), (11 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2957 (h : IntegerParameterRepelling ⟨203125000000, 703125000000, 22539028654⟩) : (⟨(3 / 16), (7 / 32), (11 / 16), (23 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2958 (h : IntegerParameterRepelling ⟨203125000000, 734375000000, 22539028654⟩) : (⟨(3 / 16), (7 / 32), (23 / 32), (3 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2959 (h : IntegerParameterRepelling ⟨234375000000, 703125000000, 22539028654⟩) : (⟨(7 / 32), (1 / 4), (11 / 16), (23 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2960 (h : IntegerParameterRepelling ⟨234375000000, 734375000000, 22539028654⟩) : (⟨(7 / 32), (1 / 4), (23 / 32), (3 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2961 (h : ∀ c : ℂ, ‖c - (⟨(1 / 32), (25 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((53427477812563075941785 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨0, (1 / 16), (3 / 4), (13 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1 / 32), (25 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2962 (h : ∀ c : ℂ, ‖c - (⟨(1 / 32), (27 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((53427477812563075941785 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨0, (1 / 16), (13 / 16), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1 / 32), (27 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2963 (h : ∀ c : ℂ, ‖c - (⟨(5 / 64), (25 / 32), (21119064940726245677007 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((21119064940726245677007 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(1 / 16), (3 / 32), (3 / 4), (13 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(5 / 64), (25 / 32), (21119064940726245677007 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2964 (h : ∀ c : ℂ, ‖c - (⟨(7 / 64), (49 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(3 / 32), (1 / 8), (3 / 4), (25 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7 / 64), (49 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2965 (h : ∀ c : ℂ, ‖c - (⟨(7 / 64), (51 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(3 / 32), (1 / 8), (25 / 32), (13 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7 / 64), (51 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2966 (h : ∀ c : ℂ, ‖c - (⟨(5 / 64), (27 / 32), (21119064940726245677007 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((21119064940726245677007 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(1 / 16), (3 / 32), (13 / 16), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(5 / 64), (27 / 32), (21119064940726245677007 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2967 (h : ∀ c : ℂ, ‖c - (⟨(7 / 64), (27 / 32), (21119064940726245677007 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((21119064940726245677007 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(3 / 32), (1 / 8), (13 / 16), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7 / 64), (27 / 32), (21119064940726245677007 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2968 (h : ∀ c : ℂ, ‖c - (⟨(1 / 32), (15 / 16), (84476259762904982708027 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((84476259762904982708027 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨0, (1 / 16), (7 / 8), 1⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1 / 32), (15 / 16), (84476259762904982708027 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2969 (h : ∀ c : ℂ, ‖c - (⟨(3 / 32), (29 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((53427477812563075941785 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1 / 16), (1 / 8), (7 / 8), (15 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(3 / 32), (29 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2970 (h : ∀ c : ℂ, ‖c - (⟨(3 / 32), (31 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((53427477812563075941785 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1 / 16), (1 / 8), (15 / 16), 1⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(3 / 32), (31 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2971 (h : ∀ c : ℂ, ‖c - (⟨(9 / 64), (49 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1 / 8), (5 / 32), (3 / 4), (25 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(9 / 64), (49 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2972 (h : ∀ c : ℂ, ‖c - (⟨(9 / 64), (51 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1 / 8), (5 / 32), (25 / 32), (13 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(9 / 64), (51 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2973 (h : IntegerParameterRepelling ⟨171875000000, 765625000000, 22539028654⟩) : (⟨(5 / 32), (3 / 16), (3 / 4), (25 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2974 (h : ∀ c : ℂ, ‖c - (⟨(21 / 128), (51 / 64), (1319941558795390354813 / 75557863725914323419136)⟩ : RationalRayDisk).center‖ ≤ ((1319941558795390354813 / 75557863725914323419136) : ℝ) → c ∉ Mandelbar) : (⟨(5 / 32), (11 / 64), (25 / 32), (13 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(21 / 128), (51 / 64), (1319941558795390354813 / 75557863725914323419136)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2975 (h : ∀ c : ℂ, ‖c - (⟨(23 / 128), (51 / 64), (1319941558795390354813 / 75557863725914323419136)⟩ : RationalRayDisk).center‖ ≤ ((1319941558795390354813 / 75557863725914323419136) : ℝ) → c ∉ Mandelbar) : (⟨(11 / 64), (3 / 16), (25 / 32), (13 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(23 / 128), (51 / 64), (1319941558795390354813 / 75557863725914323419136)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2976 (h : ∀ c : ℂ, ‖c - (⟨(9 / 64), (27 / 32), (21119064940726245677007 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((21119064940726245677007 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(1 / 8), (5 / 32), (13 / 16), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(9 / 64), (27 / 32), (21119064940726245677007 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2977 (h : ∀ c : ℂ, ‖c - (⟨(11 / 64), (53 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(5 / 32), (3 / 16), (13 / 16), (27 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(11 / 64), (53 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2978 (h : ∀ c : ℂ, ‖c - (⟨(11 / 64), (55 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(5 / 32), (3 / 16), (27 / 32), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(11 / 64), (55 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2979 (h : IntegerParameterRepelling ⟨203125000000, 765625000000, 22539028654⟩) : (⟨(3 / 16), (7 / 32), (3 / 4), (25 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2980 (h : ∀ c : ℂ, ‖c - (⟨(25 / 128), (101 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(3 / 16), (13 / 64), (25 / 32), (51 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(25 / 128), (101 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2981 (h : ∀ c : ℂ, ‖c - (⟨(25 / 128), (103 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(3 / 16), (13 / 64), (51 / 64), (13 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(25 / 128), (103 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2982 (h : ∀ c : ℂ, ‖c - (⟨(27 / 128), (101 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(13 / 64), (7 / 32), (25 / 32), (51 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(27 / 128), (101 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2983 (h : ∀ c : ℂ, ‖c - (⟨(27 / 128), (103 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(13 / 64), (7 / 32), (51 / 64), (13 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(27 / 128), (103 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2984 (h : IntegerParameterRepelling ⟨234375000000, 765625000000, 22539028654⟩) : (⟨(7 / 32), (1 / 4), (3 / 4), (25 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2985 (h : IntegerParameterRepelling ⟨234375000000, 796875000000, 22539028654⟩) : (⟨(7 / 32), (1 / 4), (25 / 32), (13 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2986 (h : ∀ c : ℂ, ‖c - (⟨(25 / 128), (53 / 64), (1319941558795390354813 / 75557863725914323419136)⟩ : RationalRayDisk).center‖ ≤ ((1319941558795390354813 / 75557863725914323419136) : ℝ) → c ∉ Mandelbar) : (⟨(3 / 16), (13 / 64), (13 / 16), (27 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(25 / 128), (53 / 64), (1319941558795390354813 / 75557863725914323419136)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2987 (h : ∀ c : ℂ, ‖c - (⟨(27 / 128), (105 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(13 / 64), (7 / 32), (13 / 16), (53 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(27 / 128), (105 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2988 (h : ∀ c : ℂ, ‖c - (⟨(27 / 128), (107 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(13 / 64), (7 / 32), (53 / 64), (27 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(27 / 128), (107 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2989 (h : ∀ c : ℂ, ‖c - (⟨(13 / 64), (55 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(3 / 16), (7 / 32), (27 / 32), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(13 / 64), (55 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2990 (h : ∀ c : ℂ, ‖c - (⟨(29 / 128), (105 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(7 / 32), (15 / 64), (13 / 16), (53 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29 / 128), (105 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2991 (h : ∀ c : ℂ, ‖c - (⟨(29 / 128), (107 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(7 / 32), (15 / 64), (53 / 64), (27 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29 / 128), (107 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2992 (h : IntegerParameterRepelling ⟨242187500000, 820312500000, 11269514329⟩) : (⟨(15 / 64), (1 / 4), (13 / 16), (53 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2993 (h : ∀ c : ℂ, ‖c - (⟨(61 / 256), (107 / 128), (10559532470363122838505 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((10559532470363122838505 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(15 / 64), (31 / 128), (53 / 64), (27 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(61 / 256), (107 / 128), (10559532470363122838505 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2994 (h : ∀ c : ℂ, ‖c - (⟨(63 / 256), (107 / 128), (10559532470363122838505 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((10559532470363122838505 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(31 / 128), (1 / 4), (53 / 64), (27 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(63 / 256), (107 / 128), (10559532470363122838505 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2995 (h : ∀ c : ℂ, ‖c - (⟨(29 / 128), (109 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(7 / 32), (15 / 64), (27 / 32), (55 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29 / 128), (109 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2996 (h : ∀ c : ℂ, ‖c - (⟨(29 / 128), (111 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(7 / 32), (15 / 64), (55 / 64), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29 / 128), (111 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2997 (h : ∀ c : ℂ, ‖c - (⟨(31 / 128), (109 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(15 / 64), (1 / 4), (27 / 32), (55 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(31 / 128), (109 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2998 (h : ∀ c : ℂ, ‖c - (⟨(31 / 128), (111 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(15 / 64), (1 / 4), (55 / 64), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(31 / 128), (111 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2999 (h : ∀ c : ℂ, ‖c - (⟨(9 / 64), (29 / 32), (21119064940726245677007 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((21119064940726245677007 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(1 / 8), (5 / 32), (7 / 8), (15 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(9 / 64), (29 / 32), (21119064940726245677007 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3000 (h : ∀ c : ℂ, ‖c - (⟨(11 / 64), (57 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(5 / 32), (3 / 16), (7 / 8), (29 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(11 / 64), (57 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3001 (h : ∀ c : ℂ, ‖c - (⟨(11 / 64), (59 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(5 / 32), (3 / 16), (29 / 32), (15 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(11 / 64), (59 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3002 (h : ∀ c : ℂ, ‖c - (⟨(5 / 32), (31 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((53427477812563075941785 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1 / 8), (3 / 16), (15 / 16), 1⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(5 / 32), (31 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3003 (h : ∀ c : ℂ, ‖c - (⟨(13 / 64), (57 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(3 / 16), (7 / 32), (7 / 8), (29 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(13 / 64), (57 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3004 (h : ∀ c : ℂ, ‖c - (⟨(13 / 64), (59 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(3 / 16), (7 / 32), (29 / 32), (15 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(13 / 64), (59 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3005 (h : ∀ c : ℂ, ‖c - (⟨(29 / 128), (57 / 64), (1319941558795390354813 / 75557863725914323419136)⟩ : RationalRayDisk).center‖ ≤ ((1319941558795390354813 / 75557863725914323419136) : ℝ) → c ∉ Mandelbar) : (⟨(7 / 32), (15 / 64), (7 / 8), (29 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29 / 128), (57 / 64), (1319941558795390354813 / 75557863725914323419136)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3006 (h : ∀ c : ℂ, ‖c - (⟨(31 / 128), (113 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(15 / 64), (1 / 4), (7 / 8), (57 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(31 / 128), (113 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3007 (h : ∀ c : ℂ, ‖c - (⟨(31 / 128), (115 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(15 / 64), (1 / 4), (57 / 64), (29 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(31 / 128), (115 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3008 (h : ∀ c : ℂ, ‖c - (⟨(15 / 64), (59 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(7 / 32), (1 / 4), (29 / 32), (15 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(15 / 64), (59 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3009 (h : ∀ c : ℂ, ‖c - (⟨(13 / 64), (61 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(3 / 16), (7 / 32), (15 / 16), (31 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(13 / 64), (61 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3010 (h : ∀ c : ℂ, ‖c - (⟨(13 / 64), (63 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(3 / 16), (7 / 32), (31 / 32), 1⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(13 / 64), (63 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3011 (h : ∀ c : ℂ, ‖c - (⟨(15 / 64), (61 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(7 / 32), (1 / 4), (15 / 16), (31 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(15 / 64), (61 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3012 (h : ∀ c : ℂ, ‖c - (⟨(15 / 64), (63 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(7 / 32), (1 / 4), (31 / 32), 1⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(15 / 64), (63 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3013 (h : IntegerParameterRepelling ⟨312500000000, 562500000000, 90156114605⟩) : (⟨(1 / 4), (3 / 8), (1 / 2), (5 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3014 (h : IntegerParameterRepelling ⟨281250000000, 656250000000, 45078057304⟩) : (⟨(1 / 4), (5 / 16), (5 / 8), (11 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3015 (h : IntegerParameterRepelling ⟨281250000000, 718750000000, 45078057304⟩) : (⟨(1 / 4), (5 / 16), (11 / 16), (3 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3016 (h : IntegerParameterRepelling ⟨343750000000, 656250000000, 45078057304⟩) : (⟨(5 / 16), (3 / 8), (5 / 8), (11 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3017 (h : IntegerParameterRepelling ⟨343750000000, 718750000000, 45078057304⟩) : (⟨(5 / 16), (3 / 8), (11 / 16), (3 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3018 (h : IntegerParameterRepelling ⟨437500000000, 562500000000, 90156114605⟩) : (⟨(3 / 8), (1 / 2), (1 / 2), (5 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3019 (h : IntegerParameterRepelling ⟨437500000000, 687500000000, 90156114605⟩) : (⟨(3 / 8), (1 / 2), (5 / 8), (3 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3020 (h : IntegerParameterRepelling ⟨265625000000, 765625000000, 22539028654⟩) : (⟨(1 / 4), (9 / 32), (3 / 4), (25 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3021 (h : IntegerParameterRepelling ⟨257812500000, 789062500000, 11269514329⟩) : (⟨(1 / 4), (17 / 64), (25 / 32), (51 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3022 (h : IntegerParameterRepelling ⟨257812500000, 804687500000, 11269514329⟩) : (⟨(1 / 4), (17 / 64), (51 / 64), (13 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3023 (h : IntegerParameterRepelling ⟨273437500000, 789062500000, 11269514329⟩) : (⟨(17 / 64), (9 / 32), (25 / 32), (51 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3024 (h : IntegerParameterRepelling ⟨273437500000, 804687500000, 11269514329⟩) : (⟨(17 / 64), (9 / 32), (51 / 64), (13 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3025 (h : IntegerParameterRepelling ⟨296875000000, 765625000000, 22539028654⟩) : (⟨(9 / 32), (5 / 16), (3 / 4), (25 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3026 (h : IntegerParameterRepelling ⟨296875000000, 796875000000, 22539028654⟩) : (⟨(9 / 32), (5 / 16), (25 / 32), (13 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3027 (h : IntegerParameterRepelling ⟨257812500000, 820312500000, 11269514329⟩) : (⟨(1 / 4), (17 / 64), (13 / 16), (53 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3028 (h : IntegerParameterRepelling ⟨257812500000, 835937500000, 11269514329⟩) : (⟨(1 / 4), (17 / 64), (53 / 64), (27 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3029 (h : IntegerParameterRepelling ⟨273437500000, 820312500000, 11269514329⟩) : (⟨(17 / 64), (9 / 32), (13 / 16), (53 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3030 (h : IntegerParameterRepelling ⟨273437500000, 835937500000, 11269514329⟩) : (⟨(17 / 64), (9 / 32), (53 / 64), (27 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3031 (h : ∀ c : ℂ, ‖c - (⟨(65 / 256), (109 / 128), (10559532470363122838505 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((10559532470363122838505 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1 / 4), (33 / 128), (27 / 32), (55 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(65 / 256), (109 / 128), (10559532470363122838505 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3032 (h : ∀ c : ℂ, ‖c - (⟨(67 / 256), (217 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(33 / 128), (17 / 64), (27 / 32), (109 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(67 / 256), (217 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3033 (h : ∀ c : ℂ, ‖c - (⟨(67 / 256), (219 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(33 / 128), (17 / 64), (109 / 128), (55 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(67 / 256), (219 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3034 (h : ∀ c : ℂ, ‖c - (⟨(65 / 256), (111 / 128), (10559532470363122838505 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((10559532470363122838505 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1 / 4), (33 / 128), (55 / 64), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(65 / 256), (111 / 128), (10559532470363122838505 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3035 (h : ∀ c : ℂ, ‖c - (⟨(67 / 256), (111 / 128), (10559532470363122838505 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((10559532470363122838505 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(33 / 128), (17 / 64), (55 / 64), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(67 / 256), (111 / 128), (10559532470363122838505 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3036 (h : ∀ c : ℂ, ‖c - (⟨(69 / 256), (217 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(17 / 64), (35 / 128), (27 / 32), (109 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(69 / 256), (217 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3037 (h : ∀ c : ℂ, ‖c - (⟨(69 / 256), (219 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(17 / 64), (35 / 128), (109 / 128), (55 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(69 / 256), (219 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3038 (h : IntegerParameterRepelling ⟨277343750000, 847656250000, 5634757166⟩) : (⟨(35 / 128), (9 / 32), (27 / 32), (109 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3039 (h : IntegerParameterRepelling ⟨277343750000, 855468750000, 5634757166⟩) : (⟨(35 / 128), (9 / 32), (109 / 128), (55 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3040 (h : ∀ c : ℂ, ‖c - (⟨(69 / 256), (221 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(17 / 64), (35 / 128), (55 / 64), (111 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(69 / 256), (221 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3041 (h : ∀ c : ℂ, ‖c - (⟨(69 / 256), (223 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(17 / 64), (35 / 128), (111 / 128), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(69 / 256), (223 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3042 (h : ∀ c : ℂ, ‖c - (⟨(71 / 256), (221 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(35 / 128), (9 / 32), (55 / 64), (111 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(71 / 256), (221 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3043 (h : ∀ c : ℂ, ‖c - (⟨(71 / 256), (223 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(35 / 128), (9 / 32), (111 / 128), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(71 / 256), (223 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3044 (h : IntegerParameterRepelling ⟨285156250000, 816406250000, 5634757166⟩) : (⟨(9 / 32), (37 / 128), (13 / 16), (105 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3045 (h : IntegerParameterRepelling ⟨285156250000, 824218750000, 5634757166⟩) : (⟨(9 / 32), (37 / 128), (105 / 128), (53 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3046 (h : IntegerParameterRepelling ⟨292968750000, 816406250000, 5634757166⟩) : (⟨(37 / 128), (19 / 64), (13 / 16), (105 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3047 (h : IntegerParameterRepelling ⟨292968750000, 824218750000, 5634757166⟩) : (⟨(37 / 128), (19 / 64), (105 / 128), (53 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3048 (h : IntegerParameterRepelling ⟨285156250000, 832031250000, 5634757166⟩) : (⟨(9 / 32), (37 / 128), (53 / 64), (107 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3049 (h : IntegerParameterRepelling ⟨285156250000, 839843750000, 5634757166⟩) : (⟨(9 / 32), (37 / 128), (107 / 128), (27 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3050 (h : IntegerParameterRepelling ⟨292968750000, 832031250000, 5634757166⟩) : (⟨(37 / 128), (19 / 64), (53 / 64), (107 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3051 (h : IntegerParameterRepelling ⟨291015625000, 837890625000, 2817378585⟩) : (⟨(37 / 128), (75 / 256), (107 / 128), (215 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3052 (h : IntegerParameterRepelling ⟨291015625000, 841796875000, 2817378585⟩) : (⟨(37 / 128), (75 / 256), (215 / 256), (27 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3053 (h : IntegerParameterRepelling ⟨294921875000, 837890625000, 2817378585⟩) : (⟨(75 / 256), (19 / 64), (107 / 128), (215 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3054 (h : IntegerParameterRepelling ⟨294921875000, 841796875000, 2817378585⟩) : (⟨(75 / 256), (19 / 64), (215 / 256), (27 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3055 (h : IntegerParameterRepelling ⟨304687500000, 820312500000, 11269514329⟩) : (⟨(19 / 64), (5 / 16), (13 / 16), (53 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3056 (h : IntegerParameterRepelling ⟨300781250000, 832031250000, 5634757166⟩) : (⟨(19 / 64), (39 / 128), (53 / 64), (107 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3057 (h : IntegerParameterRepelling ⟨298828125000, 837890625000, 2817378585⟩) : (⟨(19 / 64), (77 / 256), (107 / 128), (215 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3058 (h : IntegerParameterRepelling ⟨298828125000, 841796875000, 2817378585⟩) : (⟨(19 / 64), (77 / 256), (215 / 256), (27 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3059 (h : IntegerParameterRepelling ⟨302734375000, 837890625000, 2817378585⟩) : (⟨(77 / 256), (39 / 128), (107 / 128), (215 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3060 (h : IntegerParameterRepelling ⟨302734375000, 841796875000, 2817378585⟩) : (⟨(77 / 256), (39 / 128), (215 / 256), (27 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3061 (h : IntegerParameterRepelling ⟨308593750000, 832031250000, 5634757166⟩) : (⟨(39 / 128), (5 / 16), (53 / 64), (107 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3062 (h : IntegerParameterRepelling ⟨308593750000, 839843750000, 5634757166⟩) : (⟨(39 / 128), (5 / 16), (107 / 128), (27 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3063 (h : IntegerParameterRepelling ⟨285156250000, 847656250000, 5634757166⟩) : (⟨(9 / 32), (37 / 128), (27 / 32), (109 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3064 (h : IntegerParameterRepelling ⟨285156250000, 855468750000, 5634757166⟩) : (⟨(9 / 32), (37 / 128), (109 / 128), (55 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3065 (h : IntegerParameterRepelling ⟨292968750000, 847656250000, 5634757166⟩) : (⟨(37 / 128), (19 / 64), (27 / 32), (109 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3066 (h : IntegerParameterRepelling ⟨292968750000, 855468750000, 5634757166⟩) : (⟨(37 / 128), (19 / 64), (109 / 128), (55 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3067 (h : ∀ c : ℂ, ‖c - (⟨(145 / 512), (221 / 256), (5279766235181561419253 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((5279766235181561419253 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(9 / 32), (73 / 256), (55 / 64), (111 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(145 / 512), (221 / 256), (5279766235181561419253 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3068 (h : ∀ c : ℂ, ‖c - (⟨(147 / 512), (441 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(73 / 256), (37 / 128), (55 / 64), (221 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(147 / 512), (441 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3069 (h : ∀ c : ℂ, ‖c - (⟨(147 / 512), (443 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(73 / 256), (37 / 128), (221 / 256), (111 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(147 / 512), (443 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3070 (h : ∀ c : ℂ, ‖c - (⟨(73 / 256), (223 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(9 / 32), (37 / 128), (111 / 128), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(73 / 256), (223 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3071 (h : ∀ c : ℂ, ‖c - (⟨(149 / 512), (441 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(37 / 128), (75 / 256), (55 / 64), (221 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(149 / 512), (441 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

end Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalParameterCover
