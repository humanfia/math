import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalParameterCover

open Submission.Obl.attachment_periodic_access_height

open Complex Set Filter Topology Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar
namespace Submission.Obl.characteristic_ray_cover_lower_half.GlobalParameterCover
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalBox2456 (h : ∀ c : ℂ, ‖c - (⟨(1 / 8), (-15 / 8), (213709911250252303767137 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((213709911250252303767137 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨0, (1 / 4), -2, (-7 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1 / 8), (-15 / 8), (213709911250252303767137 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2457 (h : ∀ c : ℂ, ‖c - (⟨(1 / 8), (-13 / 8), (213709911250252303767137 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((213709911250252303767137 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨0, (1 / 4), (-7 / 4), (-3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1 / 8), (-13 / 8), (213709911250252303767137 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2458 (h : ∀ c : ℂ, ‖c - (⟨(3 / 8), (-15 / 8), (213709911250252303767137 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((213709911250252303767137 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1 / 4), (1 / 2), -2, (-7 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(3 / 8), (-15 / 8), (213709911250252303767137 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2459 (h : IntegerParameterRepelling ⟨375000000000, -1625000000000, 180312229206⟩) : (⟨(1 / 4), (1 / 2), (-7 / 4), (-3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2460 (h : IntegerParameterRepelling ⟨125000000000, -1375000000000, 180312229206⟩) : (⟨0, (1 / 4), (-3 / 2), (-5 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2461 (h : IntegerParameterRepelling ⟨125000000000, -1125000000000, 180312229206⟩) : (⟨0, (1 / 4), (-5 / 4), -1⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2462 (h : IntegerParameterRepelling ⟨375000000000, -1375000000000, 180312229206⟩) : (⟨(1 / 4), (1 / 2), (-3 / 2), (-5 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2463 (h : IntegerParameterRepelling ⟨375000000000, -1125000000000, 180312229206⟩) : (⟨(1 / 4), (1 / 2), (-5 / 4), -1⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2464 (h : IntegerParameterRepelling ⟨625000000000, -1875000000000, 180312229206⟩) : (⟨(1 / 2), (3 / 4), -2, (-7 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2465 (h : IntegerParameterRepelling ⟨625000000000, -1625000000000, 180312229206⟩) : (⟨(1 / 2), (3 / 4), (-7 / 4), (-3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2466 : (⟨(3 / 4), (7 / 8), -2, (-15 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.outside (by decide +kernel)

theorem globalBox2467 (h : IntegerParameterRepelling ⟨812500000000, -1812500000000, 90156114605⟩) : (⟨(3 / 4), (7 / 8), (-15 / 8), (-7 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2468 : (⟨(7 / 8), 1, -2, (-15 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.outside (by decide +kernel)

theorem globalBox2469 : (⟨(7 / 8), (15 / 16), (-15 / 8), (-29 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.outside (by decide +kernel)

theorem globalBox2470 (h : ∀ c : ℂ, ‖c - (⟨(57 / 64), (-57 / 32), (21119064940726245677007 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((21119064940726245677007 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(7 / 8), (29 / 32), (-29 / 16), (-7 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(57 / 64), (-57 / 32), (21119064940726245677007 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2471 (h : ∀ c : ℂ, ‖c - (⟨(59 / 64), (-57 / 32), (21119064940726245677007 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((21119064940726245677007 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(29 / 32), (15 / 16), (-29 / 16), (-7 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(59 / 64), (-57 / 32), (21119064940726245677007 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2472 : (⟨(15 / 16), 1, (-15 / 8), (-29 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.outside (by decide +kernel)

theorem globalBox2473 : (⟨(15 / 16), (31 / 32), (-29 / 16), (-57 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.outside (by decide +kernel)

theorem globalBox2474 (h : ∀ c : ℂ, ‖c - (⟨(121 / 128), (-113 / 64), (1319941558795390354813 / 75557863725914323419136)⟩ : RationalRayDisk).center‖ ≤ ((1319941558795390354813 / 75557863725914323419136) : ℝ) → c ∉ Mandelbar) : (⟨(15 / 16), (61 / 64), (-57 / 32), (-7 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(121 / 128), (-113 / 64), (1319941558795390354813 / 75557863725914323419136)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2475 (h : ∀ c : ℂ, ‖c - (⟨(123 / 128), (-113 / 64), (1319941558795390354813 / 75557863725914323419136)⟩ : RationalRayDisk).center‖ ≤ ((1319941558795390354813 / 75557863725914323419136) : ℝ) → c ∉ Mandelbar) : (⟨(61 / 64), (31 / 32), (-57 / 32), (-7 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(123 / 128), (-113 / 64), (1319941558795390354813 / 75557863725914323419136)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2476 : (⟨(31 / 32), 1, (-29 / 16), (-7 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.outside (by decide +kernel)

theorem globalBox2477 (h : IntegerParameterRepelling ⟨812500000000, -1687500000000, 90156114605⟩) : (⟨(3 / 4), (7 / 8), (-7 / 4), (-13 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2478 (h : IntegerParameterRepelling ⟨812500000000, -1562500000000, 90156114605⟩) : (⟨(3 / 4), (7 / 8), (-13 / 8), (-3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2479 (h : ∀ c : ℂ, ‖c - (⟨(57 / 64), (-111 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(7 / 8), (29 / 32), (-7 / 4), (-55 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(57 / 64), (-111 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2480 (h : ∀ c : ℂ, ‖c - (⟨(57 / 64), (-109 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(7 / 8), (29 / 32), (-55 / 32), (-27 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(57 / 64), (-109 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2481 (h : ∀ c : ℂ, ‖c - (⟨(117 / 128), (-111 / 64), (1319941558795390354813 / 75557863725914323419136)⟩ : RationalRayDisk).center‖ ≤ ((1319941558795390354813 / 75557863725914323419136) : ℝ) → c ∉ Mandelbar) : (⟨(29 / 32), (59 / 64), (-7 / 4), (-55 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(117 / 128), (-111 / 64), (1319941558795390354813 / 75557863725914323419136)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2482 (h : ∀ c : ℂ, ‖c - (⟨(119 / 128), (-111 / 64), (1319941558795390354813 / 75557863725914323419136)⟩ : RationalRayDisk).center‖ ≤ ((1319941558795390354813 / 75557863725914323419136) : ℝ) → c ∉ Mandelbar) : (⟨(59 / 64), (15 / 16), (-7 / 4), (-55 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(119 / 128), (-111 / 64), (1319941558795390354813 / 75557863725914323419136)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2483 (h : ∀ c : ℂ, ‖c - (⟨(117 / 128), (-219 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(29 / 32), (59 / 64), (-55 / 32), (-109 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(117 / 128), (-219 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2484 (h : ∀ c : ℂ, ‖c - (⟨(117 / 128), (-217 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(29 / 32), (59 / 64), (-109 / 64), (-27 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(117 / 128), (-217 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2485 (h : ∀ c : ℂ, ‖c - (⟨(119 / 128), (-219 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(59 / 64), (15 / 16), (-55 / 32), (-109 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(119 / 128), (-219 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2486 (h : ∀ c : ℂ, ‖c - (⟨(119 / 128), (-217 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(59 / 64), (15 / 16), (-109 / 64), (-27 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(119 / 128), (-217 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2487 (h : IntegerParameterRepelling ⟨890625000000, -1671875000000, 22539028654⟩) : (⟨(7 / 8), (29 / 32), (-27 / 16), (-53 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2488 (h : IntegerParameterRepelling ⟨890625000000, -1640625000000, 22539028654⟩) : (⟨(7 / 8), (29 / 32), (-53 / 32), (-13 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2489 (h : ∀ c : ℂ, ‖c - (⟨(117 / 128), (-215 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(29 / 32), (59 / 64), (-27 / 16), (-107 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(117 / 128), (-215 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2490 (h : IntegerParameterRepelling ⟨914062500000, -1664062500000, 11269514329⟩) : (⟨(29 / 32), (59 / 64), (-107 / 64), (-53 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2491 (h : IntegerParameterRepelling ⟨929687500000, -1679687500000, 11269514329⟩) : (⟨(59 / 64), (15 / 16), (-27 / 16), (-107 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2492 (h : IntegerParameterRepelling ⟨929687500000, -1664062500000, 11269514329⟩) : (⟨(59 / 64), (15 / 16), (-107 / 64), (-53 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2493 (h : IntegerParameterRepelling ⟨921875000000, -1640625000000, 22539028654⟩) : (⟨(29 / 32), (15 / 16), (-53 / 32), (-13 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2494 (h : ∀ c : ℂ, ‖c - (⟨(121 / 128), (-223 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(15 / 16), (61 / 64), (-7 / 4), (-111 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(121 / 128), (-223 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2495 (h : ∀ c : ℂ, ‖c - (⟨(121 / 128), (-221 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(15 / 16), (61 / 64), (-111 / 64), (-55 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(121 / 128), (-221 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2496 (h : ∀ c : ℂ, ‖c - (⟨(123 / 128), (-223 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(61 / 64), (31 / 32), (-7 / 4), (-111 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(123 / 128), (-223 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2497 (h : ∀ c : ℂ, ‖c - (⟨(245 / 256), (-221 / 128), (10559532470363122838505 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((10559532470363122838505 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(61 / 64), (123 / 128), (-111 / 64), (-55 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(245 / 256), (-221 / 128), (10559532470363122838505 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2498 (h : ∀ c : ℂ, ‖c - (⟨(247 / 256), (-221 / 128), (10559532470363122838505 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((10559532470363122838505 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(123 / 128), (31 / 32), (-111 / 64), (-55 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(247 / 256), (-221 / 128), (10559532470363122838505 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2499 (h : ∀ c : ℂ, ‖c - (⟨(121 / 128), (-219 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(15 / 16), (61 / 64), (-55 / 32), (-109 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(121 / 128), (-219 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2500 (h : ∀ c : ℂ, ‖c - (⟨(241 / 256), (-217 / 128), (10559532470363122838505 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((10559532470363122838505 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(15 / 16), (121 / 128), (-109 / 64), (-27 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(241 / 256), (-217 / 128), (10559532470363122838505 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2501 (h : ∀ c : ℂ, ‖c - (⟨(243 / 256), (-435 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(121 / 128), (61 / 64), (-109 / 64), (-217 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(243 / 256), (-435 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2502 (h : ∀ c : ℂ, ‖c - (⟨(243 / 256), (-433 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(121 / 128), (61 / 64), (-217 / 128), (-27 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(243 / 256), (-433 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2503 (h : ∀ c : ℂ, ‖c - (⟨(245 / 256), (-439 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(61 / 64), (123 / 128), (-55 / 32), (-219 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(245 / 256), (-439 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2504 (h : ∀ c : ℂ, ‖c - (⟨(245 / 256), (-437 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(61 / 64), (123 / 128), (-219 / 128), (-109 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(245 / 256), (-437 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2505 (h : ∀ c : ℂ, ‖c - (⟨(247 / 256), (-439 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(123 / 128), (31 / 32), (-55 / 32), (-219 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(247 / 256), (-439 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2506 (h : ∀ c : ℂ, ‖c - (⟨(493 / 512), (-437 / 256), (5279766235181561419253 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((5279766235181561419253 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(123 / 128), (247 / 256), (-219 / 128), (-109 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(493 / 512), (-437 / 256), (5279766235181561419253 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2507 (h : ∀ c : ℂ, ‖c - (⟨(495 / 512), (-437 / 256), (5279766235181561419253 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((5279766235181561419253 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(247 / 256), (31 / 32), (-219 / 128), (-109 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(495 / 512), (-437 / 256), (5279766235181561419253 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2508 (h : ∀ c : ℂ, ‖c - (⟨(245 / 256), (-435 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(61 / 64), (123 / 128), (-109 / 64), (-217 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(245 / 256), (-435 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2509 (h : ∀ c : ℂ, ‖c - (⟨(489 / 512), (-433 / 256), (5279766235181561419253 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((5279766235181561419253 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(61 / 64), (245 / 256), (-217 / 128), (-27 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(489 / 512), (-433 / 256), (5279766235181561419253 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2510 (h : ∀ c : ℂ, ‖c - (⟨(491 / 512), (-433 / 256), (5279766235181561419253 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((5279766235181561419253 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(245 / 256), (123 / 128), (-217 / 128), (-27 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(491 / 512), (-433 / 256), (5279766235181561419253 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2511 (h : ∀ c : ℂ, ‖c - (⟨(493 / 512), (-435 / 256), (5279766235181561419253 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((5279766235181561419253 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(123 / 128), (247 / 256), (-109 / 64), (-217 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(493 / 512), (-435 / 256), (5279766235181561419253 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2512 (h : ∀ c : ℂ, ‖c - (⟨(495 / 512), (-871 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(247 / 256), (31 / 32), (-109 / 64), (-435 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(495 / 512), (-871 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2513 (h : ∀ c : ℂ, ‖c - (⟨(495 / 512), (-869 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(247 / 256), (31 / 32), (-435 / 256), (-217 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(495 / 512), (-869 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2514 (h : ∀ c : ℂ, ‖c - (⟨(493 / 512), (-867 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(123 / 128), (247 / 256), (-217 / 128), (-433 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(493 / 512), (-867 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2515 (h : ∀ c : ℂ, ‖c - (⟨(493 / 512), (-865 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(123 / 128), (247 / 256), (-433 / 256), (-27 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(493 / 512), (-865 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2516 (h : ∀ c : ℂ, ‖c - (⟨(989 / 1024), (-867 / 512), (2639883117590780709627 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((2639883117590780709627 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(247 / 256), (495 / 512), (-217 / 128), (-433 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(989 / 1024), (-867 / 512), (2639883117590780709627 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2517 (h : ∀ c : ℂ, ‖c - (⟨(991 / 1024), (-1735 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(495 / 512), (31 / 32), (-217 / 128), (-867 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(991 / 1024), (-1735 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2518 (h : ∀ c : ℂ, ‖c - (⟨(991 / 1024), (-1733 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(495 / 512), (31 / 32), (-867 / 512), (-433 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(991 / 1024), (-1733 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2519 (h : ∀ c : ℂ, ‖c - (⟨(989 / 1024), (-1731 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(247 / 256), (495 / 512), (-433 / 256), (-865 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(989 / 1024), (-1731 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2520 (h : ∀ c : ℂ, ‖c - (⟨(989 / 1024), (-1729 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(247 / 256), (495 / 512), (-865 / 512), (-27 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(989 / 1024), (-1729 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2521 (h : ∀ c : ℂ, ‖c - (⟨(991 / 1024), (-1731 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(495 / 512), (31 / 32), (-433 / 256), (-865 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(991 / 1024), (-1731 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2522 (h : ∀ c : ℂ, ‖c - (⟨(1981 / 2048), (-1729 / 1024), (659970779397695177407 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((659970779397695177407 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(495 / 512), (991 / 1024), (-865 / 512), (-27 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1981 / 2048), (-1729 / 1024), (659970779397695177407 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2523 (h : ∀ c : ℂ, ‖c - (⟨(1983 / 2048), (-3459 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(991 / 1024), (31 / 32), (-865 / 512), (-1729 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1983 / 2048), (-3459 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2524 (h : ∀ c : ℂ, ‖c - (⟨(1983 / 2048), (-3457 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(991 / 1024), (31 / 32), (-1729 / 1024), (-27 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1983 / 2048), (-3457 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2525 (h : IntegerParameterRepelling ⟨976562500000, -1742187500000, 11269514329⟩) : (⟨(31 / 32), (63 / 64), (-7 / 4), (-111 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2526 (h : IntegerParameterRepelling ⟨976562500000, -1726562500000, 11269514329⟩) : (⟨(31 / 32), (63 / 64), (-111 / 64), (-55 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2527 : (⟨(63 / 64), (127 / 128), (-7 / 4), (-223 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.outside (by decide +kernel)

theorem globalBox2528 (h : IntegerParameterRepelling ⟨988281250000, -1738281250000, 5634757166⟩) : (⟨(63 / 64), (127 / 128), (-223 / 128), (-111 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2529 : (⟨(127 / 128), 1, (-7 / 4), (-223 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.outside (by decide +kernel)

theorem globalBox2530 (h : IntegerParameterRepelling ⟨996093750000, -1738281250000, 5634757166⟩) : (⟨(127 / 128), 1, (-223 / 128), (-111 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2531 (h : IntegerParameterRepelling ⟨988281250000, -1730468750000, 5634757166⟩) : (⟨(63 / 64), (127 / 128), (-111 / 64), (-221 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2532 (h : IntegerParameterRepelling ⟨988281250000, -1722656250000, 5634757166⟩) : (⟨(63 / 64), (127 / 128), (-221 / 128), (-55 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2533 (h : IntegerParameterRepelling ⟨994140625000, -1732421875000, 2817378585⟩) : (⟨(127 / 128), (255 / 256), (-111 / 64), (-443 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2534 (h : IntegerParameterRepelling ⟨994140625000, -1728515625000, 2817378585⟩) : (⟨(127 / 128), (255 / 256), (-443 / 256), (-221 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2535 (h : IntegerParameterRepelling ⟨997070312500, -1733398437500, 1408689294⟩) : (⟨(255 / 256), (511 / 512), (-111 / 64), (-887 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2536 (h : IntegerParameterRepelling ⟨997070312500, -1731445312500, 1408689294⟩) : (⟨(255 / 256), (511 / 512), (-887 / 512), (-443 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2537 (h : IntegerParameterRepelling ⟨999023437500, -1733398437500, 1408689294⟩) : (⟨(511 / 512), 1, (-111 / 64), (-887 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2538 (h : IntegerParameterRepelling ⟨998535156250, -1731933593750, 704344649⟩) : (⟨(511 / 512), (1023 / 1024), (-887 / 512), (-1773 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2539 (h : IntegerParameterRepelling ⟨998535156250, -1730957031250, 704344649⟩) : (⟨(511 / 512), (1023 / 1024), (-1773 / 1024), (-443 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2540 (h : IntegerParameterRepelling ⟨999511718750, -1731933593750, 704344649⟩) : (⟨(1023 / 1024), 1, (-887 / 512), (-1773 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2541 (h : IntegerParameterRepelling ⟨999511718750, -1730957031250, 704344649⟩) : (⟨(1023 / 1024), 1, (-1773 / 1024), (-443 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2542 (h : IntegerParameterRepelling ⟨996582031250, -1729980468750, 704344649⟩) : (⟨(255 / 256), (1021 / 1024), (-443 / 256), (-1771 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2543 (h : IntegerParameterRepelling ⟨996582031250, -1729003906250, 704344649⟩) : (⟨(255 / 256), (1021 / 1024), (-1771 / 1024), (-885 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2544 (h : IntegerParameterRepelling ⟨997558593750, -1729980468750, 704344649⟩) : (⟨(1021 / 1024), (511 / 512), (-443 / 256), (-1771 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2545 (h : IntegerParameterRepelling ⟨997314453125, -1729248046875, 352172326⟩) : (⟨(1021 / 1024), (2043 / 2048), (-1771 / 1024), (-3541 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2546 (h : IntegerParameterRepelling ⟨997314453125, -1728759765625, 352172326⟩) : (⟨(1021 / 1024), (2043 / 2048), (-3541 / 2048), (-885 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2547 (h : IntegerParameterRepelling ⟨997802734375, -1729248046875, 352172326⟩) : (⟨(2043 / 2048), (511 / 512), (-1771 / 1024), (-3541 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2548 (h : IntegerParameterRepelling ⟨997802734375, -1728759765625, 352172326⟩) : (⟨(2043 / 2048), (511 / 512), (-3541 / 2048), (-885 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2549 (h : IntegerParameterRepelling ⟨996582031250, -1728027343750, 704344649⟩) : (⟨(255 / 256), (1021 / 1024), (-885 / 512), (-1769 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2550 (h : IntegerParameterRepelling ⟨996582031250, -1727050781250, 704344649⟩) : (⟨(255 / 256), (1021 / 1024), (-1769 / 1024), (-221 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2551 (h : IntegerParameterRepelling ⟨997558593750, -1728027343750, 704344649⟩) : (⟨(1021 / 1024), (511 / 512), (-885 / 512), (-1769 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2552 (h : IntegerParameterRepelling ⟨997558593750, -1727050781250, 704344649⟩) : (⟨(1021 / 1024), (511 / 512), (-1769 / 1024), (-221 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2553 (h : IntegerParameterRepelling ⟨998291015625, -1730224609375, 352172326⟩) : (⟨(511 / 512), (2045 / 2048), (-443 / 256), (-3543 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2554 (h : IntegerParameterRepelling ⟨998168945312, -1729858398438, 176086165⟩) : (⟨(511 / 512), (4089 / 4096), (-3543 / 2048), (-7085 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2555 (h : IntegerParameterRepelling ⟨998168945312, -1729614257812, 176086165⟩) : (⟨(511 / 512), (4089 / 4096), (-7085 / 4096), (-1771 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2556 (h : IntegerParameterRepelling ⟨998413085938, -1729858398438, 176086165⟩) : (⟨(4089 / 4096), (2045 / 2048), (-3543 / 2048), (-7085 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2557 (h : IntegerParameterRepelling ⟨998413085938, -1729614257812, 176086165⟩) : (⟨(4089 / 4096), (2045 / 2048), (-7085 / 4096), (-1771 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2558 (h : IntegerParameterRepelling ⟨998779296875, -1730224609375, 352172326⟩) : (⟨(2045 / 2048), (1023 / 1024), (-443 / 256), (-3543 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2559 (h : IntegerParameterRepelling ⟨998657226562, -1729858398438, 176086165⟩) : (⟨(2045 / 2048), (4091 / 4096), (-3543 / 2048), (-7085 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

end Submission.Obl.characteristic_ray_cover_lower_half.GlobalParameterCover
