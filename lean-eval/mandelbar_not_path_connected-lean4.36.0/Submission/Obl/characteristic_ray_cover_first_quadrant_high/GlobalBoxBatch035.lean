import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalParameterCover

open Submission.Obl.relative_characteristic_wake Submission.Obl.localized_attachment_neutral_data
open Complex Set Filter Topology Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalParameterCover

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalBox4480 (h : ∀ c : ℂ, ‖c - (⟨(1877 / 4096), (4725 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(469 / 1024), (939 / 2048), (1181 / 1024), (2363 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1877 / 4096), (4725 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4481 (h : ∀ c : ℂ, ‖c - (⟨(1877 / 4096), (4727 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(469 / 1024), (939 / 2048), (2363 / 2048), (591 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1877 / 4096), (4727 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4482 (h : ∀ c : ℂ, ‖c - (⟨(1879 / 4096), (4725 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(939 / 2048), (235 / 512), (1181 / 1024), (2363 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1879 / 4096), (4725 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4483 (h : ∀ c : ℂ, ‖c - (⟨(1879 / 4096), (4727 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(939 / 2048), (235 / 512), (2363 / 2048), (591 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1879 / 4096), (4727 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4484 (h : IntegerParameterRepelling ⟨458007812500, 1155273437500, 1408689294⟩) : (⟨(117 / 256), (235 / 512), (591 / 512), (37 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4485 (h : ∀ c : ℂ, ‖c - (⟨(941 / 2048), (2361 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(235 / 512), (471 / 1024), (295 / 256), (1181 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(941 / 2048), (2361 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4486 (h : ∀ c : ℂ, ‖c - (⟨(1881 / 4096), (2363 / 2048), (10312043428088987147 / 18889465931478580854784)⟩ : RationalRayDisk).center‖ ≤ ((10312043428088987147 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar) : (⟨(235 / 512), (941 / 2048), (1181 / 1024), (591 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1881 / 4096), (2363 / 2048), (10312043428088987147 / 18889465931478580854784)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4487 (h : ∀ c : ℂ, ‖c - (⟨(1883 / 4096), (2363 / 2048), (10312043428088987147 / 18889465931478580854784)⟩ : RationalRayDisk).center‖ ≤ ((10312043428088987147 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar) : (⟨(941 / 2048), (471 / 1024), (1181 / 1024), (591 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1883 / 4096), (2363 / 2048), (10312043428088987147 / 18889465931478580854784)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4488 (h : ∀ c : ℂ, ‖c - (⟨(943 / 2048), (2361 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(471 / 1024), (59 / 128), (295 / 256), (1181 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(943 / 2048), (2361 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4489 (h : ∀ c : ℂ, ‖c - (⟨(943 / 2048), (2363 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(471 / 1024), (59 / 128), (1181 / 1024), (591 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(943 / 2048), (2363 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4490 (h : IntegerParameterRepelling ⟨459472656250, 1154785156250, 704344649⟩) : (⟨(235 / 512), (471 / 1024), (591 / 512), (1183 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4491 (h : IntegerParameterRepelling ⟨459472656250, 1155761718750, 704344649⟩) : (⟨(235 / 512), (471 / 1024), (1183 / 1024), (37 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4492 (h : ∀ c : ℂ, ‖c - (⟨(943 / 2048), (2365 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(471 / 1024), (59 / 128), (591 / 512), (1183 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(943 / 2048), (2365 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4493 (h : ∀ c : ℂ, ‖c - (⟨(943 / 2048), (2367 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(471 / 1024), (59 / 128), (1183 / 1024), (37 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(943 / 2048), (2367 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4494 (h : IntegerParameterRepelling ⟨464843750000, 1144531250000, 5634757166⟩) : (⟨(59 / 128), (15 / 32), (73 / 64), (147 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4495 (h : IntegerParameterRepelling ⟨461914062500, 1149414062500, 1408689294⟩) : (⟨(59 / 128), (237 / 512), (147 / 128), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4496 (h : IntegerParameterRepelling ⟨461914062500, 1151367187500, 1408689294⟩) : (⟨(59 / 128), (237 / 512), (589 / 512), (295 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4497 (h : ∀ c : ℂ, ‖c - (⟨(475 / 1024), (1177 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(237 / 512), (119 / 256), (147 / 128), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(475 / 1024), (1177 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4498 (h : ∀ c : ℂ, ‖c - (⟨(475 / 1024), (1179 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(237 / 512), (119 / 256), (589 / 512), (295 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(475 / 1024), (1179 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4499 (h : ∀ c : ℂ, ‖c - (⟨(945 / 2048), (2361 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(59 / 128), (473 / 1024), (295 / 256), (1181 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(945 / 2048), (2361 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4500 (h : ∀ c : ℂ, ‖c - (⟨(945 / 2048), (2363 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(59 / 128), (473 / 1024), (1181 / 1024), (591 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(945 / 2048), (2363 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4501 (h : ∀ c : ℂ, ‖c - (⟨(947 / 2048), (1181 / 1024), (659970779397695177407 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((659970779397695177407 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(473 / 1024), (237 / 512), (295 / 256), (591 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(947 / 2048), (1181 / 1024), (659970779397695177407 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4502 (h : ∀ c : ℂ, ‖c - (⟨(945 / 2048), (2365 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(59 / 128), (473 / 1024), (591 / 512), (1183 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(945 / 2048), (2365 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4503 (h : ∀ c : ℂ, ‖c - (⟨(945 / 2048), (2367 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(59 / 128), (473 / 1024), (1183 / 1024), (37 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(945 / 2048), (2367 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4504 (h : ∀ c : ℂ, ‖c - (⟨(947 / 2048), (1183 / 1024), (659970779397695177407 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((659970779397695177407 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(473 / 1024), (237 / 512), (591 / 512), (37 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(947 / 2048), (1183 / 1024), (659970779397695177407 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4505 (h : IntegerParameterRepelling ⟨463867187500, 1153320312500, 1408689294⟩) : (⟨(237 / 512), (119 / 256), (295 / 256), (591 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4506 (h : ∀ c : ℂ, ‖c - (⟨(949 / 2048), (1183 / 1024), (659970779397695177407 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((659970779397695177407 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(237 / 512), (475 / 1024), (591 / 512), (37 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(949 / 2048), (1183 / 1024), (659970779397695177407 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4507 (h : ∀ c : ℂ, ‖c - (⟨(951 / 2048), (1183 / 1024), (659970779397695177407 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((659970779397695177407 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(475 / 1024), (119 / 256), (591 / 512), (37 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(951 / 2048), (1183 / 1024), (659970779397695177407 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4508 (h : IntegerParameterRepelling ⟨466796875000, 1150390625000, 2817378585⟩) : (⟨(119 / 256), (15 / 32), (147 / 128), (295 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4509 (h : ∀ c : ℂ, ‖c - (⟨(477 / 1024), (1181 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(119 / 256), (239 / 512), (295 / 256), (591 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(477 / 1024), (1181 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4510 (h : ∀ c : ℂ, ‖c - (⟨(477 / 1024), (1183 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(119 / 256), (239 / 512), (591 / 512), (37 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(477 / 1024), (1183 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4511 (h : ∀ c : ℂ, ‖c - (⟨(479 / 1024), (591 / 512), (2639883117590780709627 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((2639883117590780709627 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(239 / 512), (15 / 32), (295 / 256), (37 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(479 / 1024), (591 / 512), (2639883117590780709627 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4512 (h : IntegerParameterRepelling ⟨441406250000, 1160156250000, 5634757166⟩) : (⟨(7 / 16), (57 / 128), (37 / 32), (149 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4513 (h : IntegerParameterRepelling ⟨441406250000, 1167968750000, 5634757166⟩) : (⟨(7 / 16), (57 / 128), (149 / 128), (75 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4514 (h : IntegerParameterRepelling ⟨449218750000, 1160156250000, 5634757166⟩) : (⟨(57 / 128), (29 / 64), (37 / 32), (149 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4515 (h : IntegerParameterRepelling ⟨449218750000, 1167968750000, 5634757166⟩) : (⟨(57 / 128), (29 / 64), (149 / 128), (75 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4516 (h : IntegerParameterRepelling ⟨445312500000, 1179687500000, 11269514329⟩) : (⟨(7 / 16), (29 / 64), (75 / 64), (19 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4517 (h : IntegerParameterRepelling ⟨455078125000, 1158203125000, 2817378585⟩) : (⟨(29 / 64), (117 / 256), (37 / 32), (297 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4518 (h : IntegerParameterRepelling ⟨455078125000, 1162109375000, 2817378585⟩) : (⟨(29 / 64), (117 / 256), (297 / 256), (149 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4519 (h : IntegerParameterRepelling ⟨458007812500, 1157226562500, 1408689294⟩) : (⟨(117 / 256), (235 / 512), (37 / 32), (593 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4520 (h : IntegerParameterRepelling ⟨458007812500, 1159179687500, 1408689294⟩) : (⟨(117 / 256), (235 / 512), (593 / 512), (297 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4521 (h : IntegerParameterRepelling ⟨459960937500, 1157226562500, 1408689294⟩) : (⟨(235 / 512), (59 / 128), (37 / 32), (593 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4522 (h : IntegerParameterRepelling ⟨459960937500, 1159179687500, 1408689294⟩) : (⟨(235 / 512), (59 / 128), (593 / 512), (297 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4523 (h : IntegerParameterRepelling ⟨458984375000, 1162109375000, 2817378585⟩) : (⟨(117 / 256), (59 / 128), (297 / 256), (149 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4524 (h : IntegerParameterRepelling ⟨457031250000, 1167968750000, 5634757166⟩) : (⟨(29 / 64), (59 / 128), (149 / 128), (75 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4525 (h : ∀ c : ℂ, ‖c - (⟨(945 / 2048), (2369 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(59 / 128), (473 / 1024), (37 / 32), (1185 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(945 / 2048), (2369 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4526 (h : ∀ c : ℂ, ‖c - (⟨(945 / 2048), (2371 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(59 / 128), (473 / 1024), (1185 / 1024), (593 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(945 / 2048), (2371 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4527 (h : ∀ c : ℂ, ‖c - (⟨(947 / 2048), (1185 / 1024), (659970779397695177407 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((659970779397695177407 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(473 / 1024), (237 / 512), (37 / 32), (593 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(947 / 2048), (1185 / 1024), (659970779397695177407 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4528 (h : IntegerParameterRepelling ⟨461914062500, 1159179687500, 1408689294⟩) : (⟨(59 / 128), (237 / 512), (593 / 512), (297 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4529 (h : ∀ c : ℂ, ‖c - (⟨(475 / 1024), (1185 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(237 / 512), (119 / 256), (37 / 32), (593 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(475 / 1024), (1185 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4530 (h : ∀ c : ℂ, ‖c - (⟨(475 / 1024), (1187 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(237 / 512), (119 / 256), (593 / 512), (297 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(475 / 1024), (1187 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4531 (h : ∀ c : ℂ, ‖c - (⟨(473 / 1024), (1189 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(59 / 128), (237 / 512), (297 / 256), (595 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(473 / 1024), (1189 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4532 (h : ∀ c : ℂ, ‖c - (⟨(473 / 1024), (1191 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(59 / 128), (237 / 512), (595 / 512), (149 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(473 / 1024), (1191 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4533 (h : ∀ c : ℂ, ‖c - (⟨(475 / 1024), (1189 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(237 / 512), (119 / 256), (297 / 256), (595 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(475 / 1024), (1189 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4534 (h : ∀ c : ℂ, ‖c - (⟨(475 / 1024), (1191 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(237 / 512), (119 / 256), (595 / 512), (149 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(475 / 1024), (1191 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4535 (h : ∀ c : ℂ, ‖c - (⟨(477 / 1024), (1185 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(119 / 256), (239 / 512), (37 / 32), (593 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(477 / 1024), (1185 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4536 (h : ∀ c : ℂ, ‖c - (⟨(477 / 1024), (1187 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(119 / 256), (239 / 512), (593 / 512), (297 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(477 / 1024), (1187 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4537 (h : ∀ c : ℂ, ‖c - (⟨(479 / 1024), (1185 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(239 / 512), (15 / 32), (37 / 32), (593 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(479 / 1024), (1185 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4538 (h : ∀ c : ℂ, ‖c - (⟨(479 / 1024), (1187 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(239 / 512), (15 / 32), (593 / 512), (297 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(479 / 1024), (1187 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4539 (h : ∀ c : ℂ, ‖c - (⟨(477 / 1024), (1189 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(119 / 256), (239 / 512), (297 / 256), (595 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(477 / 1024), (1189 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4540 (h : ∀ c : ℂ, ‖c - (⟨(477 / 1024), (1191 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(119 / 256), (239 / 512), (595 / 512), (149 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(477 / 1024), (1191 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4541 (h : ∀ c : ℂ, ‖c - (⟨(479 / 1024), (595 / 512), (2639883117590780709627 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((2639883117590780709627 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(239 / 512), (15 / 32), (297 / 256), (149 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(479 / 1024), (595 / 512), (2639883117590780709627 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4542 (h : IntegerParameterRepelling ⟨462890625000, 1166015625000, 2817378585⟩) : (⟨(59 / 128), (119 / 256), (149 / 128), (299 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4543 (h : ∀ c : ℂ, ‖c - (⟨(237 / 512), (599 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(59 / 128), (119 / 256), (299 / 256), (75 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(237 / 512), (599 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4544 (h : ∀ c : ℂ, ‖c - (⟨(477 / 1024), (597 / 512), (2639883117590780709627 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((2639883117590780709627 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(119 / 256), (239 / 512), (149 / 128), (299 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(477 / 1024), (597 / 512), (2639883117590780709627 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4545 (h : ∀ c : ℂ, ‖c - (⟨(479 / 1024), (597 / 512), (2639883117590780709627 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((2639883117590780709627 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(239 / 512), (15 / 32), (149 / 128), (299 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(479 / 1024), (597 / 512), (2639883117590780709627 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4546 (h : ∀ c : ℂ, ‖c - (⟨(239 / 512), (599 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(119 / 256), (15 / 32), (299 / 256), (75 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(239 / 512), (599 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4547 (h : IntegerParameterRepelling ⟨457031250000, 1175781250000, 5634757166⟩) : (⟨(29 / 64), (59 / 128), (75 / 64), (151 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4548 (h : IntegerParameterRepelling ⟨457031250000, 1183593750000, 5634757166⟩) : (⟨(29 / 64), (59 / 128), (151 / 128), (19 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4549 (h : IntegerParameterRepelling ⟨464843750000, 1175781250000, 5634757166⟩) : (⟨(59 / 128), (15 / 32), (75 / 64), (151 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4550 (h : IntegerParameterRepelling ⟨464843750000, 1183593750000, 5634757166⟩) : (⟨(59 / 128), (15 / 32), (151 / 128), (19 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4551 (h : IntegerParameterRepelling ⟨476562500000, 1132812500000, 11269514329⟩) : (⟨(15 / 32), (31 / 64), (9 / 8), (73 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4552 (h : IntegerParameterRepelling ⟨472656250000, 1144531250000, 5634757166⟩) : (⟨(15 / 32), (61 / 128), (73 / 64), (147 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4553 (h : IntegerParameterRepelling ⟨472656250000, 1152343750000, 5634757166⟩) : (⟨(15 / 32), (61 / 128), (147 / 128), (37 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4554 (h : IntegerParameterRepelling ⟨480468750000, 1144531250000, 5634757166⟩) : (⟨(61 / 128), (31 / 64), (73 / 64), (147 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4555 (h : IntegerParameterRepelling ⟨480468750000, 1152343750000, 5634757166⟩) : (⟨(61 / 128), (31 / 64), (147 / 128), (37 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4556 (h : IntegerParameterRepelling ⟨492187500000, 1132812500000, 11269514329⟩) : (⟨(31 / 64), (1 / 2), (9 / 8), (73 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4557 (h : IntegerParameterRepelling ⟨492187500000, 1148437500000, 11269514329⟩) : (⟨(31 / 64), (1 / 2), (73 / 64), (37 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4558 (h : IntegerParameterRepelling ⟨470703125000, 1158203125000, 2817378585⟩) : (⟨(15 / 32), (121 / 256), (37 / 32), (297 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4559 (h : ∀ c : ℂ, ‖c - (⟨(481 / 1024), (595 / 512), (2639883117590780709627 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((2639883117590780709627 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(15 / 32), (241 / 512), (297 / 256), (149 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(481 / 1024), (595 / 512), (2639883117590780709627 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4560 (h : ∀ c : ℂ, ‖c - (⟨(483 / 1024), (595 / 512), (2639883117590780709627 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((2639883117590780709627 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(241 / 512), (121 / 256), (297 / 256), (149 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(483 / 1024), (595 / 512), (2639883117590780709627 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4561 (h : ∀ c : ℂ, ‖c - (⟨(243 / 512), (593 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(121 / 256), (61 / 128), (37 / 32), (297 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(243 / 512), (593 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4562 (h : ∀ c : ℂ, ‖c - (⟨(243 / 512), (595 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(121 / 256), (61 / 128), (297 / 256), (149 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(243 / 512), (595 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4563 (h : ∀ c : ℂ, ‖c - (⟨(241 / 512), (597 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(15 / 32), (121 / 256), (149 / 128), (299 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(241 / 512), (597 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4564 (h : ∀ c : ℂ, ‖c - (⟨(241 / 512), (599 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(15 / 32), (121 / 256), (299 / 256), (75 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(241 / 512), (599 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4565 (h : ∀ c : ℂ, ‖c - (⟨(243 / 512), (597 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(121 / 256), (61 / 128), (149 / 128), (299 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(243 / 512), (597 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4566 (h : ∀ c : ℂ, ‖c - (⟨(243 / 512), (599 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(121 / 256), (61 / 128), (299 / 256), (75 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(243 / 512), (599 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4567 (h : IntegerParameterRepelling ⟨480468750000, 1160156250000, 5634757166⟩) : (⟨(61 / 128), (31 / 64), (37 / 32), (149 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4568 (h : ∀ c : ℂ, ‖c - (⟨(245 / 512), (597 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(61 / 128), (123 / 256), (149 / 128), (299 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(245 / 512), (597 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4569 (h : ∀ c : ℂ, ‖c - (⟨(245 / 512), (599 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(61 / 128), (123 / 256), (299 / 256), (75 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(245 / 512), (599 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4570 (h : ∀ c : ℂ, ‖c - (⟨(247 / 512), (597 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(123 / 256), (31 / 64), (149 / 128), (299 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(247 / 512), (597 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4571 (h : ∀ c : ℂ, ‖c - (⟨(247 / 512), (599 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(123 / 256), (31 / 64), (299 / 256), (75 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(247 / 512), (599 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4572 (h : ∀ c : ℂ, ‖c - (⟨(241 / 512), (601 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(15 / 32), (121 / 256), (75 / 64), (301 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(241 / 512), (601 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4573 (h : ∀ c : ℂ, ‖c - (⟨(241 / 512), (603 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(15 / 32), (121 / 256), (301 / 256), (151 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(241 / 512), (603 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4574 (h : ∀ c : ℂ, ‖c - (⟨(243 / 512), (601 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(121 / 256), (61 / 128), (75 / 64), (301 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(243 / 512), (601 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4575 (h : ∀ c : ℂ, ‖c - (⟨(243 / 512), (603 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(121 / 256), (61 / 128), (301 / 256), (151 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(243 / 512), (603 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4576 (h : ∀ c : ℂ, ‖c - (⟨(241 / 512), (303 / 256), (5279766235181561419253 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((5279766235181561419253 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(15 / 32), (121 / 256), (151 / 128), (19 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(241 / 512), (303 / 256), (5279766235181561419253 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4577 (h : ∀ c : ℂ, ‖c - (⟨(243 / 512), (303 / 256), (5279766235181561419253 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((5279766235181561419253 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(121 / 256), (61 / 128), (151 / 128), (19 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(243 / 512), (303 / 256), (5279766235181561419253 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4578 (h : ∀ c : ℂ, ‖c - (⟨(245 / 512), (301 / 256), (5279766235181561419253 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((5279766235181561419253 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(61 / 128), (123 / 256), (75 / 64), (151 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(245 / 512), (301 / 256), (5279766235181561419253 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4579 (h : ∀ c : ℂ, ‖c - (⟨(247 / 512), (301 / 256), (5279766235181561419253 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((5279766235181561419253 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(123 / 256), (31 / 64), (75 / 64), (151 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(247 / 512), (301 / 256), (5279766235181561419253 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4580 (h : ∀ c : ℂ, ‖c - (⟨(245 / 512), (303 / 256), (5279766235181561419253 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((5279766235181561419253 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(61 / 128), (123 / 256), (151 / 128), (19 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(245 / 512), (303 / 256), (5279766235181561419253 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4581 (h : ∀ c : ℂ, ‖c - (⟨(247 / 512), (303 / 256), (5279766235181561419253 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((5279766235181561419253 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(123 / 256), (31 / 64), (151 / 128), (19 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(247 / 512), (303 / 256), (5279766235181561419253 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4582 (h : IntegerParameterRepelling ⟨492187500000, 1164062500000, 11269514329⟩) : (⟨(31 / 64), (1 / 2), (37 / 32), (75 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4583 (h : IntegerParameterRepelling ⟨488281250000, 1175781250000, 5634757166⟩) : (⟨(31 / 64), (63 / 128), (75 / 64), (151 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4584 (h : ∀ c : ℂ, ‖c - (⟨(125 / 256), (303 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(31 / 64), (63 / 128), (151 / 128), (19 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(125 / 256), (303 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4585 (h : ∀ c : ℂ, ‖c - (⟨(127 / 256), (301 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(63 / 128), (1 / 2), (75 / 64), (151 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(127 / 256), (301 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4586 (h : ∀ c : ℂ, ‖c - (⟨(127 / 256), (303 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(63 / 128), (1 / 2), (151 / 128), (19 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(127 / 256), (303 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4587 (h : IntegerParameterRepelling ⟨445312500000, 1195312500000, 11269514329⟩) : (⟨(7 / 16), (29 / 64), (19 / 16), (77 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4588 (h : IntegerParameterRepelling ⟨445312500000, 1210937500000, 11269514329⟩) : (⟨(7 / 16), (29 / 64), (77 / 64), (39 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4589 (h : IntegerParameterRepelling ⟨460937500000, 1195312500000, 11269514329⟩) : (⟨(29 / 64), (15 / 32), (19 / 16), (77 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4590 (h : IntegerParameterRepelling ⟨460937500000, 1210937500000, 11269514329⟩) : (⟨(29 / 64), (15 / 32), (77 / 64), (39 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4591 (h : ∀ c : ℂ, ‖c - (⟨(57 / 128), (157 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(7 / 16), (29 / 64), (39 / 32), (79 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(57 / 128), (157 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4592 (h : ∀ c : ℂ, ‖c - (⟨(57 / 128), (159 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(7 / 16), (29 / 64), (79 / 64), (5 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(57 / 128), (159 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4593 (h : ∀ c : ℂ, ‖c - (⟨(59 / 128), (157 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(29 / 64), (15 / 32), (39 / 32), (79 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(59 / 128), (157 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4594 (h : ∀ c : ℂ, ‖c - (⟨(59 / 128), (159 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(29 / 64), (15 / 32), (79 / 64), (5 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(59 / 128), (159 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4595 (h : ∀ c : ℂ, ‖c - (⟨(121 / 256), (305 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(15 / 32), (61 / 128), (19 / 16), (153 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(121 / 256), (305 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4596 (h : ∀ c : ℂ, ‖c - (⟨(121 / 256), (307 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(15 / 32), (61 / 128), (153 / 128), (77 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(121 / 256), (307 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4597 (h : ∀ c : ℂ, ‖c - (⟨(123 / 256), (305 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(61 / 128), (31 / 64), (19 / 16), (153 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(123 / 256), (305 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4598 (h : ∀ c : ℂ, ‖c - (⟨(123 / 256), (307 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(61 / 128), (31 / 64), (153 / 128), (77 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(123 / 256), (307 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4599 (h : ∀ c : ℂ, ‖c - (⟨(121 / 256), (155 / 128), (10559532470363122838505 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((10559532470363122838505 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(15 / 32), (61 / 128), (77 / 64), (39 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(121 / 256), (155 / 128), (10559532470363122838505 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4600 (h : ∀ c : ℂ, ‖c - (⟨(123 / 256), (155 / 128), (10559532470363122838505 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((10559532470363122838505 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(61 / 128), (31 / 64), (77 / 64), (39 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(123 / 256), (155 / 128), (10559532470363122838505 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4601 (h : ∀ c : ℂ, ‖c - (⟨(125 / 256), (305 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(31 / 64), (63 / 128), (19 / 16), (153 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(125 / 256), (305 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4602 (h : ∀ c : ℂ, ‖c - (⟨(125 / 256), (307 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(31 / 64), (63 / 128), (153 / 128), (77 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(125 / 256), (307 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4603 (h : ∀ c : ℂ, ‖c - (⟨(127 / 256), (305 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(63 / 128), (1 / 2), (19 / 16), (153 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(127 / 256), (305 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4604 (h : ∀ c : ℂ, ‖c - (⟨(127 / 256), (307 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(63 / 128), (1 / 2), (153 / 128), (77 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(127 / 256), (307 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4605 (h : ∀ c : ℂ, ‖c - (⟨(125 / 256), (155 / 128), (10559532470363122838505 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((10559532470363122838505 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(31 / 64), (63 / 128), (77 / 64), (39 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(125 / 256), (155 / 128), (10559532470363122838505 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4606 (h : ∀ c : ℂ, ‖c - (⟨(127 / 256), (155 / 128), (10559532470363122838505 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((10559532470363122838505 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(63 / 128), (1 / 2), (77 / 64), (39 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(127 / 256), (155 / 128), (10559532470363122838505 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4607 (h : ∀ c : ℂ, ‖c - (⟨(121 / 256), (157 / 128), (10559532470363122838505 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((10559532470363122838505 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(15 / 32), (61 / 128), (39 / 32), (79 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(121 / 256), (157 / 128), (10559532470363122838505 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

end Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalParameterCover
