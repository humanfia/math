import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.RegionCover

open Submission.Obl.attachment_periodic_access_height
open Complex Set Filter Topology Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalParameterCover

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalBox3456 (h : IntegerParameterRepelling ⟨310363769531, 858947753906, 88043084⟩) : (⟨(1271 / 4096), (2543 / 8192), (1759 / 2048), (7037 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3457 (h : IntegerParameterRepelling ⟨310363769531, 859069824219, 88043084⟩) : (⟨(1271 / 4096), (2543 / 8192), (7037 / 8192), (3519 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3458 (h : IntegerParameterRepelling ⟨310485839844, 858947753906, 88043084⟩) : (⟨(2543 / 8192), (159 / 512), (1759 / 2048), (7037 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3459 (h : IntegerParameterRepelling ⟨310485839844, 859069824219, 88043084⟩) : (⟨(2543 / 8192), (159 / 512), (7037 / 8192), (3519 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3460 (h : ∀ c : ℂ, ‖c - (⟨(10169 / 32768), (28153 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1271 / 4096), (5085 / 16384), (3519 / 4096), (14077 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10169 / 32768), (28153 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3461 (h : ∀ c : ℂ, ‖c - (⟨(10169 / 32768), (28155 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1271 / 4096), (5085 / 16384), (14077 / 16384), (7039 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10169 / 32768), (28155 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3462 (h : ∀ c : ℂ, ‖c - (⟨(10171 / 32768), (28153 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(5085 / 16384), (2543 / 8192), (3519 / 4096), (14077 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10171 / 32768), (28153 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3463 (h : ∀ c : ℂ, ‖c - (⟨(10171 / 32768), (28155 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(5085 / 16384), (2543 / 8192), (14077 / 16384), (7039 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10171 / 32768), (28155 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3464 (h : ∀ c : ℂ, ‖c - (⟨(10169 / 32768), (28157 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1271 / 4096), (5085 / 16384), (7039 / 8192), (14079 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10169 / 32768), (28157 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3465 (h : ∀ c : ℂ, ‖c - (⟨(10169 / 32768), (28159 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1271 / 4096), (5085 / 16384), (14079 / 16384), (55 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10169 / 32768), (28159 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3466 (h : ∀ c : ℂ, ‖c - (⟨(10171 / 32768), (28157 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(5085 / 16384), (2543 / 8192), (7039 / 8192), (14079 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10171 / 32768), (28157 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3467 (h : ∀ c : ℂ, ‖c - (⟨(10171 / 32768), (28159 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(5085 / 16384), (2543 / 8192), (14079 / 16384), (55 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10171 / 32768), (28159 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3468 (h : IntegerParameterRepelling ⟨310485839844, 859191894531, 88043084⟩) : (⟨(2543 / 8192), (159 / 512), (3519 / 4096), (7039 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3469 (h : IntegerParameterRepelling ⟨310485839844, 859313964844, 88043084⟩) : (⟨(2543 / 8192), (159 / 512), (7039 / 8192), (55 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3470 (h : IntegerParameterRepelling ⟨311523437500, 856445312500, 1408689294⟩) : (⟨(159 / 512), (5 / 16), (219 / 256), (439 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3471 (h : IntegerParameterRepelling ⟨311035156250, 857910156250, 704344649⟩) : (⟨(159 / 512), (319 / 1024), (439 / 512), (879 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3472 (h : IntegerParameterRepelling ⟨310791015625, 858642578125, 352172326⟩) : (⟨(159 / 512), (637 / 2048), (879 / 1024), (1759 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3473 (h : IntegerParameterRepelling ⟨310668945312, 859008789062, 176086165⟩) : (⟨(159 / 512), (1273 / 4096), (1759 / 2048), (3519 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3474 (h : IntegerParameterRepelling ⟨310668945312, 859252929688, 176086165⟩) : (⟨(159 / 512), (1273 / 4096), (3519 / 4096), (55 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3475 (h : IntegerParameterRepelling ⟨310913085938, 859008789062, 176086165⟩) : (⟨(1273 / 4096), (637 / 2048), (1759 / 2048), (3519 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3476 (h : IntegerParameterRepelling ⟨310913085938, 859252929688, 176086165⟩) : (⟨(1273 / 4096), (637 / 2048), (3519 / 4096), (55 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3477 (h : IntegerParameterRepelling ⟨311279296875, 858642578125, 352172326⟩) : (⟨(637 / 2048), (319 / 1024), (879 / 1024), (1759 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3478 (h : IntegerParameterRepelling ⟨311279296875, 859130859375, 352172326⟩) : (⟨(637 / 2048), (319 / 1024), (1759 / 2048), (55 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3479 (h : IntegerParameterRepelling ⟨312011718750, 857910156250, 704344649⟩) : (⟨(319 / 1024), (5 / 16), (439 / 512), (879 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3480 (h : IntegerParameterRepelling ⟨312011718750, 858886718750, 704344649⟩) : (⟨(319 / 1024), (5 / 16), (879 / 1024), (55 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3481 (h : IntegerParameterRepelling ⟨298828125000, 861328125000, 2817378585⟩) : (⟨(19 / 64), (77 / 256), (55 / 64), (221 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3482 (h : ∀ c : ℂ, ‖c - (⟨(153 / 512), (443 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(19 / 64), (77 / 256), (221 / 256), (111 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(153 / 512), (443 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3483 (h : IntegerParameterRepelling ⟨302734375000, 861328125000, 2817378585⟩) : (⟨(77 / 256), (39 / 128), (55 / 64), (221 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3484 (h : IntegerParameterRepelling ⟨302734375000, 865234375000, 2817378585⟩) : (⟨(77 / 256), (39 / 128), (221 / 256), (111 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3485 (h : ∀ c : ℂ, ‖c - (⟨(153 / 512), (445 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(19 / 64), (77 / 256), (111 / 128), (223 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(153 / 512), (445 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3486 (h : ∀ c : ℂ, ‖c - (⟨(153 / 512), (447 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(19 / 64), (77 / 256), (223 / 256), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(153 / 512), (447 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3487 (h : ∀ c : ℂ, ‖c - (⟨(155 / 512), (445 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(77 / 256), (39 / 128), (111 / 128), (223 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(155 / 512), (445 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3488 (h : ∀ c : ℂ, ‖c - (⟨(155 / 512), (447 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(77 / 256), (39 / 128), (223 / 256), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(155 / 512), (447 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3489 (h : IntegerParameterRepelling ⟨305664062500, 860351562500, 1408689294⟩) : (⟨(39 / 128), (157 / 512), (55 / 64), (441 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3490 (h : IntegerParameterRepelling ⟨305664062500, 862304687500, 1408689294⟩) : (⟨(39 / 128), (157 / 512), (441 / 512), (221 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3491 (h : IntegerParameterRepelling ⟨307617187500, 860351562500, 1408689294⟩) : (⟨(157 / 512), (79 / 256), (55 / 64), (441 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3492 (h : IntegerParameterRepelling ⟨307617187500, 862304687500, 1408689294⟩) : (⟨(157 / 512), (79 / 256), (441 / 512), (221 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3493 (h : ∀ c : ℂ, ‖c - (⟨(313 / 1024), (885 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(39 / 128), (157 / 512), (221 / 256), (443 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(313 / 1024), (885 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3494 (h : ∀ c : ℂ, ‖c - (⟨(313 / 1024), (887 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(39 / 128), (157 / 512), (443 / 512), (111 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(313 / 1024), (887 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3495 (h : IntegerParameterRepelling ⟨307617187500, 864257812500, 1408689294⟩) : (⟨(157 / 512), (79 / 256), (221 / 256), (443 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3496 (h : ∀ c : ℂ, ‖c - (⟨(315 / 1024), (887 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(157 / 512), (79 / 256), (443 / 512), (111 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(315 / 1024), (887 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3497 (h : IntegerParameterRepelling ⟨309082031250, 859863281250, 704344649⟩) : (⟨(79 / 256), (317 / 1024), (55 / 64), (881 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3498 (h : IntegerParameterRepelling ⟨309082031250, 860839843750, 704344649⟩) : (⟨(79 / 256), (317 / 1024), (881 / 1024), (441 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3499 (h : IntegerParameterRepelling ⟨309814453125, 859619140625, 352172326⟩) : (⟨(317 / 1024), (635 / 2048), (55 / 64), (1761 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3500 (h : IntegerParameterRepelling ⟨309814453125, 860107421875, 352172326⟩) : (⟨(317 / 1024), (635 / 2048), (1761 / 2048), (881 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3501 (h : IntegerParameterRepelling ⟨310119628906, 859436035156, 88043084⟩) : (⟨(635 / 2048), (2541 / 8192), (55 / 64), (7041 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3502 (h : IntegerParameterRepelling ⟨310119628906, 859558105469, 88043084⟩) : (⟨(635 / 2048), (2541 / 8192), (7041 / 8192), (3521 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3503 (h : ∀ c : ℂ, ‖c - (⟨(10165 / 32768), (28161 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(2541 / 8192), (5083 / 16384), (55 / 64), (14081 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10165 / 32768), (28161 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3504 (h : ∀ c : ℂ, ‖c - (⟨(10165 / 32768), (28163 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(2541 / 8192), (5083 / 16384), (14081 / 16384), (7041 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10165 / 32768), (28163 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3505 (h : ∀ c : ℂ, ‖c - (⟨(10167 / 32768), (28161 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(5083 / 16384), (1271 / 4096), (55 / 64), (14081 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10167 / 32768), (28161 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3506 (h : ∀ c : ℂ, ‖c - (⟨(10167 / 32768), (28163 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(5083 / 16384), (1271 / 4096), (14081 / 16384), (7041 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10167 / 32768), (28163 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3507 (h : IntegerParameterRepelling ⟨310241699219, 859558105469, 88043084⟩) : (⟨(2541 / 8192), (1271 / 4096), (7041 / 8192), (3521 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3508 (h : IntegerParameterRepelling ⟨310180664062, 859741210938, 176086165⟩) : (⟨(635 / 2048), (1271 / 4096), (3521 / 4096), (1761 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3509 (h : ∀ c : ℂ, ‖c - (⟨(10169 / 32768), (28161 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1271 / 4096), (5085 / 16384), (55 / 64), (14081 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10169 / 32768), (28161 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3510 (h : ∀ c : ℂ, ‖c - (⟨(10169 / 32768), (28163 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1271 / 4096), (5085 / 16384), (14081 / 16384), (7041 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10169 / 32768), (28163 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3511 (h : ∀ c : ℂ, ‖c - (⟨(10171 / 32768), (28161 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(5085 / 16384), (2543 / 8192), (55 / 64), (14081 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10171 / 32768), (28161 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3512 (h : ∀ c : ℂ, ‖c - (⟨(10171 / 32768), (28163 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(5085 / 16384), (2543 / 8192), (14081 / 16384), (7041 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10171 / 32768), (28163 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3513 (h : ∀ c : ℂ, ‖c - (⟨(10169 / 32768), (14083 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1271 / 4096), (5085 / 16384), (7041 / 8192), (3521 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10169 / 32768), (14083 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3514 (h : ∀ c : ℂ, ‖c - (⟨(10171 / 32768), (14083 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(5085 / 16384), (2543 / 8192), (7041 / 8192), (3521 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10171 / 32768), (14083 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3515 (h : ∀ c : ℂ, ‖c - (⟨(10173 / 32768), (28161 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(2543 / 8192), (5087 / 16384), (55 / 64), (14081 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10173 / 32768), (28161 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3516 (h : ∀ c : ℂ, ‖c - (⟨(10173 / 32768), (28163 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(2543 / 8192), (5087 / 16384), (14081 / 16384), (7041 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10173 / 32768), (28163 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3517 (h : ∀ c : ℂ, ‖c - (⟨(10175 / 32768), (28161 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(5087 / 16384), (159 / 512), (55 / 64), (14081 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10175 / 32768), (28161 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3518 (h : ∀ c : ℂ, ‖c - (⟨(10175 / 32768), (28163 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(5087 / 16384), (159 / 512), (14081 / 16384), (7041 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10175 / 32768), (28163 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3519 (h : ∀ c : ℂ, ‖c - (⟨(10173 / 32768), (14083 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(2543 / 8192), (5087 / 16384), (7041 / 8192), (3521 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10173 / 32768), (14083 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3520 (h : ∀ c : ℂ, ‖c - (⟨(10175 / 32768), (14083 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(5087 / 16384), (159 / 512), (7041 / 8192), (3521 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10175 / 32768), (14083 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3521 (h : IntegerParameterRepelling ⟨310363769531, 859680175781, 88043084⟩) : (⟨(1271 / 4096), (2543 / 8192), (3521 / 4096), (7043 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3522 (h : IntegerParameterRepelling ⟨310363769531, 859802246094, 88043084⟩) : (⟨(1271 / 4096), (2543 / 8192), (7043 / 8192), (1761 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3523 (h : ∀ c : ℂ, ‖c - (⟨(10173 / 32768), (14085 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(2543 / 8192), (5087 / 16384), (3521 / 4096), (7043 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10173 / 32768), (14085 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3524 (h : ∀ c : ℂ, ‖c - (⟨(10175 / 32768), (14085 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(5087 / 16384), (159 / 512), (3521 / 4096), (7043 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10175 / 32768), (14085 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3525 (h : ∀ c : ℂ, ‖c - (⟨(10173 / 32768), (14087 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(2543 / 8192), (5087 / 16384), (7043 / 8192), (1761 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10173 / 32768), (14087 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3526 (h : ∀ c : ℂ, ‖c - (⟨(10175 / 32768), (14087 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(5087 / 16384), (159 / 512), (7043 / 8192), (1761 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10175 / 32768), (14087 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3527 (h : IntegerParameterRepelling ⟨310180664062, 859985351562, 176086165⟩) : (⟨(635 / 2048), (1271 / 4096), (1761 / 2048), (3523 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3528 (h : IntegerParameterRepelling ⟨310180664062, 860229492188, 176086165⟩) : (⟨(635 / 2048), (1271 / 4096), (3523 / 4096), (881 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3529 (h : IntegerParameterRepelling ⟨310363769531, 859924316406, 88043084⟩) : (⟨(1271 / 4096), (2543 / 8192), (1761 / 2048), (7045 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3530 (h : IntegerParameterRepelling ⟨310363769531, 860046386719, 88043084⟩) : (⟨(1271 / 4096), (2543 / 8192), (7045 / 8192), (3523 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3531 (h : IntegerParameterRepelling ⟨310485839844, 859924316406, 88043084⟩) : (⟨(2543 / 8192), (159 / 512), (1761 / 2048), (7045 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3532 (h : IntegerParameterRepelling ⟨310485839844, 860046386719, 88043084⟩) : (⟨(2543 / 8192), (159 / 512), (7045 / 8192), (3523 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3533 (h : IntegerParameterRepelling ⟨310424804688, 860229492188, 176086165⟩) : (⟨(1271 / 4096), (159 / 512), (3523 / 4096), (881 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3534 (h : IntegerParameterRepelling ⟨309814453125, 860595703125, 352172326⟩) : (⟨(317 / 1024), (635 / 2048), (881 / 1024), (1763 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3535 (h : IntegerParameterRepelling ⟨309814453125, 861083984375, 352172326⟩) : (⟨(317 / 1024), (635 / 2048), (1763 / 2048), (441 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3536 (h : IntegerParameterRepelling ⟨310302734375, 860595703125, 352172326⟩) : (⟨(635 / 2048), (159 / 512), (881 / 1024), (1763 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3537 (h : IntegerParameterRepelling ⟨310302734375, 861083984375, 352172326⟩) : (⟨(635 / 2048), (159 / 512), (1763 / 2048), (441 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3538 (h : IntegerParameterRepelling ⟨309082031250, 861816406250, 704344649⟩) : (⟨(79 / 256), (317 / 1024), (441 / 512), (883 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3539 (h : IntegerParameterRepelling ⟨309082031250, 862792968750, 704344649⟩) : (⟨(79 / 256), (317 / 1024), (883 / 1024), (221 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3540 (h : IntegerParameterRepelling ⟨310058593750, 861816406250, 704344649⟩) : (⟨(317 / 1024), (159 / 512), (441 / 512), (883 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3541 (h : IntegerParameterRepelling ⟨310058593750, 862792968750, 704344649⟩) : (⟨(317 / 1024), (159 / 512), (883 / 1024), (221 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3542 (h : IntegerParameterRepelling ⟨310607910156, 859436035156, 88043084⟩) : (⟨(159 / 512), (2545 / 8192), (55 / 64), (7041 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3543 (h : ∀ c : ℂ, ‖c - (⟨(10177 / 32768), (14083 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(159 / 512), (5089 / 16384), (7041 / 8192), (3521 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10177 / 32768), (14083 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3544 (h : ∀ c : ℂ, ‖c - (⟨(10179 / 32768), (28165 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(5089 / 16384), (2545 / 8192), (7041 / 8192), (14083 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10179 / 32768), (28165 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3545 (h : ∀ c : ℂ, ‖c - (⟨(10179 / 32768), (28167 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(5089 / 16384), (2545 / 8192), (14083 / 16384), (3521 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10179 / 32768), (28167 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3546 (h : IntegerParameterRepelling ⟨310729980469, 859436035156, 88043084⟩) : (⟨(2545 / 8192), (1273 / 4096), (55 / 64), (7041 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3547 (h : IntegerParameterRepelling ⟨310729980469, 859558105469, 88043084⟩) : (⟨(2545 / 8192), (1273 / 4096), (7041 / 8192), (3521 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3548 (h : ∀ c : ℂ, ‖c - (⟨(10177 / 32768), (14085 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(159 / 512), (5089 / 16384), (3521 / 4096), (7043 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10177 / 32768), (14085 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3549 (h : ∀ c : ℂ, ‖c - (⟨(10179 / 32768), (14085 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(5089 / 16384), (2545 / 8192), (3521 / 4096), (7043 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10179 / 32768), (14085 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3550 (h : ∀ c : ℂ, ‖c - (⟨(10177 / 32768), (14087 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(159 / 512), (5089 / 16384), (7043 / 8192), (1761 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10177 / 32768), (14087 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3551 (h : ∀ c : ℂ, ‖c - (⟨(10179 / 32768), (14087 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(5089 / 16384), (2545 / 8192), (7043 / 8192), (1761 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10179 / 32768), (14087 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3552 (h : IntegerParameterRepelling ⟨310729980469, 859680175781, 88043084⟩) : (⟨(2545 / 8192), (1273 / 4096), (3521 / 4096), (7043 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3553 (h : ∀ c : ℂ, ‖c - (⟨(10181 / 32768), (14087 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(2545 / 8192), (5091 / 16384), (7043 / 8192), (1761 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10181 / 32768), (14087 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3554 (h : ∀ c : ℂ, ‖c - (⟨(10183 / 32768), (14087 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(5091 / 16384), (1273 / 4096), (7043 / 8192), (1761 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10183 / 32768), (14087 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3555 (h : IntegerParameterRepelling ⟨310913085938, 859497070312, 176086165⟩) : (⟨(1273 / 4096), (637 / 2048), (55 / 64), (3521 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3556 (h : IntegerParameterRepelling ⟨310913085938, 859741210938, 176086165⟩) : (⟨(1273 / 4096), (637 / 2048), (3521 / 4096), (1761 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3557 (h : ∀ c : ℂ, ‖c - (⟨(10177 / 32768), (14089 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(159 / 512), (5089 / 16384), (1761 / 2048), (7045 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10177 / 32768), (14089 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3558 (h : ∀ c : ℂ, ‖c - (⟨(10179 / 32768), (14089 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(5089 / 16384), (2545 / 8192), (1761 / 2048), (7045 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10179 / 32768), (14089 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3559 (h : IntegerParameterRepelling ⟨310607910156, 860046386719, 88043084⟩) : (⟨(159 / 512), (2545 / 8192), (7045 / 8192), (3523 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3560 (h : ∀ c : ℂ, ‖c - (⟨(10181 / 32768), (14089 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(2545 / 8192), (5091 / 16384), (1761 / 2048), (7045 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10181 / 32768), (14089 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3561 (h : ∀ c : ℂ, ‖c - (⟨(10183 / 32768), (14089 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(5091 / 16384), (1273 / 4096), (1761 / 2048), (7045 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10183 / 32768), (14089 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3562 (h : ∀ c : ℂ, ‖c - (⟨(10181 / 32768), (14091 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(2545 / 8192), (5091 / 16384), (7045 / 8192), (3523 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10181 / 32768), (14091 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3563 (h : ∀ c : ℂ, ‖c - (⟨(10183 / 32768), (14091 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(5091 / 16384), (1273 / 4096), (7045 / 8192), (3523 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10183 / 32768), (14091 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3564 (h : IntegerParameterRepelling ⟨310607910156, 860168457031, 88043084⟩) : (⟨(159 / 512), (2545 / 8192), (3523 / 4096), (7047 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3565 (h : IntegerParameterRepelling ⟨310607910156, 860290527344, 88043084⟩) : (⟨(159 / 512), (2545 / 8192), (7047 / 8192), (881 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3566 (h : ∀ c : ℂ, ‖c - (⟨(10181 / 32768), (14093 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(2545 / 8192), (5091 / 16384), (3523 / 4096), (7047 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10181 / 32768), (14093 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3567 (h : ∀ c : ℂ, ‖c - (⟨(10183 / 32768), (14093 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(5091 / 16384), (1273 / 4096), (3523 / 4096), (7047 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10183 / 32768), (14093 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3568 (h : IntegerParameterRepelling ⟨310729980469, 860290527344, 88043084⟩) : (⟨(2545 / 8192), (1273 / 4096), (7047 / 8192), (881 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3569 (h : ∀ c : ℂ, ‖c - (⟨(10185 / 32768), (14089 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1273 / 4096), (5093 / 16384), (1761 / 2048), (7045 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10185 / 32768), (14089 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3570 (h : ∀ c : ℂ, ‖c - (⟨(10187 / 32768), (14089 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(5093 / 16384), (2547 / 8192), (1761 / 2048), (7045 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10187 / 32768), (14089 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3571 (h : ∀ c : ℂ, ‖c - (⟨(5093 / 16384), (14091 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(1273 / 4096), (2547 / 8192), (7045 / 8192), (3523 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(5093 / 16384), (14091 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3572 (h : IntegerParameterRepelling ⟨310974121094, 859924316406, 88043084⟩) : (⟨(2547 / 8192), (637 / 2048), (1761 / 2048), (7045 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3573 (h : ∀ c : ℂ, ‖c - (⟨(5095 / 16384), (14091 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(2547 / 8192), (637 / 2048), (7045 / 8192), (3523 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(5095 / 16384), (14091 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3574 (h : ∀ c : ℂ, ‖c - (⟨(5093 / 16384), (14093 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(1273 / 4096), (2547 / 8192), (3523 / 4096), (7047 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(5093 / 16384), (14093 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3575 (h : ∀ c : ℂ, ‖c - (⟨(5093 / 16384), (14095 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(1273 / 4096), (2547 / 8192), (7047 / 8192), (881 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(5093 / 16384), (14095 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3576 (h : ∀ c : ℂ, ‖c - (⟨(5095 / 16384), (14093 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(2547 / 8192), (637 / 2048), (3523 / 4096), (7047 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(5095 / 16384), (14093 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3577 (h : ∀ c : ℂ, ‖c - (⟨(5095 / 16384), (14095 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(2547 / 8192), (637 / 2048), (7047 / 8192), (881 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(5095 / 16384), (14095 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3578 (h : IntegerParameterRepelling ⟨311279296875, 859619140625, 352172326⟩) : (⟨(637 / 2048), (319 / 1024), (55 / 64), (1761 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3579 (h : IntegerParameterRepelling ⟨311157226562, 859985351562, 176086165⟩) : (⟨(637 / 2048), (1275 / 4096), (1761 / 2048), (3523 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3580 (h : ∀ c : ℂ, ‖c - (⟨(5097 / 16384), (14093 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(637 / 2048), (2549 / 8192), (3523 / 4096), (7047 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(5097 / 16384), (14093 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3581 (h : ∀ c : ℂ, ‖c - (⟨(5097 / 16384), (14095 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(637 / 2048), (2549 / 8192), (7047 / 8192), (881 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(5097 / 16384), (14095 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3582 (h : ∀ c : ℂ, ‖c - (⟨(5099 / 16384), (14093 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(2549 / 8192), (1275 / 4096), (3523 / 4096), (7047 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(5099 / 16384), (14093 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3583 (h : ∀ c : ℂ, ‖c - (⟨(5099 / 16384), (14095 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(2549 / 8192), (1275 / 4096), (7047 / 8192), (881 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(5099 / 16384), (14095 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

end Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalParameterCover
