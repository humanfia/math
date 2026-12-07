import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalParameterCover

open Submission.Obl.relative_characteristic_wake Submission.Obl.localized_attachment_neutral_data
open Complex Set Filter Topology Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalParameterCover

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalBox4736 (h : ∀ c : ℂ, ‖c - (⟨(461 / 512), (751 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(115 / 128), (231 / 256), (375 / 256), (47 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(461 / 512), (751 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4737 (h : ∀ c : ℂ, ‖c - (⟨(463 / 512), (749 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(231 / 256), (29 / 32), (187 / 128), (375 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(463 / 512), (749 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4738 (h : ∀ c : ℂ, ‖c - (⟨(463 / 512), (751 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(231 / 256), (29 / 32), (375 / 256), (47 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(463 / 512), (751 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4739 (h : IntegerParameterRepelling ⟨878906250000, 1472656250000, 5634757166⟩) : (⟨(7 / 8), (113 / 128), (47 / 32), (189 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4740 (h : IntegerParameterRepelling ⟨878906250000, 1480468750000, 5634757166⟩) : (⟨(7 / 8), (113 / 128), (189 / 128), (95 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4741 (h : IntegerParameterRepelling ⟨886718750000, 1472656250000, 5634757166⟩) : (⟨(113 / 128), (57 / 64), (47 / 32), (189 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4742 (h : IntegerParameterRepelling ⟨886718750000, 1480468750000, 5634757166⟩) : (⟨(113 / 128), (57 / 64), (189 / 128), (95 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4743 (h : IntegerParameterRepelling ⟨878906250000, 1488281250000, 5634757166⟩) : (⟨(7 / 8), (113 / 128), (95 / 64), (191 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4744 (h : IntegerParameterRepelling ⟨878906250000, 1496093750000, 5634757166⟩) : (⟨(7 / 8), (113 / 128), (191 / 128), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4745 (h : IntegerParameterRepelling ⟨886718750000, 1488281250000, 5634757166⟩) : (⟨(113 / 128), (57 / 64), (95 / 64), (191 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4746 (h : IntegerParameterRepelling ⟨886718750000, 1496093750000, 5634757166⟩) : (⟨(113 / 128), (57 / 64), (191 / 128), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4747 (h : ∀ c : ℂ, ‖c - (⟨(457 / 512), (753 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(57 / 64), (229 / 256), (47 / 32), (377 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(457 / 512), (753 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4748 (h : IntegerParameterRepelling ⟨892578125000, 1474609375000, 2817378585⟩) : (⟨(57 / 64), (229 / 256), (377 / 256), (189 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4749 (h : ∀ c : ℂ, ‖c - (⟨(459 / 512), (753 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(229 / 256), (115 / 128), (47 / 32), (377 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(459 / 512), (753 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4750 (h : ∀ c : ℂ, ‖c - (⟨(917 / 1024), (755 / 512), (2639883117590780709627 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((2639883117590780709627 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(229 / 256), (459 / 512), (377 / 256), (189 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(917 / 1024), (755 / 512), (2639883117590780709627 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4751 (h : ∀ c : ℂ, ‖c - (⟨(919 / 1024), (755 / 512), (2639883117590780709627 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((2639883117590780709627 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(459 / 512), (115 / 128), (377 / 256), (189 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(919 / 1024), (755 / 512), (2639883117590780709627 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4752 (h : ∀ c : ℂ, ‖c - (⟨(913 / 1024), (1513 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(57 / 64), (457 / 512), (189 / 128), (757 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(913 / 1024), (1513 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4753 (h : ∀ c : ℂ, ‖c - (⟨(913 / 1024), (1515 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(57 / 64), (457 / 512), (757 / 512), (379 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(913 / 1024), (1515 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4754 (h : ∀ c : ℂ, ‖c - (⟨(915 / 1024), (1513 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(457 / 512), (229 / 256), (189 / 128), (757 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(915 / 1024), (1513 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4755 (h : ∀ c : ℂ, ‖c - (⟨(915 / 1024), (1515 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(457 / 512), (229 / 256), (757 / 512), (379 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(915 / 1024), (1515 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4756 (h : IntegerParameterRepelling ⟨891601562500, 1481445312500, 1408689294⟩) : (⟨(57 / 64), (457 / 512), (379 / 256), (759 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4757 (h : IntegerParameterRepelling ⟨891601562500, 1483398437500, 1408689294⟩) : (⟨(57 / 64), (457 / 512), (759 / 512), (95 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4758 (h : ∀ c : ℂ, ‖c - (⟨(915 / 1024), (1517 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(457 / 512), (229 / 256), (379 / 256), (759 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(915 / 1024), (1517 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4759 (h : IntegerParameterRepelling ⟨893554687500, 1483398437500, 1408689294⟩) : (⟨(457 / 512), (229 / 256), (759 / 512), (95 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4760 (h : ∀ c : ℂ, ‖c - (⟨(917 / 1024), (1513 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(229 / 256), (459 / 512), (189 / 128), (757 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(917 / 1024), (1513 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4761 (h : ∀ c : ℂ, ‖c - (⟨(917 / 1024), (1515 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(229 / 256), (459 / 512), (757 / 512), (379 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(917 / 1024), (1515 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4762 (h : ∀ c : ℂ, ‖c - (⟨(919 / 1024), (1513 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(459 / 512), (115 / 128), (189 / 128), (757 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(919 / 1024), (1513 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4763 (h : ∀ c : ℂ, ‖c - (⟨(919 / 1024), (1515 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(459 / 512), (115 / 128), (757 / 512), (379 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(919 / 1024), (1515 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4764 (h : ∀ c : ℂ, ‖c - (⟨(917 / 1024), (1517 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(229 / 256), (459 / 512), (379 / 256), (759 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(917 / 1024), (1517 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4765 (h : ∀ c : ℂ, ‖c - (⟨(1833 / 2048), (1519 / 1024), (659970779397695177407 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((659970779397695177407 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(229 / 256), (917 / 1024), (759 / 512), (95 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1833 / 2048), (1519 / 1024), (659970779397695177407 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4766 (h : ∀ c : ℂ, ‖c - (⟨(1835 / 2048), (1519 / 1024), (659970779397695177407 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((659970779397695177407 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(917 / 1024), (459 / 512), (759 / 512), (95 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1835 / 2048), (1519 / 1024), (659970779397695177407 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4767 (h : ∀ c : ℂ, ‖c - (⟨(919 / 1024), (1517 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(459 / 512), (115 / 128), (379 / 256), (759 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(919 / 1024), (1517 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4768 (h : ∀ c : ℂ, ‖c - (⟨(919 / 1024), (1519 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(459 / 512), (115 / 128), (759 / 512), (95 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(919 / 1024), (1519 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4769 (h : ∀ c : ℂ, ‖c - (⟨(461 / 512), (753 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(115 / 128), (231 / 256), (47 / 32), (377 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(461 / 512), (753 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4770 (h : ∀ c : ℂ, ‖c - (⟨(461 / 512), (755 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(115 / 128), (231 / 256), (377 / 256), (189 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(461 / 512), (755 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4771 (h : ∀ c : ℂ, ‖c - (⟨(463 / 512), (753 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(231 / 256), (29 / 32), (47 / 32), (377 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(463 / 512), (753 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4772 (h : ∀ c : ℂ, ‖c - (⟨(463 / 512), (755 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(231 / 256), (29 / 32), (377 / 256), (189 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(463 / 512), (755 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4773 (h : ∀ c : ℂ, ‖c - (⟨(921 / 1024), (1513 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(115 / 128), (461 / 512), (189 / 128), (757 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(921 / 1024), (1513 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4774 (h : ∀ c : ℂ, ‖c - (⟨(921 / 1024), (1515 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(115 / 128), (461 / 512), (757 / 512), (379 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(921 / 1024), (1515 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4775 (h : ∀ c : ℂ, ‖c - (⟨(923 / 1024), (757 / 512), (2639883117590780709627 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((2639883117590780709627 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(461 / 512), (231 / 256), (189 / 128), (379 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(923 / 1024), (757 / 512), (2639883117590780709627 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4776 (h : ∀ c : ℂ, ‖c - (⟨(921 / 1024), (1517 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(115 / 128), (461 / 512), (379 / 256), (759 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(921 / 1024), (1517 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4777 (h : ∀ c : ℂ, ‖c - (⟨(921 / 1024), (1519 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(115 / 128), (461 / 512), (759 / 512), (95 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(921 / 1024), (1519 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4778 (h : ∀ c : ℂ, ‖c - (⟨(923 / 1024), (1517 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(461 / 512), (231 / 256), (379 / 256), (759 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(923 / 1024), (1517 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4779 (h : ∀ c : ℂ, ‖c - (⟨(923 / 1024), (1519 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(461 / 512), (231 / 256), (759 / 512), (95 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(923 / 1024), (1519 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4780 (h : IntegerParameterRepelling ⟨904296875000, 1478515625000, 2817378585⟩) : (⟨(231 / 256), (29 / 32), (189 / 128), (379 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4781 (h : IntegerParameterRepelling ⟨904296875000, 1482421875000, 2817378585⟩) : (⟨(231 / 256), (29 / 32), (379 / 256), (95 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4782 (h : IntegerParameterRepelling ⟨891601562500, 1485351562500, 1408689294⟩) : (⟨(57 / 64), (457 / 512), (95 / 64), (761 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4783 (h : IntegerParameterRepelling ⟨891601562500, 1487304687500, 1408689294⟩) : (⟨(57 / 64), (457 / 512), (761 / 512), (381 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4784 (h : IntegerParameterRepelling ⟨893554687500, 1485351562500, 1408689294⟩) : (⟨(457 / 512), (229 / 256), (95 / 64), (761 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4785 (h : IntegerParameterRepelling ⟨893554687500, 1487304687500, 1408689294⟩) : (⟨(457 / 512), (229 / 256), (761 / 512), (381 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4786 (h : IntegerParameterRepelling ⟨891601562500, 1489257812500, 1408689294⟩) : (⟨(57 / 64), (457 / 512), (381 / 256), (763 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4787 (h : IntegerParameterRepelling ⟨891601562500, 1491210937500, 1408689294⟩) : (⟨(57 / 64), (457 / 512), (763 / 512), (191 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4788 (h : IntegerParameterRepelling ⟨893554687500, 1489257812500, 1408689294⟩) : (⟨(457 / 512), (229 / 256), (381 / 256), (763 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4789 (h : IntegerParameterRepelling ⟨893554687500, 1491210937500, 1408689294⟩) : (⟨(457 / 512), (229 / 256), (763 / 512), (191 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4790 (h : ∀ c : ℂ, ‖c - (⟨(1833 / 2048), (1521 / 1024), (659970779397695177407 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((659970779397695177407 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(229 / 256), (917 / 1024), (95 / 64), (761 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1833 / 2048), (1521 / 1024), (659970779397695177407 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4791 (h : ∀ c : ℂ, ‖c - (⟨(1835 / 2048), (3041 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(917 / 1024), (459 / 512), (95 / 64), (1521 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1835 / 2048), (3041 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4792 (h : ∀ c : ℂ, ‖c - (⟨(1835 / 2048), (3043 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(917 / 1024), (459 / 512), (1521 / 1024), (761 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1835 / 2048), (3043 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4793 (h : ∀ c : ℂ, ‖c - (⟨(1833 / 2048), (3045 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(229 / 256), (917 / 1024), (761 / 512), (1523 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1833 / 2048), (3045 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4794 (h : ∀ c : ℂ, ‖c - (⟨(1833 / 2048), (3047 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(229 / 256), (917 / 1024), (1523 / 1024), (381 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1833 / 2048), (3047 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4795 (h : ∀ c : ℂ, ‖c - (⟨(1835 / 2048), (3045 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(917 / 1024), (459 / 512), (761 / 512), (1523 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1835 / 2048), (3045 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4796 (h : ∀ c : ℂ, ‖c - (⟨(1835 / 2048), (3047 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(917 / 1024), (459 / 512), (1523 / 1024), (381 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1835 / 2048), (3047 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4797 (h : ∀ c : ℂ, ‖c - (⟨(1837 / 2048), (1521 / 1024), (659970779397695177407 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((659970779397695177407 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(459 / 512), (919 / 1024), (95 / 64), (761 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1837 / 2048), (1521 / 1024), (659970779397695177407 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4798 (h : ∀ c : ℂ, ‖c - (⟨(1839 / 2048), (1521 / 1024), (659970779397695177407 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((659970779397695177407 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(919 / 1024), (115 / 128), (95 / 64), (761 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1839 / 2048), (1521 / 1024), (659970779397695177407 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4799 (h : ∀ c : ℂ, ‖c - (⟨(1837 / 2048), (3045 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(459 / 512), (919 / 1024), (761 / 512), (1523 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1837 / 2048), (3045 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4800 (h : ∀ c : ℂ, ‖c - (⟨(1837 / 2048), (3047 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(459 / 512), (919 / 1024), (1523 / 1024), (381 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1837 / 2048), (3047 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4801 (h : ∀ c : ℂ, ‖c - (⟨(1839 / 2048), (3045 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(919 / 1024), (115 / 128), (761 / 512), (1523 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1839 / 2048), (3045 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4802 (h : ∀ c : ℂ, ‖c - (⟨(1839 / 2048), (3047 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(919 / 1024), (115 / 128), (1523 / 1024), (381 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1839 / 2048), (3047 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4803 (h : ∀ c : ℂ, ‖c - (⟨(1833 / 2048), (3049 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(229 / 256), (917 / 1024), (381 / 256), (1525 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1833 / 2048), (3049 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4804 (h : ∀ c : ℂ, ‖c - (⟨(1833 / 2048), (3051 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(229 / 256), (917 / 1024), (1525 / 1024), (763 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1833 / 2048), (3051 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4805 (h : ∀ c : ℂ, ‖c - (⟨(1835 / 2048), (3049 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(917 / 1024), (459 / 512), (381 / 256), (1525 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1835 / 2048), (3049 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4806 (h : ∀ c : ℂ, ‖c - (⟨(1835 / 2048), (3051 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(917 / 1024), (459 / 512), (1525 / 1024), (763 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1835 / 2048), (3051 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4807 (h : ∀ c : ℂ, ‖c - (⟨(1833 / 2048), (3053 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(229 / 256), (917 / 1024), (763 / 512), (1527 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1833 / 2048), (3053 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4808 (h : ∀ c : ℂ, ‖c - (⟨(1833 / 2048), (3055 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(229 / 256), (917 / 1024), (1527 / 1024), (191 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1833 / 2048), (3055 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4809 (h : ∀ c : ℂ, ‖c - (⟨(1835 / 2048), (3053 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(917 / 1024), (459 / 512), (763 / 512), (1527 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1835 / 2048), (3053 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4810 (h : ∀ c : ℂ, ‖c - (⟨(3669 / 4096), (3055 / 2048), (10312043428088987147 / 18889465931478580854784)⟩ : RationalRayDisk).center‖ ≤ ((10312043428088987147 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar) : (⟨(917 / 1024), (1835 / 2048), (1527 / 1024), (191 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(3669 / 4096), (3055 / 2048), (10312043428088987147 / 18889465931478580854784)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4811 (h : ∀ c : ℂ, ‖c - (⟨(3671 / 4096), (3055 / 2048), (10312043428088987147 / 18889465931478580854784)⟩ : RationalRayDisk).center‖ ≤ ((10312043428088987147 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar) : (⟨(1835 / 2048), (459 / 512), (1527 / 1024), (191 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(3671 / 4096), (3055 / 2048), (10312043428088987147 / 18889465931478580854784)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4812 (h : ∀ c : ℂ, ‖c - (⟨(1837 / 2048), (3049 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(459 / 512), (919 / 1024), (381 / 256), (1525 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1837 / 2048), (3049 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4813 (h : ∀ c : ℂ, ‖c - (⟨(1837 / 2048), (3051 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(459 / 512), (919 / 1024), (1525 / 1024), (763 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1837 / 2048), (3051 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4814 (h : ∀ c : ℂ, ‖c - (⟨(1839 / 2048), (3049 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(919 / 1024), (115 / 128), (381 / 256), (1525 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1839 / 2048), (3049 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4815 (h : ∀ c : ℂ, ‖c - (⟨(1839 / 2048), (3051 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(919 / 1024), (115 / 128), (1525 / 1024), (763 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1839 / 2048), (3051 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4816 (h : ∀ c : ℂ, ‖c - (⟨(1837 / 2048), (3053 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(459 / 512), (919 / 1024), (763 / 512), (1527 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1837 / 2048), (3053 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4817 (h : ∀ c : ℂ, ‖c - (⟨(3673 / 4096), (3055 / 2048), (10312043428088987147 / 18889465931478580854784)⟩ : RationalRayDisk).center‖ ≤ ((10312043428088987147 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar) : (⟨(459 / 512), (1837 / 2048), (1527 / 1024), (191 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(3673 / 4096), (3055 / 2048), (10312043428088987147 / 18889465931478580854784)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4818 (h : ∀ c : ℂ, ‖c - (⟨(3675 / 4096), (3055 / 2048), (10312043428088987147 / 18889465931478580854784)⟩ : RationalRayDisk).center‖ ≤ ((10312043428088987147 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar) : (⟨(1837 / 2048), (919 / 1024), (1527 / 1024), (191 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(3675 / 4096), (3055 / 2048), (10312043428088987147 / 18889465931478580854784)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4819 (h : ∀ c : ℂ, ‖c - (⟨(1839 / 2048), (3053 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(919 / 1024), (115 / 128), (763 / 512), (1527 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1839 / 2048), (3053 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4820 (h : IntegerParameterRepelling ⟨897949218750, 1491699218750, 704344649⟩) : (⟨(919 / 1024), (115 / 128), (1527 / 1024), (191 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4821 (h : IntegerParameterRepelling ⟨891601562500, 1493164062500, 1408689294⟩) : (⟨(57 / 64), (457 / 512), (191 / 128), (765 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4822 (h : IntegerParameterRepelling ⟨891601562500, 1495117187500, 1408689294⟩) : (⟨(57 / 64), (457 / 512), (765 / 512), (383 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4823 (h : IntegerParameterRepelling ⟨893554687500, 1493164062500, 1408689294⟩) : (⟨(457 / 512), (229 / 256), (191 / 128), (765 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4824 (h : IntegerParameterRepelling ⟨893554687500, 1495117187500, 1408689294⟩) : (⟨(457 / 512), (229 / 256), (765 / 512), (383 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4825 (h : IntegerParameterRepelling ⟨892578125000, 1498046875000, 2817378585⟩) : (⟨(57 / 64), (229 / 256), (383 / 256), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4826 (h : IntegerParameterRepelling ⟨895019531250, 1492675781250, 704344649⟩) : (⟨(229 / 256), (917 / 1024), (191 / 128), (1529 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4827 (h : IntegerParameterRepelling ⟨895019531250, 1493652343750, 704344649⟩) : (⟨(229 / 256), (917 / 1024), (1529 / 1024), (765 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4828 (h : ∀ c : ℂ, ‖c - (⟨(3669 / 4096), (3057 / 2048), (10312043428088987147 / 18889465931478580854784)⟩ : RationalRayDisk).center‖ ≤ ((10312043428088987147 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar) : (⟨(917 / 1024), (1835 / 2048), (191 / 128), (1529 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(3669 / 4096), (3057 / 2048), (10312043428088987147 / 18889465931478580854784)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4829 (h : ∀ c : ℂ, ‖c - (⟨(3671 / 4096), (6113 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1835 / 2048), (459 / 512), (191 / 128), (3057 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(3671 / 4096), (6113 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4830 (h : ∀ c : ℂ, ‖c - (⟨(3671 / 4096), (6115 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1835 / 2048), (459 / 512), (3057 / 2048), (1529 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(3671 / 4096), (6115 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4831 (h : ∀ c : ℂ, ‖c - (⟨(3669 / 4096), (6117 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(917 / 1024), (1835 / 2048), (1529 / 1024), (3059 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(3669 / 4096), (6117 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4832 (h : ∀ c : ℂ, ‖c - (⟨(3669 / 4096), (6119 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(917 / 1024), (1835 / 2048), (3059 / 2048), (765 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(3669 / 4096), (6119 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4833 (h : ∀ c : ℂ, ‖c - (⟨(3671 / 4096), (6117 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1835 / 2048), (459 / 512), (1529 / 1024), (3059 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(3671 / 4096), (6117 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4834 (h : ∀ c : ℂ, ‖c - (⟨(3671 / 4096), (6119 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1835 / 2048), (459 / 512), (3059 / 2048), (765 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(3671 / 4096), (6119 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4835 (h : IntegerParameterRepelling ⟨895019531250, 1494628906250, 704344649⟩) : (⟨(229 / 256), (917 / 1024), (765 / 512), (1531 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4836 (h : IntegerParameterRepelling ⟨895019531250, 1495605468750, 704344649⟩) : (⟨(229 / 256), (917 / 1024), (1531 / 1024), (383 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4837 (h : ∀ c : ℂ, ‖c - (⟨(3669 / 4096), (6121 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(917 / 1024), (1835 / 2048), (765 / 512), (3061 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(3669 / 4096), (6121 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4838 (h : IntegerParameterRepelling ⟨895751953125, 1494873046875, 352172326⟩) : (⟨(917 / 1024), (1835 / 2048), (3061 / 2048), (1531 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4839 (h : ∀ c : ℂ, ‖c - (⟨(3671 / 4096), (6121 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1835 / 2048), (459 / 512), (765 / 512), (3061 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(3671 / 4096), (6121 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4840 (h : ∀ c : ℂ, ‖c - (⟨(7341 / 8192), (6123 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1835 / 2048), (3671 / 4096), (3061 / 2048), (1531 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7341 / 8192), (6123 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4841 (h : ∀ c : ℂ, ‖c - (⟨(7343 / 8192), (6123 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(3671 / 4096), (459 / 512), (3061 / 2048), (1531 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7343 / 8192), (6123 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4842 (h : IntegerParameterRepelling ⟨895751953125, 1495361328125, 352172326⟩) : (⟨(917 / 1024), (1835 / 2048), (1531 / 1024), (3063 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4843 (h : IntegerParameterRepelling ⟨895751953125, 1495849609375, 352172326⟩) : (⟨(917 / 1024), (1835 / 2048), (3063 / 2048), (383 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4844 (h : ∀ c : ℂ, ‖c - (⟨(7341 / 8192), (6125 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1835 / 2048), (3671 / 4096), (1531 / 1024), (3063 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7341 / 8192), (6125 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4845 (h : ∀ c : ℂ, ‖c - (⟨(7343 / 8192), (6125 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(3671 / 4096), (459 / 512), (1531 / 1024), (3063 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7343 / 8192), (6125 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4846 (h : ∀ c : ℂ, ‖c - (⟨(7341 / 8192), (12253 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1835 / 2048), (3671 / 4096), (3063 / 2048), (6127 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7341 / 8192), (12253 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4847 (h : ∀ c : ℂ, ‖c - (⟨(7341 / 8192), (12255 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1835 / 2048), (3671 / 4096), (6127 / 4096), (383 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7341 / 8192), (12255 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4848 (h : ∀ c : ℂ, ‖c - (⟨(7343 / 8192), (6127 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(3671 / 4096), (459 / 512), (3063 / 2048), (383 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7343 / 8192), (6127 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4849 (h : ∀ c : ℂ, ‖c - (⟨(3673 / 4096), (6113 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(459 / 512), (1837 / 2048), (191 / 128), (3057 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(3673 / 4096), (6113 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4850 (h : ∀ c : ℂ, ‖c - (⟨(3673 / 4096), (6115 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(459 / 512), (1837 / 2048), (3057 / 2048), (1529 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(3673 / 4096), (6115 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4851 (h : ∀ c : ℂ, ‖c - (⟨(3675 / 4096), (6113 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1837 / 2048), (919 / 1024), (191 / 128), (3057 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(3675 / 4096), (6113 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4852 (h : ∀ c : ℂ, ‖c - (⟨(3675 / 4096), (6115 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1837 / 2048), (919 / 1024), (3057 / 2048), (1529 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(3675 / 4096), (6115 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4853 (h : ∀ c : ℂ, ‖c - (⟨(3673 / 4096), (6117 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(459 / 512), (1837 / 2048), (1529 / 1024), (3059 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(3673 / 4096), (6117 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4854 (h : ∀ c : ℂ, ‖c - (⟨(3673 / 4096), (6119 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(459 / 512), (1837 / 2048), (3059 / 2048), (765 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(3673 / 4096), (6119 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4855 (h : ∀ c : ℂ, ‖c - (⟨(3675 / 4096), (6117 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1837 / 2048), (919 / 1024), (1529 / 1024), (3059 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(3675 / 4096), (6117 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4856 (h : ∀ c : ℂ, ‖c - (⟨(3675 / 4096), (6119 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1837 / 2048), (919 / 1024), (3059 / 2048), (765 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(3675 / 4096), (6119 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4857 (h : IntegerParameterRepelling ⟨897949218750, 1492675781250, 704344649⟩) : (⟨(919 / 1024), (115 / 128), (191 / 128), (1529 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4858 (h : IntegerParameterRepelling ⟨897949218750, 1493652343750, 704344649⟩) : (⟨(919 / 1024), (115 / 128), (1529 / 1024), (765 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4859 (h : ∀ c : ℂ, ‖c - (⟨(3673 / 4096), (6121 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(459 / 512), (1837 / 2048), (765 / 512), (3061 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(3673 / 4096), (6121 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4860 (h : ∀ c : ℂ, ‖c - (⟨(7345 / 8192), (6123 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(459 / 512), (3673 / 4096), (3061 / 2048), (1531 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7345 / 8192), (6123 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4861 (h : ∀ c : ℂ, ‖c - (⟨(7347 / 8192), (6123 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(3673 / 4096), (1837 / 2048), (3061 / 2048), (1531 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7347 / 8192), (6123 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4862 (h : ∀ c : ℂ, ‖c - (⟨(3675 / 4096), (6121 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1837 / 2048), (919 / 1024), (765 / 512), (3061 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(3675 / 4096), (6121 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4863 (h : IntegerParameterRepelling ⟨897216796875, 1494873046875, 352172326⟩) : (⟨(1837 / 2048), (919 / 1024), (3061 / 2048), (1531 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

end Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalParameterCover
