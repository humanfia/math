import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalParameterCover

open Submission.Obl.relative_characteristic_wake Submission.Obl.localized_attachment_neutral_data
open Complex Set Filter Topology Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalParameterCover

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalBox4992 (h : ∀ c : ℂ, ‖c - (⟨(29397 / 32768), (49105 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(7349 / 8192), (14699 / 16384), (3069 / 2048), (24553 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29397 / 32768), (49105 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4993 (h : ∀ c : ℂ, ‖c - (⟨(29397 / 32768), (49107 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(7349 / 8192), (14699 / 16384), (24553 / 16384), (12277 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29397 / 32768), (49107 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4994 (h : ∀ c : ℂ, ‖c - (⟨(29399 / 32768), (49105 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(14699 / 16384), (3675 / 4096), (3069 / 2048), (24553 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29399 / 32768), (49105 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4995 (h : ∀ c : ℂ, ‖c - (⟨(29399 / 32768), (49107 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(14699 / 16384), (3675 / 4096), (24553 / 16384), (12277 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29399 / 32768), (49107 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4996 (h : ∀ c : ℂ, ‖c - (⟨(29397 / 32768), (49109 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(7349 / 8192), (14699 / 16384), (12277 / 8192), (24555 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29397 / 32768), (49109 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4997 (h : ∀ c : ℂ, ‖c - (⟨(29397 / 32768), (49111 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(7349 / 8192), (14699 / 16384), (24555 / 16384), (6139 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29397 / 32768), (49111 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4998 (h : ∀ c : ℂ, ‖c - (⟨(29399 / 32768), (49109 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(14699 / 16384), (3675 / 4096), (12277 / 8192), (24555 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29399 / 32768), (49109 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4999 (h : ∀ c : ℂ, ‖c - (⟨(29399 / 32768), (49111 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(14699 / 16384), (3675 / 4096), (24555 / 16384), (6139 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29399 / 32768), (49111 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5000 (h : IntegerParameterRepelling ⟨897033691406, 1498840332031, 88043084⟩) : (⟨(1837 / 2048), (7349 / 8192), (6139 / 4096), (12279 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5001 (h : IntegerParameterRepelling ⟨897033691406, 1498962402344, 88043084⟩) : (⟨(1837 / 2048), (7349 / 8192), (12279 / 8192), (1535 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5002 (h : ∀ c : ℂ, ‖c - (⟨(29397 / 32768), (49113 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(7349 / 8192), (14699 / 16384), (6139 / 4096), (24557 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29397 / 32768), (49113 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5003 (h : ∀ c : ℂ, ‖c - (⟨(29397 / 32768), (49115 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(7349 / 8192), (14699 / 16384), (24557 / 16384), (12279 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29397 / 32768), (49115 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5004 (h : ∀ c : ℂ, ‖c - (⟨(29399 / 32768), (49113 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(14699 / 16384), (3675 / 4096), (6139 / 4096), (24557 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29399 / 32768), (49113 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5005 (h : ∀ c : ℂ, ‖c - (⟨(29399 / 32768), (49115 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(14699 / 16384), (3675 / 4096), (24557 / 16384), (12279 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29399 / 32768), (49115 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5006 (h : IntegerParameterRepelling ⟨897125244141, 1498931884766, 44021544⟩) : (⟨(7349 / 8192), (14699 / 16384), (12279 / 8192), (24559 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5007 (h : IntegerParameterRepelling ⟨897125244141, 1498992919922, 44021544⟩) : (⟨(7349 / 8192), (14699 / 16384), (24559 / 16384), (1535 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5008 (h : ∀ c : ℂ, ‖c - (⟨(58797 / 65536), (49117 / 32768), (41248173712355948589 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((41248173712355948589 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(14699 / 16384), (29399 / 32768), (12279 / 8192), (24559 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(58797 / 65536), (49117 / 32768), (41248173712355948589 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5009 (h : ∀ c : ℂ, ‖c - (⟨(58799 / 65536), (49117 / 32768), (41248173712355948589 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((41248173712355948589 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(29399 / 32768), (3675 / 4096), (12279 / 8192), (24559 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(58799 / 65536), (49117 / 32768), (41248173712355948589 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5010 (h : IntegerParameterRepelling ⟨897186279297, 1498992919922, 44021544⟩) : (⟨(14699 / 16384), (3675 / 4096), (24559 / 16384), (1535 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5011 (h : IntegerParameterRepelling ⟨897277832031, 1498596191406, 88043084⟩) : (⟨(3675 / 4096), (7351 / 8192), (3069 / 2048), (12277 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5012 (h : ∀ c : ℂ, ‖c - (⟨(29401 / 32768), (49109 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(3675 / 4096), (14701 / 16384), (12277 / 8192), (24555 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29401 / 32768), (49109 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5013 (h : ∀ c : ℂ, ‖c - (⟨(29401 / 32768), (49111 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(3675 / 4096), (14701 / 16384), (24555 / 16384), (6139 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29401 / 32768), (49111 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5014 (h : IntegerParameterRepelling ⟨897308349609, 1498687744141, 44021544⟩) : (⟨(14701 / 16384), (7351 / 8192), (12277 / 8192), (24555 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5015 (h : IntegerParameterRepelling ⟨897308349609, 1498748779297, 44021544⟩) : (⟨(14701 / 16384), (7351 / 8192), (24555 / 16384), (6139 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5016 (h : IntegerParameterRepelling ⟨897399902344, 1498596191406, 88043084⟩) : (⟨(7351 / 8192), (919 / 1024), (3069 / 2048), (12277 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5017 (h : IntegerParameterRepelling ⟨897399902344, 1498718261719, 88043084⟩) : (⟨(7351 / 8192), (919 / 1024), (12277 / 8192), (6139 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5018 (h : ∀ c : ℂ, ‖c - (⟨(29401 / 32768), (49113 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(3675 / 4096), (14701 / 16384), (6139 / 4096), (24557 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29401 / 32768), (49113 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5019 (h : ∀ c : ℂ, ‖c - (⟨(58801 / 65536), (49115 / 32768), (41248173712355948589 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((41248173712355948589 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(3675 / 4096), (29401 / 32768), (24557 / 16384), (12279 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(58801 / 65536), (49115 / 32768), (41248173712355948589 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5020 (h : ∀ c : ℂ, ‖c - (⟨(58803 / 65536), (49115 / 32768), (41248173712355948589 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((41248173712355948589 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(29401 / 32768), (14701 / 16384), (24557 / 16384), (12279 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(58803 / 65536), (49115 / 32768), (41248173712355948589 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5021 (h : IntegerParameterRepelling ⟨897308349609, 1498809814453, 44021544⟩) : (⟨(14701 / 16384), (7351 / 8192), (6139 / 4096), (24557 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5022 (h : IntegerParameterRepelling ⟨897308349609, 1498870849609, 44021544⟩) : (⟨(14701 / 16384), (7351 / 8192), (24557 / 16384), (12279 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5023 (h : ∀ c : ℂ, ‖c - (⟨(58801 / 65536), (49117 / 32768), (41248173712355948589 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((41248173712355948589 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(3675 / 4096), (29401 / 32768), (12279 / 8192), (24559 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(58801 / 65536), (49117 / 32768), (41248173712355948589 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5024 (h : ∀ c : ℂ, ‖c - (⟨(58803 / 65536), (49117 / 32768), (41248173712355948589 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((41248173712355948589 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(29401 / 32768), (14701 / 16384), (12279 / 8192), (24559 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(58803 / 65536), (49117 / 32768), (41248173712355948589 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5025 (h : ∀ c : ℂ, ‖c - (⟨(58801 / 65536), (98237 / 65536), (13043817825332782213 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(3675 / 4096), (29401 / 32768), (24559 / 16384), (49119 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(58801 / 65536), (98237 / 65536), (13043817825332782213 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5026 (h : ∀ c : ℂ, ‖c - (⟨(58801 / 65536), (98239 / 65536), (13043817825332782213 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(3675 / 4096), (29401 / 32768), (49119 / 32768), (1535 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(58801 / 65536), (98239 / 65536), (13043817825332782213 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5027 (h : ∀ c : ℂ, ‖c - (⟨(58803 / 65536), (98237 / 65536), (13043817825332782213 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(29401 / 32768), (14701 / 16384), (24559 / 16384), (49119 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(58803 / 65536), (98237 / 65536), (13043817825332782213 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5028 (h : ∀ c : ℂ, ‖c - (⟨(58803 / 65536), (98239 / 65536), (13043817825332782213 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(29401 / 32768), (14701 / 16384), (49119 / 32768), (1535 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(58803 / 65536), (98239 / 65536), (13043817825332782213 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5029 (h : ∀ c : ℂ, ‖c - (⟨(58805 / 65536), (49117 / 32768), (41248173712355948589 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((41248173712355948589 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(14701 / 16384), (29403 / 32768), (12279 / 8192), (24559 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(58805 / 65536), (49117 / 32768), (41248173712355948589 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5030 (h : ∀ c : ℂ, ‖c - (⟨(58807 / 65536), (49117 / 32768), (41248173712355948589 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((41248173712355948589 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(29403 / 32768), (7351 / 8192), (12279 / 8192), (24559 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(58807 / 65536), (49117 / 32768), (41248173712355948589 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5031 (h : ∀ c : ℂ, ‖c - (⟨(58805 / 65536), (98237 / 65536), (13043817825332782213 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(14701 / 16384), (29403 / 32768), (24559 / 16384), (49119 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(58805 / 65536), (98237 / 65536), (13043817825332782213 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5032 (h : ∀ c : ℂ, ‖c - (⟨(58805 / 65536), (98239 / 65536), (13043817825332782213 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(14701 / 16384), (29403 / 32768), (49119 / 32768), (1535 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(58805 / 65536), (98239 / 65536), (13043817825332782213 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5033 (h : ∀ c : ℂ, ‖c - (⟨(58807 / 65536), (98237 / 65536), (13043817825332782213 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(29403 / 32768), (7351 / 8192), (24559 / 16384), (49119 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(58807 / 65536), (98237 / 65536), (13043817825332782213 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5034 (h : ∀ c : ℂ, ‖c - (⟨(58807 / 65536), (98239 / 65536), (13043817825332782213 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(29403 / 32768), (7351 / 8192), (49119 / 32768), (1535 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(58807 / 65536), (98239 / 65536), (13043817825332782213 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5035 (h : IntegerParameterRepelling ⟨897399902344, 1498840332031, 88043084⟩) : (⟨(7351 / 8192), (919 / 1024), (6139 / 4096), (12279 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5036 (h : IntegerParameterRepelling ⟨897369384766, 1498931884766, 44021544⟩) : (⟨(7351 / 8192), (14703 / 16384), (12279 / 8192), (24559 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5037 (h : IntegerParameterRepelling ⟨897369384766, 1498992919922, 44021544⟩) : (⟨(7351 / 8192), (14703 / 16384), (24559 / 16384), (1535 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5038 (h : IntegerParameterRepelling ⟨897430419922, 1498931884766, 44021544⟩) : (⟨(14703 / 16384), (919 / 1024), (12279 / 8192), (24559 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5039 (h : IntegerParameterRepelling ⟨897430419922, 1498992919922, 44021544⟩) : (⟨(14703 / 16384), (919 / 1024), (24559 / 16384), (1535 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5040 (h : IntegerParameterRepelling ⟨896728515625, 1499267578125, 352172326⟩) : (⟨(459 / 512), (1837 / 2048), (1535 / 1024), (3071 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5041 (h : IntegerParameterRepelling ⟨896728515625, 1499755859375, 352172326⟩) : (⟨(459 / 512), (1837 / 2048), (3071 / 2048), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5042 (h : IntegerParameterRepelling ⟨897033691406, 1499084472656, 88043084⟩) : (⟨(1837 / 2048), (7349 / 8192), (1535 / 1024), (12281 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5043 (h : IntegerParameterRepelling ⟨897033691406, 1499206542969, 88043084⟩) : (⟨(1837 / 2048), (7349 / 8192), (12281 / 8192), (6141 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5044 (h : IntegerParameterRepelling ⟨897155761719, 1499084472656, 88043084⟩) : (⟨(7349 / 8192), (3675 / 4096), (1535 / 1024), (12281 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5045 (h : IntegerParameterRepelling ⟨897155761719, 1499206542969, 88043084⟩) : (⟨(7349 / 8192), (3675 / 4096), (12281 / 8192), (6141 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5046 (h : IntegerParameterRepelling ⟨897094726562, 1499389648438, 176086165⟩) : (⟨(1837 / 2048), (3675 / 4096), (6141 / 4096), (3071 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5047 (h : ∀ c : ℂ, ‖c - (⟨(58801 / 65536), (98241 / 65536), (13043817825332782213 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(3675 / 4096), (29401 / 32768), (1535 / 1024), (49121 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(58801 / 65536), (98241 / 65536), (13043817825332782213 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5048 (h : ∀ c : ℂ, ‖c - (⟨(58801 / 65536), (98243 / 65536), (13043817825332782213 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(3675 / 4096), (29401 / 32768), (49121 / 32768), (24561 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(58801 / 65536), (98243 / 65536), (13043817825332782213 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5049 (h : ∀ c : ℂ, ‖c - (⟨(58803 / 65536), (98241 / 65536), (13043817825332782213 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(29401 / 32768), (14701 / 16384), (1535 / 1024), (49121 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(58803 / 65536), (98241 / 65536), (13043817825332782213 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5050 (h : ∀ c : ℂ, ‖c - (⟨(58803 / 65536), (98243 / 65536), (13043817825332782213 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(29401 / 32768), (14701 / 16384), (49121 / 32768), (24561 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(58803 / 65536), (98243 / 65536), (13043817825332782213 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5051 (h : IntegerParameterRepelling ⟨897247314453, 1499114990234, 44021544⟩) : (⟨(3675 / 4096), (14701 / 16384), (24561 / 16384), (12281 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5052 (h : ∀ c : ℂ, ‖c - (⟨(58805 / 65536), (98241 / 65536), (13043817825332782213 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(14701 / 16384), (29403 / 32768), (1535 / 1024), (49121 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(58805 / 65536), (98241 / 65536), (13043817825332782213 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5053 (h : ∀ c : ℂ, ‖c - (⟨(58805 / 65536), (98243 / 65536), (13043817825332782213 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(14701 / 16384), (29403 / 32768), (49121 / 32768), (24561 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(58805 / 65536), (98243 / 65536), (13043817825332782213 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5054 (h : ∀ c : ℂ, ‖c - (⟨(58807 / 65536), (98241 / 65536), (13043817825332782213 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(29403 / 32768), (7351 / 8192), (1535 / 1024), (49121 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(58807 / 65536), (98241 / 65536), (13043817825332782213 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5055 (h : ∀ c : ℂ, ‖c - (⟨(58807 / 65536), (98243 / 65536), (13043817825332782213 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(29403 / 32768), (7351 / 8192), (49121 / 32768), (24561 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(58807 / 65536), (98243 / 65536), (13043817825332782213 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5056 (h : ∀ c : ℂ, ‖c - (⟨(58805 / 65536), (98245 / 65536), (13043817825332782213 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(14701 / 16384), (29403 / 32768), (24561 / 16384), (49123 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(58805 / 65536), (98245 / 65536), (13043817825332782213 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5057 (h : ∀ c : ℂ, ‖c - (⟨(58805 / 65536), (98247 / 65536), (13043817825332782213 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(14701 / 16384), (29403 / 32768), (49123 / 32768), (12281 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(58805 / 65536), (98247 / 65536), (13043817825332782213 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5058 (h : ∀ c : ℂ, ‖c - (⟨(58807 / 65536), (98245 / 65536), (13043817825332782213 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(29403 / 32768), (7351 / 8192), (24561 / 16384), (49123 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(58807 / 65536), (98245 / 65536), (13043817825332782213 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5059 (h : ∀ c : ℂ, ‖c - (⟨(58807 / 65536), (98247 / 65536), (13043817825332782213 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(29403 / 32768), (7351 / 8192), (49123 / 32768), (12281 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(58807 / 65536), (98247 / 65536), (13043817825332782213 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5060 (h : IntegerParameterRepelling ⟨897247314453, 1499176025391, 44021544⟩) : (⟨(3675 / 4096), (14701 / 16384), (12281 / 8192), (24563 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5061 (h : IntegerParameterRepelling ⟨897247314453, 1499237060547, 44021544⟩) : (⟨(3675 / 4096), (14701 / 16384), (24563 / 16384), (6141 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5062 (h : ∀ c : ℂ, ‖c - (⟨(58805 / 65536), (98249 / 65536), (13043817825332782213 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(14701 / 16384), (29403 / 32768), (12281 / 8192), (49125 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(58805 / 65536), (98249 / 65536), (13043817825332782213 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5063 (h : IntegerParameterRepelling ⟨897293090820, 1499191284180, 22010774⟩) : (⟨(14701 / 16384), (29403 / 32768), (49125 / 32768), (24563 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5064 (h : ∀ c : ℂ, ‖c - (⟨(117613 / 131072), (98249 / 65536), (20624086856177974295 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((20624086856177974295 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(29403 / 32768), (58807 / 65536), (12281 / 8192), (49125 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(117613 / 131072), (98249 / 65536), (20624086856177974295 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5065 (h : ∀ c : ℂ, ‖c - (⟨(117615 / 131072), (98249 / 65536), (20624086856177974295 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((20624086856177974295 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(58807 / 65536), (7351 / 8192), (12281 / 8192), (49125 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(117615 / 131072), (98249 / 65536), (20624086856177974295 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5066 (h : IntegerParameterRepelling ⟨897323608398, 1499191284180, 22010774⟩) : (⟨(29403 / 32768), (7351 / 8192), (49125 / 32768), (24563 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5067 (h : IntegerParameterRepelling ⟨897308349609, 1499237060547, 44021544⟩) : (⟨(14701 / 16384), (7351 / 8192), (24563 / 16384), (6141 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5068 (h : ∀ c : ℂ, ‖c - (⟨(58809 / 65536), (98241 / 65536), (13043817825332782213 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(7351 / 8192), (29405 / 32768), (1535 / 1024), (49121 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(58809 / 65536), (98241 / 65536), (13043817825332782213 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5069 (h : ∀ c : ℂ, ‖c - (⟨(58809 / 65536), (98243 / 65536), (13043817825332782213 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(7351 / 8192), (29405 / 32768), (49121 / 32768), (24561 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(58809 / 65536), (98243 / 65536), (13043817825332782213 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5070 (h : ∀ c : ℂ, ‖c - (⟨(58811 / 65536), (98241 / 65536), (13043817825332782213 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(29405 / 32768), (14703 / 16384), (1535 / 1024), (49121 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(58811 / 65536), (98241 / 65536), (13043817825332782213 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5071 (h : ∀ c : ℂ, ‖c - (⟨(58811 / 65536), (98243 / 65536), (13043817825332782213 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(29405 / 32768), (14703 / 16384), (49121 / 32768), (24561 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(58811 / 65536), (98243 / 65536), (13043817825332782213 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5072 (h : ∀ c : ℂ, ‖c - (⟨(58809 / 65536), (98245 / 65536), (13043817825332782213 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(7351 / 8192), (29405 / 32768), (24561 / 16384), (49123 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(58809 / 65536), (98245 / 65536), (13043817825332782213 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5073 (h : ∀ c : ℂ, ‖c - (⟨(117617 / 131072), (98247 / 65536), (20624086856177974295 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((20624086856177974295 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(7351 / 8192), (58809 / 65536), (49123 / 32768), (12281 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(117617 / 131072), (98247 / 65536), (20624086856177974295 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5074 (h : ∀ c : ℂ, ‖c - (⟨(117619 / 131072), (98247 / 65536), (20624086856177974295 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((20624086856177974295 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(58809 / 65536), (29405 / 32768), (49123 / 32768), (12281 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(117619 / 131072), (98247 / 65536), (20624086856177974295 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5075 (h : IntegerParameterRepelling ⟨897384643555, 1499099731445, 22010774⟩) : (⟨(29405 / 32768), (14703 / 16384), (24561 / 16384), (49123 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5076 (h : ∀ c : ℂ, ‖c - (⟨(117621 / 131072), (98247 / 65536), (20624086856177974295 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((20624086856177974295 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(29405 / 32768), (58811 / 65536), (49123 / 32768), (12281 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(117621 / 131072), (98247 / 65536), (20624086856177974295 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5077 (h : ∀ c : ℂ, ‖c - (⟨(117623 / 131072), (98247 / 65536), (20624086856177974295 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((20624086856177974295 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(58811 / 65536), (14703 / 16384), (49123 / 32768), (12281 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(117623 / 131072), (98247 / 65536), (20624086856177974295 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5078 (h : IntegerParameterRepelling ⟨897430419922, 1499053955078, 44021544⟩) : (⟨(14703 / 16384), (919 / 1024), (1535 / 1024), (24561 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5079 (h : IntegerParameterRepelling ⟨897430419922, 1499114990234, 44021544⟩) : (⟨(14703 / 16384), (919 / 1024), (24561 / 16384), (12281 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5080 (h : ∀ c : ℂ, ‖c - (⟨(117617 / 131072), (98249 / 65536), (20624086856177974295 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((20624086856177974295 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(7351 / 8192), (58809 / 65536), (12281 / 8192), (49125 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(117617 / 131072), (98249 / 65536), (20624086856177974295 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5081 (h : ∀ c : ℂ, ‖c - (⟨(117619 / 131072), (98249 / 65536), (20624086856177974295 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((20624086856177974295 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(58809 / 65536), (29405 / 32768), (12281 / 8192), (49125 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(117619 / 131072), (98249 / 65536), (20624086856177974295 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5082 (h : ∀ c : ℂ, ‖c - (⟨(117617 / 131072), (98251 / 65536), (20624086856177974295 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((20624086856177974295 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(7351 / 8192), (58809 / 65536), (49125 / 32768), (24563 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(117617 / 131072), (98251 / 65536), (20624086856177974295 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5083 (h : ∀ c : ℂ, ‖c - (⟨(117619 / 131072), (196501 / 131072), (6521908912666391107 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(58809 / 65536), (29405 / 32768), (49125 / 32768), (98251 / 65536)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(117619 / 131072), (196501 / 131072), (6521908912666391107 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5084 (h : ∀ c : ℂ, ‖c - (⟨(117619 / 131072), (196503 / 131072), (6521908912666391107 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(58809 / 65536), (29405 / 32768), (98251 / 65536), (24563 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(117619 / 131072), (196503 / 131072), (6521908912666391107 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5085 (h : ∀ c : ℂ, ‖c - (⟨(117621 / 131072), (196497 / 131072), (6521908912666391107 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(29405 / 32768), (58811 / 65536), (12281 / 8192), (98249 / 65536)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(117621 / 131072), (196497 / 131072), (6521908912666391107 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5086 (h : ∀ c : ℂ, ‖c - (⟨(117621 / 131072), (196499 / 131072), (6521908912666391107 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(29405 / 32768), (58811 / 65536), (98249 / 65536), (49125 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(117621 / 131072), (196499 / 131072), (6521908912666391107 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5087 (h : ∀ c : ℂ, ‖c - (⟨(117623 / 131072), (196497 / 131072), (6521908912666391107 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(58811 / 65536), (14703 / 16384), (12281 / 8192), (98249 / 65536)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(117623 / 131072), (196497 / 131072), (6521908912666391107 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5088 (h : ∀ c : ℂ, ‖c - (⟨(117623 / 131072), (196499 / 131072), (6521908912666391107 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(58811 / 65536), (14703 / 16384), (98249 / 65536), (49125 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(117623 / 131072), (196499 / 131072), (6521908912666391107 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5089 (h : ∀ c : ℂ, ‖c - (⟨(117621 / 131072), (196501 / 131072), (6521908912666391107 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(29405 / 32768), (58811 / 65536), (49125 / 32768), (98251 / 65536)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(117621 / 131072), (196501 / 131072), (6521908912666391107 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5090 (h : ∀ c : ℂ, ‖c - (⟨(117621 / 131072), (196503 / 131072), (6521908912666391107 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(29405 / 32768), (58811 / 65536), (98251 / 65536), (24563 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(117621 / 131072), (196503 / 131072), (6521908912666391107 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5091 (h : ∀ c : ℂ, ‖c - (⟨(117623 / 131072), (196501 / 131072), (6521908912666391107 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(58811 / 65536), (14703 / 16384), (49125 / 32768), (98251 / 65536)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(117623 / 131072), (196501 / 131072), (6521908912666391107 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5092 (h : ∀ c : ℂ, ‖c - (⟨(117623 / 131072), (196503 / 131072), (6521908912666391107 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(58811 / 65536), (14703 / 16384), (98251 / 65536), (24563 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(117623 / 131072), (196503 / 131072), (6521908912666391107 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5093 (h : IntegerParameterRepelling ⟨897354125977, 1499221801758, 22010774⟩) : (⟨(7351 / 8192), (29405 / 32768), (24563 / 16384), (49127 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5094 (h : IntegerParameterRepelling ⟨897354125977, 1499252319336, 22010774⟩) : (⟨(7351 / 8192), (29405 / 32768), (49127 / 32768), (6141 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5095 (h : ∀ c : ℂ, ‖c - (⟨(117621 / 131072), (196505 / 131072), (6521908912666391107 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(29405 / 32768), (58811 / 65536), (24563 / 16384), (98253 / 65536)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(117621 / 131072), (196505 / 131072), (6521908912666391107 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5096 (h : ∀ c : ℂ, ‖c - (⟨(117621 / 131072), (196507 / 131072), (6521908912666391107 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(29405 / 32768), (58811 / 65536), (98253 / 65536), (49127 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(117621 / 131072), (196507 / 131072), (6521908912666391107 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5097 (h : ∀ c : ℂ, ‖c - (⟨(117623 / 131072), (196505 / 131072), (6521908912666391107 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(58811 / 65536), (14703 / 16384), (24563 / 16384), (98253 / 65536)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(117623 / 131072), (196505 / 131072), (6521908912666391107 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5098 (h : ∀ c : ℂ, ‖c - (⟨(117623 / 131072), (196507 / 131072), (6521908912666391107 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(58811 / 65536), (14703 / 16384), (98253 / 65536), (49127 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(117623 / 131072), (196507 / 131072), (6521908912666391107 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5099 (h : ∀ c : ℂ, ‖c - (⟨(117621 / 131072), (196509 / 131072), (6521908912666391107 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(29405 / 32768), (58811 / 65536), (49127 / 32768), (98255 / 65536)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(117621 / 131072), (196509 / 131072), (6521908912666391107 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5100 (h : ∀ c : ℂ, ‖c - (⟨(117621 / 131072), (196511 / 131072), (6521908912666391107 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(29405 / 32768), (58811 / 65536), (98255 / 65536), (6141 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(117621 / 131072), (196511 / 131072), (6521908912666391107 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5101 (h : ∀ c : ℂ, ‖c - (⟨(117623 / 131072), (196509 / 131072), (6521908912666391107 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(58811 / 65536), (14703 / 16384), (49127 / 32768), (98255 / 65536)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(117623 / 131072), (196509 / 131072), (6521908912666391107 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5102 (h : ∀ c : ℂ, ‖c - (⟨(117623 / 131072), (196511 / 131072), (6521908912666391107 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(58811 / 65536), (14703 / 16384), (98255 / 65536), (6141 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(117623 / 131072), (196511 / 131072), (6521908912666391107 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5103 (h : IntegerParameterRepelling ⟨897415161133, 1499160766602, 22010774⟩) : (⟨(14703 / 16384), (29407 / 32768), (12281 / 8192), (49125 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5104 (h : ∀ c : ℂ, ‖c - (⟨(117625 / 131072), (196501 / 131072), (6521908912666391107 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(14703 / 16384), (58813 / 65536), (49125 / 32768), (98251 / 65536)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(117625 / 131072), (196501 / 131072), (6521908912666391107 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5105 (h : ∀ c : ℂ, ‖c - (⟨(117625 / 131072), (196503 / 131072), (6521908912666391107 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(14703 / 16384), (58813 / 65536), (98251 / 65536), (24563 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(117625 / 131072), (196503 / 131072), (6521908912666391107 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5106 (h : IntegerParameterRepelling ⟨897422790527, 1499183654785, 11005389⟩) : (⟨(58813 / 65536), (29407 / 32768), (49125 / 32768), (98251 / 65536)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5107 (h : IntegerParameterRepelling ⟨897422790527, 1499198913574, 11005389⟩) : (⟨(58813 / 65536), (29407 / 32768), (98251 / 65536), (24563 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5108 (h : IntegerParameterRepelling ⟨897445678711, 1499160766602, 22010774⟩) : (⟨(29407 / 32768), (919 / 1024), (12281 / 8192), (49125 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5109 (h : IntegerParameterRepelling ⟨897445678711, 1499191284180, 22010774⟩) : (⟨(29407 / 32768), (919 / 1024), (49125 / 32768), (24563 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5110 (h : ∀ c : ℂ, ‖c - (⟨(117625 / 131072), (196505 / 131072), (6521908912666391107 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(14703 / 16384), (58813 / 65536), (24563 / 16384), (98253 / 65536)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(117625 / 131072), (196505 / 131072), (6521908912666391107 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5111 (h : ∀ c : ℂ, ‖c - (⟨(117625 / 131072), (196507 / 131072), (6521908912666391107 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(14703 / 16384), (58813 / 65536), (98253 / 65536), (49127 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(117625 / 131072), (196507 / 131072), (6521908912666391107 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5112 (h : ∀ c : ℂ, ‖c - (⟨(235253 / 262144), (196505 / 131072), (2578010857022246787 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((2578010857022246787 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(58813 / 65536), (117627 / 131072), (24563 / 16384), (98253 / 65536)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(235253 / 262144), (196505 / 131072), (2578010857022246787 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5113 (h : ∀ c : ℂ, ‖c - (⟨(235255 / 262144), (196505 / 131072), (2578010857022246787 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((2578010857022246787 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(117627 / 131072), (29407 / 32768), (24563 / 16384), (98253 / 65536)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(235255 / 262144), (196505 / 131072), (2578010857022246787 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5114 (h : ∀ c : ℂ, ‖c - (⟨(117627 / 131072), (196507 / 131072), (6521908912666391107 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(58813 / 65536), (29407 / 32768), (98253 / 65536), (49127 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(117627 / 131072), (196507 / 131072), (6521908912666391107 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5115 (h : ∀ c : ℂ, ‖c - (⟨(117625 / 131072), (196509 / 131072), (6521908912666391107 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(14703 / 16384), (58813 / 65536), (49127 / 32768), (98255 / 65536)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(117625 / 131072), (196509 / 131072), (6521908912666391107 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5116 (h : ∀ c : ℂ, ‖c - (⟨(117625 / 131072), (196511 / 131072), (6521908912666391107 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(14703 / 16384), (58813 / 65536), (98255 / 65536), (6141 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(117625 / 131072), (196511 / 131072), (6521908912666391107 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5117 (h : ∀ c : ℂ, ‖c - (⟨(117627 / 131072), (196509 / 131072), (6521908912666391107 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(58813 / 65536), (29407 / 32768), (49127 / 32768), (98255 / 65536)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(117627 / 131072), (196509 / 131072), (6521908912666391107 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5118 (h : ∀ c : ℂ, ‖c - (⟨(117627 / 131072), (196511 / 131072), (6521908912666391107 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(58813 / 65536), (29407 / 32768), (98255 / 65536), (6141 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(117627 / 131072), (196511 / 131072), (6521908912666391107 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5119 (h : IntegerParameterRepelling ⟨897438049316, 1499214172363, 11005389⟩) : (⟨(29407 / 32768), (58815 / 65536), (24563 / 16384), (98253 / 65536)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

end Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalParameterCover
