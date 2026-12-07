import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalParameterCover

open Submission.Obl.relative_characteristic_wake Submission.Obl.localized_attachment_neutral_data
open Complex Set Filter Topology Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalParameterCover

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalBox5504 (h : ∀ c : ℂ, ‖c - (⟨(61655 / 65536), (53411 / 32768), (41248173712355948589 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((41248173712355948589 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(30827 / 32768), (7707 / 8192), (26705 / 16384), (13353 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(61655 / 65536), (53411 / 32768), (41248173712355948589 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5505 (h : ∀ c : ℂ, ‖c - (⟨(30825 / 32768), (53413 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(3853 / 4096), (15413 / 16384), (13353 / 8192), (26707 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(30825 / 32768), (53413 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5506 (h : ∀ c : ℂ, ‖c - (⟨(30825 / 32768), (53415 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(3853 / 4096), (15413 / 16384), (26707 / 16384), (6677 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(30825 / 32768), (53415 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5507 (h : ∀ c : ℂ, ‖c - (⟨(30827 / 32768), (53413 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(15413 / 16384), (7707 / 8192), (13353 / 8192), (26707 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(30827 / 32768), (53413 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5508 (h : ∀ c : ℂ, ‖c - (⟨(30827 / 32768), (53415 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(15413 / 16384), (7707 / 8192), (26707 / 16384), (6677 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(30827 / 32768), (53415 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5509 (h : IntegerParameterRepelling ⟨940826416016, 1629913330078, 44021544⟩) : (⟨(7707 / 8192), (15415 / 16384), (1669 / 1024), (26705 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5510 (h : ∀ c : ℂ, ‖c - (⟨(61657 / 65536), (53411 / 32768), (41248173712355948589 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((41248173712355948589 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(7707 / 8192), (30829 / 32768), (26705 / 16384), (13353 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(61657 / 65536), (53411 / 32768), (41248173712355948589 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5511 (h : ∀ c : ℂ, ‖c - (⟨(61659 / 65536), (53411 / 32768), (41248173712355948589 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((41248173712355948589 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(30829 / 32768), (15415 / 16384), (26705 / 16384), (13353 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(61659 / 65536), (53411 / 32768), (41248173712355948589 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5512 (h : IntegerParameterRepelling ⟨940887451172, 1629913330078, 44021544⟩) : (⟨(15415 / 16384), (1927 / 2048), (1669 / 1024), (26705 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5513 (h : ∀ c : ℂ, ‖c - (⟨(61661 / 65536), (106821 / 65536), (13043817825332782213 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(15415 / 16384), (30831 / 32768), (26705 / 16384), (53411 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(61661 / 65536), (106821 / 65536), (13043817825332782213 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5514 (h : ∀ c : ℂ, ‖c - (⟨(61661 / 65536), (106823 / 65536), (13043817825332782213 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(15415 / 16384), (30831 / 32768), (53411 / 32768), (13353 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(61661 / 65536), (106823 / 65536), (13043817825332782213 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5515 (h : ∀ c : ℂ, ‖c - (⟨(61663 / 65536), (106821 / 65536), (13043817825332782213 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(30831 / 32768), (1927 / 2048), (26705 / 16384), (53411 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(61663 / 65536), (106821 / 65536), (13043817825332782213 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5516 (h : ∀ c : ℂ, ‖c - (⟨(61663 / 65536), (106823 / 65536), (13043817825332782213 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(30831 / 32768), (1927 / 2048), (53411 / 32768), (13353 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(61663 / 65536), (106823 / 65536), (13043817825332782213 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5517 (h : ∀ c : ℂ, ‖c - (⟨(61657 / 65536), (53413 / 32768), (41248173712355948589 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((41248173712355948589 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(7707 / 8192), (30829 / 32768), (13353 / 8192), (26707 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(61657 / 65536), (53413 / 32768), (41248173712355948589 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5518 (h : ∀ c : ℂ, ‖c - (⟨(61659 / 65536), (53413 / 32768), (41248173712355948589 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((41248173712355948589 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(30829 / 32768), (15415 / 16384), (13353 / 8192), (26707 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(61659 / 65536), (53413 / 32768), (41248173712355948589 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5519 (h : ∀ c : ℂ, ‖c - (⟨(61657 / 65536), (53415 / 32768), (41248173712355948589 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((41248173712355948589 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(7707 / 8192), (30829 / 32768), (26707 / 16384), (6677 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(61657 / 65536), (53415 / 32768), (41248173712355948589 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5520 (h : ∀ c : ℂ, ‖c - (⟨(61659 / 65536), (53415 / 32768), (41248173712355948589 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((41248173712355948589 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(30829 / 32768), (15415 / 16384), (26707 / 16384), (6677 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(61659 / 65536), (53415 / 32768), (41248173712355948589 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5521 (h : ∀ c : ℂ, ‖c - (⟨(61661 / 65536), (106825 / 65536), (13043817825332782213 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(15415 / 16384), (30831 / 32768), (13353 / 8192), (53413 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(61661 / 65536), (106825 / 65536), (13043817825332782213 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5522 (h : ∀ c : ℂ, ‖c - (⟨(61661 / 65536), (106827 / 65536), (13043817825332782213 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(15415 / 16384), (30831 / 32768), (53413 / 32768), (26707 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(61661 / 65536), (106827 / 65536), (13043817825332782213 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5523 (h : ∀ c : ℂ, ‖c - (⟨(61663 / 65536), (106825 / 65536), (13043817825332782213 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(30831 / 32768), (1927 / 2048), (13353 / 8192), (53413 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(61663 / 65536), (106825 / 65536), (13043817825332782213 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5524 (h : ∀ c : ℂ, ‖c - (⟨(61663 / 65536), (106827 / 65536), (13043817825332782213 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(30831 / 32768), (1927 / 2048), (53413 / 32768), (26707 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(61663 / 65536), (106827 / 65536), (13043817825332782213 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5525 (h : ∀ c : ℂ, ‖c - (⟨(61661 / 65536), (106829 / 65536), (13043817825332782213 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(15415 / 16384), (30831 / 32768), (26707 / 16384), (53415 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(61661 / 65536), (106829 / 65536), (13043817825332782213 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5526 (h : ∀ c : ℂ, ‖c - (⟨(61661 / 65536), (106831 / 65536), (13043817825332782213 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(15415 / 16384), (30831 / 32768), (53415 / 32768), (6677 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(61661 / 65536), (106831 / 65536), (13043817825332782213 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5527 (h : ∀ c : ℂ, ‖c - (⟨(61663 / 65536), (106829 / 65536), (13043817825332782213 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(30831 / 32768), (1927 / 2048), (26707 / 16384), (53415 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(61663 / 65536), (106829 / 65536), (13043817825332782213 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5528 (h : ∀ c : ℂ, ‖c - (⟨(61663 / 65536), (106831 / 65536), (13043817825332782213 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(30831 / 32768), (1927 / 2048), (53415 / 32768), (6677 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(61663 / 65536), (106831 / 65536), (13043817825332782213 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5529 (h : ∀ c : ℂ, ‖c - (⟨(30825 / 32768), (26709 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(3853 / 4096), (15413 / 16384), (6677 / 4096), (13355 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(30825 / 32768), (26709 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5530 (h : ∀ c : ℂ, ‖c - (⟨(30827 / 32768), (26709 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(15413 / 16384), (7707 / 8192), (6677 / 4096), (13355 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(30827 / 32768), (26709 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5531 (h : ∀ c : ℂ, ‖c - (⟨(15413 / 16384), (26711 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(3853 / 4096), (7707 / 8192), (13355 / 8192), (3339 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(15413 / 16384), (26711 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5532 (h : ∀ c : ℂ, ‖c - (⟨(30829 / 32768), (53417 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(7707 / 8192), (15415 / 16384), (6677 / 4096), (26709 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(30829 / 32768), (53417 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5533 (h : ∀ c : ℂ, ‖c - (⟨(30829 / 32768), (53419 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(7707 / 8192), (15415 / 16384), (26709 / 16384), (13355 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(30829 / 32768), (53419 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5534 (h : IntegerParameterRepelling ⟨940887451172, 1630157470703, 44021544⟩) : (⟨(15415 / 16384), (1927 / 2048), (6677 / 4096), (26709 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5535 (h : IntegerParameterRepelling ⟨940887451172, 1630218505859, 44021544⟩) : (⟨(15415 / 16384), (1927 / 2048), (26709 / 16384), (13355 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5536 (h : IntegerParameterRepelling ⟨940856933594, 1630310058594, 88043084⟩) : (⟨(7707 / 8192), (1927 / 2048), (13355 / 8192), (3339 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5537 (h : ∀ c : ℂ, ‖c - (⟨(15409 / 16384), (13357 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(963 / 1024), (7705 / 8192), (3339 / 2048), (6679 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(15409 / 16384), (13357 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5538 (h : ∀ c : ℂ, ‖c - (⟨(15411 / 16384), (13357 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(7705 / 8192), (3853 / 4096), (3339 / 2048), (6679 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(15411 / 16384), (13357 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5539 (h : ∀ c : ℂ, ‖c - (⟨(7705 / 8192), (13359 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(963 / 1024), (3853 / 4096), (6679 / 4096), (835 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7705 / 8192), (13359 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5540 (h : IntegerParameterRepelling ⟨940795898438, 1630493164062, 176086165⟩) : (⟨(3853 / 4096), (1927 / 2048), (3339 / 2048), (6679 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5541 (h : IntegerParameterRepelling ⟨940795898438, 1630737304688, 176086165⟩) : (⟨(3853 / 4096), (1927 / 2048), (6679 / 4096), (835 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5542 (h : IntegerParameterRepelling ⟨940948486328, 1629913330078, 44021544⟩) : (⟨(1927 / 2048), (15417 / 16384), (1669 / 1024), (26705 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5543 (h : IntegerParameterRepelling ⟨940948486328, 1629974365234, 44021544⟩) : (⟨(1927 / 2048), (15417 / 16384), (26705 / 16384), (13353 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5544 (h : IntegerParameterRepelling ⟨941009521484, 1629913330078, 44021544⟩) : (⟨(15417 / 16384), (7709 / 8192), (1669 / 1024), (26705 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5545 (h : IntegerParameterRepelling ⟨941009521484, 1629974365234, 44021544⟩) : (⟨(15417 / 16384), (7709 / 8192), (26705 / 16384), (13353 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5546 (h : ∀ c : ℂ, ‖c - (⟨(61665 / 65536), (106825 / 65536), (13043817825332782213 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(1927 / 2048), (30833 / 32768), (13353 / 8192), (53413 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(61665 / 65536), (106825 / 65536), (13043817825332782213 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5547 (h : ∀ c : ℂ, ‖c - (⟨(61665 / 65536), (106827 / 65536), (13043817825332782213 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(1927 / 2048), (30833 / 32768), (53413 / 32768), (26707 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(61665 / 65536), (106827 / 65536), (13043817825332782213 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5548 (h : IntegerParameterRepelling ⟨940963745117, 1630020141602, 22010774⟩) : (⟨(30833 / 32768), (15417 / 16384), (13353 / 8192), (53413 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5549 (h : ∀ c : ℂ, ‖c - (⟨(123333 / 131072), (106827 / 65536), (20624086856177974295 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((20624086856177974295 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(30833 / 32768), (61667 / 65536), (53413 / 32768), (26707 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(123333 / 131072), (106827 / 65536), (20624086856177974295 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5550 (h : ∀ c : ℂ, ‖c - (⟨(123335 / 131072), (213653 / 131072), (6521908912666391107 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(61667 / 65536), (15417 / 16384), (53413 / 32768), (106827 / 65536)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(123335 / 131072), (213653 / 131072), (6521908912666391107 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5551 (h : ∀ c : ℂ, ‖c - (⟨(123335 / 131072), (213655 / 131072), (6521908912666391107 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(61667 / 65536), (15417 / 16384), (106827 / 65536), (26707 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(123335 / 131072), (213655 / 131072), (6521908912666391107 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5552 (h : ∀ c : ℂ, ‖c - (⟨(61665 / 65536), (106829 / 65536), (13043817825332782213 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(1927 / 2048), (30833 / 32768), (26707 / 16384), (53415 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(61665 / 65536), (106829 / 65536), (13043817825332782213 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5553 (h : ∀ c : ℂ, ‖c - (⟨(61665 / 65536), (106831 / 65536), (13043817825332782213 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(1927 / 2048), (30833 / 32768), (53415 / 32768), (6677 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(61665 / 65536), (106831 / 65536), (13043817825332782213 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5554 (h : ∀ c : ℂ, ‖c - (⟨(123333 / 131072), (106829 / 65536), (20624086856177974295 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((20624086856177974295 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(30833 / 32768), (61667 / 65536), (26707 / 16384), (53415 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(123333 / 131072), (106829 / 65536), (20624086856177974295 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5555 (h : ∀ c : ℂ, ‖c - (⟨(123335 / 131072), (106829 / 65536), (20624086856177974295 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((20624086856177974295 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(61667 / 65536), (15417 / 16384), (26707 / 16384), (53415 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(123335 / 131072), (106829 / 65536), (20624086856177974295 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5556 (h : ∀ c : ℂ, ‖c - (⟨(123333 / 131072), (106831 / 65536), (20624086856177974295 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((20624086856177974295 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(30833 / 32768), (61667 / 65536), (53415 / 32768), (6677 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(123333 / 131072), (106831 / 65536), (20624086856177974295 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5557 (h : ∀ c : ℂ, ‖c - (⟨(123335 / 131072), (106831 / 65536), (20624086856177974295 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((20624086856177974295 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(61667 / 65536), (15417 / 16384), (53415 / 32768), (6677 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(123335 / 131072), (106831 / 65536), (20624086856177974295 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5558 (h : IntegerParameterRepelling ⟨940994262695, 1630020141602, 22010774⟩) : (⟨(15417 / 16384), (30835 / 32768), (13353 / 8192), (53413 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5559 (h : ∀ c : ℂ, ‖c - (⟨(123337 / 131072), (213653 / 131072), (6521908912666391107 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(15417 / 16384), (61669 / 65536), (53413 / 32768), (106827 / 65536)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(123337 / 131072), (213653 / 131072), (6521908912666391107 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5560 (h : ∀ c : ℂ, ‖c - (⟨(123337 / 131072), (213655 / 131072), (6521908912666391107 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(15417 / 16384), (61669 / 65536), (106827 / 65536), (26707 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(123337 / 131072), (213655 / 131072), (6521908912666391107 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5561 (h : ∀ c : ℂ, ‖c - (⟨(123339 / 131072), (213653 / 131072), (6521908912666391107 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(61669 / 65536), (30835 / 32768), (53413 / 32768), (106827 / 65536)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(123339 / 131072), (213653 / 131072), (6521908912666391107 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5562 (h : ∀ c : ℂ, ‖c - (⟨(123339 / 131072), (213655 / 131072), (6521908912666391107 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(61669 / 65536), (30835 / 32768), (106827 / 65536), (26707 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(123339 / 131072), (213655 / 131072), (6521908912666391107 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5563 (h : IntegerParameterRepelling ⟨941024780273, 1630020141602, 22010774⟩) : (⟨(30835 / 32768), (7709 / 8192), (13353 / 8192), (53413 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5564 (h : IntegerParameterRepelling ⟨941024780273, 1630050659180, 22010774⟩) : (⟨(30835 / 32768), (7709 / 8192), (53413 / 32768), (26707 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5565 (h : ∀ c : ℂ, ‖c - (⟨(123337 / 131072), (213657 / 131072), (6521908912666391107 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(15417 / 16384), (61669 / 65536), (26707 / 16384), (106829 / 65536)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(123337 / 131072), (213657 / 131072), (6521908912666391107 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5566 (h : ∀ c : ℂ, ‖c - (⟨(123337 / 131072), (213659 / 131072), (6521908912666391107 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(15417 / 16384), (61669 / 65536), (106829 / 65536), (53415 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(123337 / 131072), (213659 / 131072), (6521908912666391107 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5567 (h : ∀ c : ℂ, ‖c - (⟨(123339 / 131072), (213657 / 131072), (6521908912666391107 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(61669 / 65536), (30835 / 32768), (26707 / 16384), (106829 / 65536)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(123339 / 131072), (213657 / 131072), (6521908912666391107 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5568 (h : ∀ c : ℂ, ‖c - (⟨(123339 / 131072), (213659 / 131072), (6521908912666391107 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(61669 / 65536), (30835 / 32768), (106829 / 65536), (53415 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(123339 / 131072), (213659 / 131072), (6521908912666391107 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5569 (h : ∀ c : ℂ, ‖c - (⟨(123337 / 131072), (213661 / 131072), (6521908912666391107 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(15417 / 16384), (61669 / 65536), (53415 / 32768), (106831 / 65536)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(123337 / 131072), (213661 / 131072), (6521908912666391107 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5570 (h : ∀ c : ℂ, ‖c - (⟨(123337 / 131072), (213663 / 131072), (6521908912666391107 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(15417 / 16384), (61669 / 65536), (106831 / 65536), (6677 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(123337 / 131072), (213663 / 131072), (6521908912666391107 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5571 (h : ∀ c : ℂ, ‖c - (⟨(123339 / 131072), (213661 / 131072), (6521908912666391107 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(61669 / 65536), (30835 / 32768), (53415 / 32768), (106831 / 65536)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(123339 / 131072), (213661 / 131072), (6521908912666391107 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5572 (h : ∀ c : ℂ, ‖c - (⟨(123339 / 131072), (213663 / 131072), (6521908912666391107 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(61669 / 65536), (30835 / 32768), (106831 / 65536), (6677 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(123339 / 131072), (213663 / 131072), (6521908912666391107 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5573 (h : ∀ c : ℂ, ‖c - (⟨(123341 / 131072), (213657 / 131072), (6521908912666391107 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(30835 / 32768), (61671 / 65536), (26707 / 16384), (106829 / 65536)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(123341 / 131072), (213657 / 131072), (6521908912666391107 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5574 (h : ∀ c : ℂ, ‖c - (⟨(123341 / 131072), (213659 / 131072), (6521908912666391107 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(30835 / 32768), (61671 / 65536), (106829 / 65536), (53415 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(123341 / 131072), (213659 / 131072), (6521908912666391107 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5575 (h : ∀ c : ℂ, ‖c - (⟨(123343 / 131072), (213657 / 131072), (6521908912666391107 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(61671 / 65536), (7709 / 8192), (26707 / 16384), (106829 / 65536)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(123343 / 131072), (213657 / 131072), (6521908912666391107 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5576 (h : ∀ c : ℂ, ‖c - (⟨(123343 / 131072), (213659 / 131072), (6521908912666391107 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(61671 / 65536), (7709 / 8192), (106829 / 65536), (53415 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(123343 / 131072), (213659 / 131072), (6521908912666391107 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5577 (h : ∀ c : ℂ, ‖c - (⟨(123341 / 131072), (213661 / 131072), (6521908912666391107 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(30835 / 32768), (61671 / 65536), (53415 / 32768), (106831 / 65536)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(123341 / 131072), (213661 / 131072), (6521908912666391107 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5578 (h : ∀ c : ℂ, ‖c - (⟨(123341 / 131072), (213663 / 131072), (6521908912666391107 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(30835 / 32768), (61671 / 65536), (106831 / 65536), (6677 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(123341 / 131072), (213663 / 131072), (6521908912666391107 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5579 (h : ∀ c : ℂ, ‖c - (⟨(123343 / 131072), (213661 / 131072), (6521908912666391107 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(61671 / 65536), (7709 / 8192), (53415 / 32768), (106831 / 65536)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(123343 / 131072), (213661 / 131072), (6521908912666391107 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5580 (h : ∀ c : ℂ, ‖c - (⟨(123343 / 131072), (213663 / 131072), (6521908912666391107 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(61671 / 65536), (7709 / 8192), (106831 / 65536), (6677 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(123343 / 131072), (213663 / 131072), (6521908912666391107 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5581 (h : IntegerParameterRepelling ⟨941101074219, 1629943847656, 88043084⟩) : (⟨(7709 / 8192), (3855 / 4096), (1669 / 1024), (13353 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5582 (h : IntegerParameterRepelling ⟨941070556641, 1630035400391, 44021544⟩) : (⟨(7709 / 8192), (15419 / 16384), (13353 / 8192), (26707 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5583 (h : ∀ c : ℂ, ‖c - (⟨(123345 / 131072), (213657 / 131072), (6521908912666391107 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(7709 / 8192), (61673 / 65536), (26707 / 16384), (106829 / 65536)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(123345 / 131072), (213657 / 131072), (6521908912666391107 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5584 (h : ∀ c : ℂ, ‖c - (⟨(123345 / 131072), (213659 / 131072), (6521908912666391107 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(7709 / 8192), (61673 / 65536), (106829 / 65536), (53415 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(123345 / 131072), (213659 / 131072), (6521908912666391107 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5585 (h : ∀ c : ℂ, ‖c - (⟨(123347 / 131072), (213657 / 131072), (6521908912666391107 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(61673 / 65536), (30837 / 32768), (26707 / 16384), (106829 / 65536)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(123347 / 131072), (213657 / 131072), (6521908912666391107 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5586 (h : ∀ c : ℂ, ‖c - (⟨(123347 / 131072), (213659 / 131072), (6521908912666391107 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(61673 / 65536), (30837 / 32768), (106829 / 65536), (53415 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(123347 / 131072), (213659 / 131072), (6521908912666391107 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5587 (h : ∀ c : ℂ, ‖c - (⟨(123345 / 131072), (213661 / 131072), (6521908912666391107 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(7709 / 8192), (61673 / 65536), (53415 / 32768), (106831 / 65536)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(123345 / 131072), (213661 / 131072), (6521908912666391107 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5588 (h : ∀ c : ℂ, ‖c - (⟨(123345 / 131072), (213663 / 131072), (6521908912666391107 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(7709 / 8192), (61673 / 65536), (106831 / 65536), (6677 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(123345 / 131072), (213663 / 131072), (6521908912666391107 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5589 (h : ∀ c : ℂ, ‖c - (⟨(123347 / 131072), (213661 / 131072), (6521908912666391107 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(61673 / 65536), (30837 / 32768), (53415 / 32768), (106831 / 65536)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(123347 / 131072), (213661 / 131072), (6521908912666391107 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5590 (h : ∀ c : ℂ, ‖c - (⟨(246693 / 262144), (213663 / 131072), (2578010857022246787 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((2578010857022246787 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(61673 / 65536), (123347 / 131072), (106831 / 65536), (6677 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(246693 / 262144), (213663 / 131072), (2578010857022246787 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5591 (h : ∀ c : ℂ, ‖c - (⟨(246695 / 262144), (213663 / 131072), (2578010857022246787 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((2578010857022246787 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(123347 / 131072), (30837 / 32768), (106831 / 65536), (6677 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(246695 / 262144), (213663 / 131072), (2578010857022246787 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5592 (h : IntegerParameterRepelling ⟨941085815430, 1630081176758, 22010774⟩) : (⟨(30837 / 32768), (15419 / 16384), (26707 / 16384), (53415 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5593 (h : IntegerParameterRepelling ⟨941078186035, 1630104064941, 11005389⟩) : (⟨(30837 / 32768), (61675 / 65536), (53415 / 32768), (106831 / 65536)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5594 (h : ∀ c : ℂ, ‖c - (⟨(246697 / 262144), (213663 / 131072), (2578010857022246787 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((2578010857022246787 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(30837 / 32768), (123349 / 131072), (106831 / 65536), (6677 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(246697 / 262144), (213663 / 131072), (2578010857022246787 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5595 (h : ∀ c : ℂ, ‖c - (⟨(246699 / 262144), (213663 / 131072), (2578010857022246787 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((2578010857022246787 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(123349 / 131072), (61675 / 65536), (106831 / 65536), (6677 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(246699 / 262144), (213663 / 131072), (2578010857022246787 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5596 (h : IntegerParameterRepelling ⟨941093444824, 1630104064941, 11005389⟩) : (⟨(61675 / 65536), (15419 / 16384), (53415 / 32768), (106831 / 65536)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5597 (h : IntegerParameterNotCommon ⟨941203966877, 1630213090916, 1000000100⟩) : (⟨(61675 / 65536), (123351 / 131072), (106831 / 65536), (6677 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.notCommon (by decide +kernel) h

theorem globalBox5598 (h : IntegerParameterNotCommon ⟨941203966877, 1630213090916, 1000000100⟩) : (⟨(123351 / 131072), (15419 / 16384), (106831 / 65536), (6677 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.notCommon (by decide +kernel) h

theorem globalBox5599 (h : IntegerParameterNotCommon ⟨941203966877, 1630213090916, 1000000100⟩) : (⟨(15419 / 16384), (3855 / 4096), (13353 / 8192), (6677 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.notCommon (by decide +kernel) h

theorem globalBox5600 (h : IntegerParameterNotCommon ⟨941203966877, 1630213090916, 1000000100⟩) : (⟨(1927 / 2048), (3855 / 4096), (6677 / 4096), (3339 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.notCommon (by decide +kernel) h

theorem globalBox5601 (h : IntegerParameterNotCommon ⟨941203966877, 1630213090916, 1000000100⟩) : (⟨(3855 / 4096), (241 / 256), (1669 / 1024), (3339 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.notCommon (by decide +kernel) h

theorem globalBox5602 (h : IntegerParameterNotCommon ⟨941203966877, 1630213090916, 1000000100⟩) : (⟨(1927 / 2048), (241 / 256), (3339 / 2048), (835 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.notCommon (by decide +kernel) h

theorem globalBox5603 (h : ∀ c : ℂ, ‖c - (⟨(7697 / 8192), (6681 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(481 / 512), (3849 / 4096), (835 / 512), (3341 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7697 / 8192), (6681 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5604 (h : ∀ c : ℂ, ‖c - (⟨(7699 / 8192), (13361 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(3849 / 4096), (1925 / 2048), (835 / 512), (6681 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7699 / 8192), (13361 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5605 (h : ∀ c : ℂ, ‖c - (⟨(7699 / 8192), (13363 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(3849 / 4096), (1925 / 2048), (6681 / 4096), (3341 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7699 / 8192), (13363 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5606 (h : ∀ c : ℂ, ‖c - (⟨(3849 / 4096), (6683 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(481 / 512), (1925 / 2048), (3341 / 2048), (1671 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(3849 / 4096), (6683 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5607 (h : IntegerParameterRepelling ⟨940185546875, 1631103515625, 352172326⟩) : (⟨(1925 / 2048), (963 / 1024), (835 / 512), (3341 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5608 (h : IntegerParameterRepelling ⟨940185546875, 1631591796875, 352172326⟩) : (⟨(1925 / 2048), (963 / 1024), (3341 / 2048), (1671 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5609 (h : IntegerParameterRepelling ⟨939941406250, 1632324218750, 704344649⟩) : (⟨(481 / 512), (963 / 1024), (1671 / 1024), (209 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5610 (h : IntegerParameterRepelling ⟨940673828125, 1631103515625, 352172326⟩) : (⟨(963 / 1024), (1927 / 2048), (835 / 512), (3341 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5611 (h : IntegerParameterRepelling ⟨940673828125, 1631591796875, 352172326⟩) : (⟨(963 / 1024), (1927 / 2048), (3341 / 2048), (1671 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5612 (h : IntegerParameterRepelling ⟨941162109375, 1631103515625, 352172326⟩) : (⟨(1927 / 2048), (241 / 256), (835 / 512), (3341 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5613 (h : IntegerParameterRepelling ⟨941162109375, 1631591796875, 352172326⟩) : (⟨(1927 / 2048), (241 / 256), (3341 / 2048), (1671 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5614 (h : IntegerParameterRepelling ⟨940917968750, 1632324218750, 704344649⟩) : (⟨(963 / 1024), (241 / 256), (1671 / 1024), (209 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5615 (h : IntegerParameterRepelling ⟨943359375000, 1626953125000, 2817378585⟩) : (⟨(241 / 256), (121 / 128), (13 / 8), (417 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5616 (h : IntegerParameterRepelling ⟨941894531250, 1629394531250, 704344649⟩) : (⟨(241 / 256), (965 / 1024), (417 / 256), (1669 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5617 (h : IntegerParameterNotCommon ⟨941203966877, 1630213090916, 1000000100⟩) : (⟨(241 / 256), (1929 / 2048), (1669 / 1024), (835 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.notCommon (by decide +kernel) h

theorem globalBox5618 (h : IntegerParameterRepelling ⟨942138671875, 1630126953125, 352172326⟩) : (⟨(1929 / 2048), (965 / 1024), (1669 / 1024), (3339 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5619 (h : IntegerParameterRepelling ⟨942138671875, 1630615234375, 352172326⟩) : (⟨(1929 / 2048), (965 / 1024), (3339 / 2048), (835 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5620 (h : IntegerParameterRepelling ⟨942871093750, 1629394531250, 704344649⟩) : (⟨(965 / 1024), (483 / 512), (417 / 256), (1669 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5621 (h : IntegerParameterRepelling ⟨942871093750, 1630371093750, 704344649⟩) : (⟨(965 / 1024), (483 / 512), (1669 / 1024), (835 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5622 (h : IntegerParameterRepelling ⟨941650390625, 1631103515625, 352172326⟩) : (⟨(241 / 256), (1929 / 2048), (835 / 512), (3341 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5623 (h : IntegerParameterRepelling ⟨941650390625, 1631591796875, 352172326⟩) : (⟨(241 / 256), (1929 / 2048), (3341 / 2048), (1671 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5624 (h : IntegerParameterRepelling ⟨942138671875, 1631103515625, 352172326⟩) : (⟨(1929 / 2048), (965 / 1024), (835 / 512), (3341 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5625 (h : IntegerParameterRepelling ⟨942138671875, 1631591796875, 352172326⟩) : (⟨(1929 / 2048), (965 / 1024), (3341 / 2048), (1671 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5626 (h : IntegerParameterRepelling ⟨941894531250, 1632324218750, 704344649⟩) : (⟨(241 / 256), (965 / 1024), (1671 / 1024), (209 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5627 (h : IntegerParameterRepelling ⟨942871093750, 1631347656250, 704344649⟩) : (⟨(965 / 1024), (483 / 512), (835 / 512), (1671 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5628 (h : IntegerParameterRepelling ⟨942871093750, 1632324218750, 704344649⟩) : (⟨(965 / 1024), (483 / 512), (1671 / 1024), (209 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5629 (h : IntegerParameterRepelling ⟨944335937500, 1629882812500, 1408689294⟩) : (⟨(483 / 512), (121 / 128), (417 / 256), (835 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5630 (h : IntegerParameterRepelling ⟨944335937500, 1631835937500, 1408689294⟩) : (⟨(483 / 512), (121 / 128), (835 / 512), (209 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5631 (h : ∀ c : ℂ, ‖c - (⟨(1921 / 2048), (1673 / 1024), (659970779397695177407 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((659970779397695177407 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(15 / 16), (961 / 1024), (209 / 128), (837 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1921 / 2048), (1673 / 1024), (659970779397695177407 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

end Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalParameterCover
