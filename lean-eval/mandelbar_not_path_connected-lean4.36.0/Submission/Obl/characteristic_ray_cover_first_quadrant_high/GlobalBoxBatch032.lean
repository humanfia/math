import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalParameterCover

open Submission.Obl.relative_characteristic_wake Submission.Obl.localized_attachment_neutral_data
open Complex Set Filter Topology Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalParameterCover

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalBox4096 (h : IntegerParameterRepelling ⟨452789306641, 1150115966797, 44021544⟩) : (⟨(3709 / 8192), (7419 / 16384), (18843 / 16384), (4711 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4097 (h : IntegerParameterRepelling ⟨452850341797, 1150054931641, 44021544⟩) : (⟨(7419 / 16384), (1855 / 4096), (9421 / 8192), (18843 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4098 (h : IntegerParameterRepelling ⟨452850341797, 1150115966797, 44021544⟩) : (⟨(7419 / 16384), (1855 / 4096), (18843 / 16384), (4711 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4099 (h : IntegerParameterRepelling ⟨452697753906, 1150207519531, 88043084⟩) : (⟨(927 / 2048), (3709 / 8192), (4711 / 4096), (9423 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4100 (h : IntegerParameterRepelling ⟨452697753906, 1150329589844, 88043084⟩) : (⟨(927 / 2048), (3709 / 8192), (9423 / 8192), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4101 (h : IntegerParameterRepelling ⟨452789306641, 1150177001953, 44021544⟩) : (⟨(3709 / 8192), (7419 / 16384), (4711 / 4096), (18845 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4102 (h : IntegerParameterRepelling ⟨452789306641, 1150238037109, 44021544⟩) : (⟨(3709 / 8192), (7419 / 16384), (18845 / 16384), (9423 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4103 (h : IntegerParameterRepelling ⟨452850341797, 1150177001953, 44021544⟩) : (⟨(7419 / 16384), (1855 / 4096), (4711 / 4096), (18845 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4104 (h : IntegerParameterRepelling ⟨452835083008, 1150222778320, 22010774⟩) : (⟨(7419 / 16384), (14839 / 32768), (18845 / 16384), (37691 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4105 (h : IntegerParameterRepelling ⟨452835083008, 1150253295898, 22010774⟩) : (⟨(7419 / 16384), (14839 / 32768), (37691 / 32768), (9423 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4106 (h : ∀ c : ℂ, ‖c - (⟨(29679 / 65536), (75381 / 65536), (13043817825332782213 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(14839 / 32768), (1855 / 4096), (18845 / 16384), (37691 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29679 / 65536), (75381 / 65536), (13043817825332782213 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4107 (h : IntegerParameterRepelling ⟨452865600586, 1150253295898, 22010774⟩) : (⟨(14839 / 32768), (1855 / 4096), (37691 / 32768), (9423 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4108 (h : IntegerParameterRepelling ⟨452789306641, 1150299072266, 44021544⟩) : (⟨(3709 / 8192), (7419 / 16384), (9423 / 8192), (18847 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4109 (h : IntegerParameterRepelling ⟨452789306641, 1150360107422, 44021544⟩) : (⟨(3709 / 8192), (7419 / 16384), (18847 / 16384), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4110 (h : IntegerParameterRepelling ⟨452835083008, 1150283813477, 22010774⟩) : (⟨(7419 / 16384), (14839 / 32768), (9423 / 8192), (37693 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4111 (h : IntegerParameterRepelling ⟨452835083008, 1150314331055, 22010774⟩) : (⟨(7419 / 16384), (14839 / 32768), (37693 / 32768), (18847 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4112 (h : IntegerParameterRepelling ⟨452865600586, 1150283813477, 22010774⟩) : (⟨(14839 / 32768), (1855 / 4096), (9423 / 8192), (37693 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4113 (h : IntegerParameterRepelling ⟨452865600586, 1150314331055, 22010774⟩) : (⟨(14839 / 32768), (1855 / 4096), (37693 / 32768), (18847 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4114 (h : IntegerParameterRepelling ⟨452835083008, 1150344848633, 22010774⟩) : (⟨(7419 / 16384), (14839 / 32768), (18847 / 16384), (37695 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4115 (h : IntegerParameterRepelling ⟨452835083008, 1150375366211, 22010774⟩) : (⟨(7419 / 16384), (14839 / 32768), (37695 / 32768), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4116 (h : ∀ c : ℂ, ‖c - (⟨(59357 / 131072), (150777 / 131072), (6521908912666391107 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(14839 / 32768), (29679 / 65536), (18847 / 16384), (75389 / 65536)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(59357 / 131072), (150777 / 131072), (6521908912666391107 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4117 (h : IntegerParameterRepelling ⟨452857971191, 1150352478027, 11005389⟩) : (⟨(14839 / 32768), (29679 / 65536), (75389 / 65536), (37695 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4118 (h : ∀ c : ℂ, ‖c - (⟨(59359 / 131072), (150777 / 131072), (6521908912666391107 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(29679 / 65536), (1855 / 4096), (18847 / 16384), (75389 / 65536)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(59359 / 131072), (150777 / 131072), (6521908912666391107 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4119 (h : ∀ c : ℂ, ‖c - (⟨(59359 / 131072), (150779 / 131072), (6521908912666391107 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(29679 / 65536), (1855 / 4096), (75389 / 65536), (37695 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(59359 / 131072), (150779 / 131072), (6521908912666391107 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4120 (h : IntegerParameterRepelling ⟨452857971191, 1150367736816, 11005389⟩) : (⟨(14839 / 32768), (29679 / 65536), (37695 / 32768), (75391 / 65536)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4121 (h : IntegerParameterRepelling ⟨452857971191, 1150382995605, 11005389⟩) : (⟨(14839 / 32768), (29679 / 65536), (75391 / 65536), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4122 (h : IntegerParameterRepelling ⟨452873229980, 1150367736816, 11005389⟩) : (⟨(29679 / 65536), (1855 / 4096), (37695 / 32768), (75391 / 65536)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4123 (h : IntegerParameterRepelling ⟨452873229980, 1150382995605, 11005389⟩) : (⟨(29679 / 65536), (1855 / 4096), (75391 / 65536), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4124 (h : IntegerParameterRepelling ⟨452941894531, 1149963378906, 88043084⟩) : (⟨(1855 / 4096), (3711 / 8192), (2355 / 2048), (9421 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4125 (h : IntegerParameterRepelling ⟨452911376953, 1150054931641, 44021544⟩) : (⟨(1855 / 4096), (7421 / 16384), (9421 / 8192), (18843 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4126 (h : IntegerParameterRepelling ⟨452911376953, 1150115966797, 44021544⟩) : (⟨(1855 / 4096), (7421 / 16384), (18843 / 16384), (4711 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4127 (h : IntegerParameterRepelling ⟨452972412109, 1150054931641, 44021544⟩) : (⟨(7421 / 16384), (3711 / 8192), (9421 / 8192), (18843 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4128 (h : IntegerParameterRepelling ⟨452972412109, 1150115966797, 44021544⟩) : (⟨(7421 / 16384), (3711 / 8192), (18843 / 16384), (4711 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4129 (h : IntegerParameterRepelling ⟨453063964844, 1149963378906, 88043084⟩) : (⟨(3711 / 8192), (29 / 64), (2355 / 2048), (9421 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4130 (h : IntegerParameterRepelling ⟨453033447266, 1150054931641, 44021544⟩) : (⟨(3711 / 8192), (7423 / 16384), (9421 / 8192), (18843 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4131 (h : IntegerParameterRepelling ⟨453033447266, 1150115966797, 44021544⟩) : (⟨(3711 / 8192), (7423 / 16384), (18843 / 16384), (4711 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4132 (h : ∀ c : ℂ, ‖c - (⟨(14847 / 32768), (37685 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(7423 / 16384), (29 / 64), (9421 / 8192), (18843 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(14847 / 32768), (37685 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4133 (h : IntegerParameterRepelling ⟨453094482422, 1150115966797, 44021544⟩) : (⟨(7423 / 16384), (29 / 64), (18843 / 16384), (4711 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4134 (h : ∀ c : ℂ, ‖c - (⟨(29681 / 65536), (75377 / 65536), (13043817825332782213 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(1855 / 4096), (14841 / 32768), (4711 / 4096), (37689 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29681 / 65536), (75377 / 65536), (13043817825332782213 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4135 (h : ∀ c : ℂ, ‖c - (⟨(29681 / 65536), (75379 / 65536), (13043817825332782213 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(1855 / 4096), (14841 / 32768), (37689 / 32768), (18845 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29681 / 65536), (75379 / 65536), (13043817825332782213 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4136 (h : ∀ c : ℂ, ‖c - (⟨(29683 / 65536), (75377 / 65536), (13043817825332782213 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(14841 / 32768), (7421 / 16384), (4711 / 4096), (37689 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29683 / 65536), (75377 / 65536), (13043817825332782213 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4137 (h : ∀ c : ℂ, ‖c - (⟨(29683 / 65536), (75379 / 65536), (13043817825332782213 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(14841 / 32768), (7421 / 16384), (37689 / 32768), (18845 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29683 / 65536), (75379 / 65536), (13043817825332782213 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4138 (h : ∀ c : ℂ, ‖c - (⟨(29681 / 65536), (75381 / 65536), (13043817825332782213 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(1855 / 4096), (14841 / 32768), (18845 / 16384), (37691 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29681 / 65536), (75381 / 65536), (13043817825332782213 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4139 (h : ∀ c : ℂ, ‖c - (⟨(29681 / 65536), (75383 / 65536), (13043817825332782213 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(1855 / 4096), (14841 / 32768), (37691 / 32768), (9423 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29681 / 65536), (75383 / 65536), (13043817825332782213 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4140 (h : ∀ c : ℂ, ‖c - (⟨(29683 / 65536), (75381 / 65536), (13043817825332782213 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(14841 / 32768), (7421 / 16384), (18845 / 16384), (37691 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29683 / 65536), (75381 / 65536), (13043817825332782213 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4141 (h : ∀ c : ℂ, ‖c - (⟨(29683 / 65536), (75383 / 65536), (13043817825332782213 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(14841 / 32768), (7421 / 16384), (37691 / 32768), (9423 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29683 / 65536), (75383 / 65536), (13043817825332782213 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4142 (h : ∀ c : ℂ, ‖c - (⟨(29685 / 65536), (75377 / 65536), (13043817825332782213 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(7421 / 16384), (14843 / 32768), (4711 / 4096), (37689 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29685 / 65536), (75377 / 65536), (13043817825332782213 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4143 (h : ∀ c : ℂ, ‖c - (⟨(29685 / 65536), (75379 / 65536), (13043817825332782213 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(7421 / 16384), (14843 / 32768), (37689 / 32768), (18845 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29685 / 65536), (75379 / 65536), (13043817825332782213 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4144 (h : ∀ c : ℂ, ‖c - (⟨(29687 / 65536), (75377 / 65536), (13043817825332782213 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(14843 / 32768), (3711 / 8192), (4711 / 4096), (37689 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29687 / 65536), (75377 / 65536), (13043817825332782213 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4145 (h : ∀ c : ℂ, ‖c - (⟨(29687 / 65536), (75379 / 65536), (13043817825332782213 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(14843 / 32768), (3711 / 8192), (37689 / 32768), (18845 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29687 / 65536), (75379 / 65536), (13043817825332782213 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4146 (h : ∀ c : ℂ, ‖c - (⟨(29685 / 65536), (75381 / 65536), (13043817825332782213 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(7421 / 16384), (14843 / 32768), (18845 / 16384), (37691 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29685 / 65536), (75381 / 65536), (13043817825332782213 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4147 (h : ∀ c : ℂ, ‖c - (⟨(29685 / 65536), (75383 / 65536), (13043817825332782213 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(7421 / 16384), (14843 / 32768), (37691 / 32768), (9423 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29685 / 65536), (75383 / 65536), (13043817825332782213 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4148 (h : ∀ c : ℂ, ‖c - (⟨(29687 / 65536), (75381 / 65536), (13043817825332782213 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(14843 / 32768), (3711 / 8192), (18845 / 16384), (37691 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29687 / 65536), (75381 / 65536), (13043817825332782213 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4149 (h : ∀ c : ℂ, ‖c - (⟨(29687 / 65536), (75383 / 65536), (13043817825332782213 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(14843 / 32768), (3711 / 8192), (37691 / 32768), (9423 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29687 / 65536), (75383 / 65536), (13043817825332782213 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4150 (h : ∀ c : ℂ, ‖c - (⟨(59361 / 131072), (75385 / 65536), (20624086856177974295 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((20624086856177974295 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1855 / 4096), (29681 / 65536), (9423 / 8192), (37693 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(59361 / 131072), (75385 / 65536), (20624086856177974295 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4151 (h : ∀ c : ℂ, ‖c - (⟨(59363 / 131072), (75385 / 65536), (20624086856177974295 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((20624086856177974295 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(29681 / 65536), (14841 / 32768), (9423 / 8192), (37693 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(59363 / 131072), (75385 / 65536), (20624086856177974295 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4152 (h : ∀ c : ℂ, ‖c - (⟨(59361 / 131072), (150773 / 131072), (6521908912666391107 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(1855 / 4096), (29681 / 65536), (37693 / 32768), (75387 / 65536)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(59361 / 131072), (150773 / 131072), (6521908912666391107 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4153 (h : ∀ c : ℂ, ‖c - (⟨(59361 / 131072), (150775 / 131072), (6521908912666391107 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(1855 / 4096), (29681 / 65536), (75387 / 65536), (18847 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(59361 / 131072), (150775 / 131072), (6521908912666391107 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4154 (h : ∀ c : ℂ, ‖c - (⟨(59363 / 131072), (75387 / 65536), (20624086856177974295 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((20624086856177974295 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(29681 / 65536), (14841 / 32768), (37693 / 32768), (18847 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(59363 / 131072), (75387 / 65536), (20624086856177974295 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4155 (h : ∀ c : ℂ, ‖c - (⟨(29683 / 65536), (75385 / 65536), (13043817825332782213 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(14841 / 32768), (7421 / 16384), (9423 / 8192), (37693 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29683 / 65536), (75385 / 65536), (13043817825332782213 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4156 (h : ∀ c : ℂ, ‖c - (⟨(59365 / 131072), (75387 / 65536), (20624086856177974295 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((20624086856177974295 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(14841 / 32768), (29683 / 65536), (37693 / 32768), (18847 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(59365 / 131072), (75387 / 65536), (20624086856177974295 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4157 (h : ∀ c : ℂ, ‖c - (⟨(59367 / 131072), (75387 / 65536), (20624086856177974295 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((20624086856177974295 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(29683 / 65536), (7421 / 16384), (37693 / 32768), (18847 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(59367 / 131072), (75387 / 65536), (20624086856177974295 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4158 (h : ∀ c : ℂ, ‖c - (⟨(59361 / 131072), (150777 / 131072), (6521908912666391107 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(1855 / 4096), (29681 / 65536), (18847 / 16384), (75389 / 65536)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(59361 / 131072), (150777 / 131072), (6521908912666391107 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4159 (h : ∀ c : ℂ, ‖c - (⟨(59361 / 131072), (150779 / 131072), (6521908912666391107 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(1855 / 4096), (29681 / 65536), (75389 / 65536), (37695 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(59361 / 131072), (150779 / 131072), (6521908912666391107 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4160 (h : ∀ c : ℂ, ‖c - (⟨(59363 / 131072), (150777 / 131072), (6521908912666391107 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(29681 / 65536), (14841 / 32768), (18847 / 16384), (75389 / 65536)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(59363 / 131072), (150777 / 131072), (6521908912666391107 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4161 (h : ∀ c : ℂ, ‖c - (⟨(59363 / 131072), (150779 / 131072), (6521908912666391107 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(29681 / 65536), (14841 / 32768), (75389 / 65536), (37695 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(59363 / 131072), (150779 / 131072), (6521908912666391107 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4162 (h : ∀ c : ℂ, ‖c - (⟨(59361 / 131072), (150781 / 131072), (6521908912666391107 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(1855 / 4096), (29681 / 65536), (37695 / 32768), (75391 / 65536)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(59361 / 131072), (150781 / 131072), (6521908912666391107 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4163 (h : ∀ c : ℂ, ‖c - (⟨(118721 / 262144), (150783 / 131072), (2578010857022246787 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((2578010857022246787 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(1855 / 4096), (59361 / 131072), (75391 / 65536), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(118721 / 262144), (150783 / 131072), (2578010857022246787 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4164 (h : ∀ c : ℂ, ‖c - (⟨(118723 / 262144), (150783 / 131072), (2578010857022246787 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((2578010857022246787 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(59361 / 131072), (29681 / 65536), (75391 / 65536), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(118723 / 262144), (150783 / 131072), (2578010857022246787 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4165 (h : ∀ c : ℂ, ‖c - (⟨(59363 / 131072), (150781 / 131072), (6521908912666391107 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(29681 / 65536), (14841 / 32768), (37695 / 32768), (75391 / 65536)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(59363 / 131072), (150781 / 131072), (6521908912666391107 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4166 (h : ∀ c : ℂ, ‖c - (⟨(59363 / 131072), (150783 / 131072), (6521908912666391107 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(29681 / 65536), (14841 / 32768), (75391 / 65536), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(59363 / 131072), (150783 / 131072), (6521908912666391107 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4167 (h : ∀ c : ℂ, ‖c - (⟨(59365 / 131072), (75389 / 65536), (20624086856177974295 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((20624086856177974295 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(14841 / 32768), (29683 / 65536), (18847 / 16384), (37695 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(59365 / 131072), (75389 / 65536), (20624086856177974295 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4168 (h : ∀ c : ℂ, ‖c - (⟨(59367 / 131072), (75389 / 65536), (20624086856177974295 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((20624086856177974295 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(29683 / 65536), (7421 / 16384), (18847 / 16384), (37695 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(59367 / 131072), (75389 / 65536), (20624086856177974295 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4169 (h : ∀ c : ℂ, ‖c - (⟨(59365 / 131072), (150781 / 131072), (6521908912666391107 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(14841 / 32768), (29683 / 65536), (37695 / 32768), (75391 / 65536)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(59365 / 131072), (150781 / 131072), (6521908912666391107 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4170 (h : ∀ c : ℂ, ‖c - (⟨(59365 / 131072), (150783 / 131072), (6521908912666391107 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(14841 / 32768), (29683 / 65536), (75391 / 65536), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(59365 / 131072), (150783 / 131072), (6521908912666391107 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4171 (h : ∀ c : ℂ, ‖c - (⟨(59367 / 131072), (150781 / 131072), (6521908912666391107 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(29683 / 65536), (7421 / 16384), (37695 / 32768), (75391 / 65536)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(59367 / 131072), (150781 / 131072), (6521908912666391107 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4172 (h : ∀ c : ℂ, ‖c - (⟨(59367 / 131072), (150783 / 131072), (6521908912666391107 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(29683 / 65536), (7421 / 16384), (75391 / 65536), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(59367 / 131072), (150783 / 131072), (6521908912666391107 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4173 (h : ∀ c : ℂ, ‖c - (⟨(29685 / 65536), (75385 / 65536), (13043817825332782213 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(7421 / 16384), (14843 / 32768), (9423 / 8192), (37693 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29685 / 65536), (75385 / 65536), (13043817825332782213 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4174 (h : ∀ c : ℂ, ‖c - (⟨(29685 / 65536), (75387 / 65536), (13043817825332782213 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(7421 / 16384), (14843 / 32768), (37693 / 32768), (18847 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29685 / 65536), (75387 / 65536), (13043817825332782213 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4175 (h : ∀ c : ℂ, ‖c - (⟨(29687 / 65536), (75385 / 65536), (13043817825332782213 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(14843 / 32768), (3711 / 8192), (9423 / 8192), (37693 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29687 / 65536), (75385 / 65536), (13043817825332782213 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4176 (h : ∀ c : ℂ, ‖c - (⟨(29687 / 65536), (75387 / 65536), (13043817825332782213 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(14843 / 32768), (3711 / 8192), (37693 / 32768), (18847 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29687 / 65536), (75387 / 65536), (13043817825332782213 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4177 (h : ∀ c : ℂ, ‖c - (⟨(59369 / 131072), (75389 / 65536), (20624086856177974295 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((20624086856177974295 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(7421 / 16384), (29685 / 65536), (18847 / 16384), (37695 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(59369 / 131072), (75389 / 65536), (20624086856177974295 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4178 (h : ∀ c : ℂ, ‖c - (⟨(59371 / 131072), (75389 / 65536), (20624086856177974295 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((20624086856177974295 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(29685 / 65536), (14843 / 32768), (18847 / 16384), (37695 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(59371 / 131072), (75389 / 65536), (20624086856177974295 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4179 (h : ∀ c : ℂ, ‖c - (⟨(59369 / 131072), (75391 / 65536), (20624086856177974295 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((20624086856177974295 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(7421 / 16384), (29685 / 65536), (37695 / 32768), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(59369 / 131072), (75391 / 65536), (20624086856177974295 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4180 (h : ∀ c : ℂ, ‖c - (⟨(59371 / 131072), (75391 / 65536), (20624086856177974295 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((20624086856177974295 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(29685 / 65536), (14843 / 32768), (37695 / 32768), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(59371 / 131072), (75391 / 65536), (20624086856177974295 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4181 (h : ∀ c : ℂ, ‖c - (⟨(29687 / 65536), (75389 / 65536), (13043817825332782213 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(14843 / 32768), (3711 / 8192), (18847 / 16384), (37695 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29687 / 65536), (75389 / 65536), (13043817825332782213 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4182 (h : ∀ c : ℂ, ‖c - (⟨(59373 / 131072), (75391 / 65536), (20624086856177974295 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((20624086856177974295 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(14843 / 32768), (29687 / 65536), (37695 / 32768), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(59373 / 131072), (75391 / 65536), (20624086856177974295 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4183 (h : ∀ c : ℂ, ‖c - (⟨(59375 / 131072), (75391 / 65536), (20624086856177974295 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((20624086856177974295 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(29687 / 65536), (3711 / 8192), (37695 / 32768), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(59375 / 131072), (75391 / 65536), (20624086856177974295 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4184 (h : ∀ c : ℂ, ‖c - (⟨(29689 / 65536), (75377 / 65536), (13043817825332782213 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(3711 / 8192), (14845 / 32768), (4711 / 4096), (37689 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29689 / 65536), (75377 / 65536), (13043817825332782213 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4185 (h : ∀ c : ℂ, ‖c - (⟨(29689 / 65536), (75379 / 65536), (13043817825332782213 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(3711 / 8192), (14845 / 32768), (37689 / 32768), (18845 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29689 / 65536), (75379 / 65536), (13043817825332782213 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4186 (h : ∀ c : ℂ, ‖c - (⟨(29691 / 65536), (37689 / 32768), (41248173712355948589 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((41248173712355948589 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(14845 / 32768), (7423 / 16384), (4711 / 4096), (18845 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29691 / 65536), (37689 / 32768), (41248173712355948589 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4187 (h : ∀ c : ℂ, ‖c - (⟨(29689 / 65536), (75381 / 65536), (13043817825332782213 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(3711 / 8192), (14845 / 32768), (18845 / 16384), (37691 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29689 / 65536), (75381 / 65536), (13043817825332782213 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4188 (h : ∀ c : ℂ, ‖c - (⟨(29689 / 65536), (75383 / 65536), (13043817825332782213 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(3711 / 8192), (14845 / 32768), (37691 / 32768), (9423 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29689 / 65536), (75383 / 65536), (13043817825332782213 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4189 (h : ∀ c : ℂ, ‖c - (⟨(29691 / 65536), (75381 / 65536), (13043817825332782213 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(14845 / 32768), (7423 / 16384), (18845 / 16384), (37691 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29691 / 65536), (75381 / 65536), (13043817825332782213 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4190 (h : ∀ c : ℂ, ‖c - (⟨(29691 / 65536), (75383 / 65536), (13043817825332782213 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(14845 / 32768), (7423 / 16384), (37691 / 32768), (9423 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29691 / 65536), (75383 / 65536), (13043817825332782213 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4191 (h : ∀ c : ℂ, ‖c - (⟨(29693 / 65536), (37689 / 32768), (41248173712355948589 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((41248173712355948589 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(7423 / 16384), (14847 / 32768), (4711 / 4096), (18845 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29693 / 65536), (37689 / 32768), (41248173712355948589 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4192 (h : ∀ c : ℂ, ‖c - (⟨(29695 / 65536), (37689 / 32768), (41248173712355948589 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((41248173712355948589 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(14847 / 32768), (29 / 64), (4711 / 4096), (18845 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29695 / 65536), (37689 / 32768), (41248173712355948589 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4193 (h : ∀ c : ℂ, ‖c - (⟨(29693 / 65536), (75381 / 65536), (13043817825332782213 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(7423 / 16384), (14847 / 32768), (18845 / 16384), (37691 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29693 / 65536), (75381 / 65536), (13043817825332782213 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4194 (h : ∀ c : ℂ, ‖c - (⟨(29693 / 65536), (75383 / 65536), (13043817825332782213 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(7423 / 16384), (14847 / 32768), (37691 / 32768), (9423 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29693 / 65536), (75383 / 65536), (13043817825332782213 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4195 (h : ∀ c : ℂ, ‖c - (⟨(29695 / 65536), (75381 / 65536), (13043817825332782213 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(14847 / 32768), (29 / 64), (18845 / 16384), (37691 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29695 / 65536), (75381 / 65536), (13043817825332782213 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4196 (h : ∀ c : ℂ, ‖c - (⟨(29695 / 65536), (75383 / 65536), (13043817825332782213 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(14847 / 32768), (29 / 64), (37691 / 32768), (9423 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29695 / 65536), (75383 / 65536), (13043817825332782213 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4197 (h : ∀ c : ℂ, ‖c - (⟨(29689 / 65536), (75385 / 65536), (13043817825332782213 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(3711 / 8192), (14845 / 32768), (9423 / 8192), (37693 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29689 / 65536), (75385 / 65536), (13043817825332782213 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4198 (h : ∀ c : ℂ, ‖c - (⟨(29689 / 65536), (75387 / 65536), (13043817825332782213 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(3711 / 8192), (14845 / 32768), (37693 / 32768), (18847 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29689 / 65536), (75387 / 65536), (13043817825332782213 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4199 (h : ∀ c : ℂ, ‖c - (⟨(29691 / 65536), (75385 / 65536), (13043817825332782213 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(14845 / 32768), (7423 / 16384), (9423 / 8192), (37693 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29691 / 65536), (75385 / 65536), (13043817825332782213 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4200 (h : ∀ c : ℂ, ‖c - (⟨(29691 / 65536), (75387 / 65536), (13043817825332782213 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(14845 / 32768), (7423 / 16384), (37693 / 32768), (18847 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29691 / 65536), (75387 / 65536), (13043817825332782213 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4201 (h : ∀ c : ℂ, ‖c - (⟨(29689 / 65536), (75389 / 65536), (13043817825332782213 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(3711 / 8192), (14845 / 32768), (18847 / 16384), (37695 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29689 / 65536), (75389 / 65536), (13043817825332782213 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4202 (h : ∀ c : ℂ, ‖c - (⟨(29689 / 65536), (75391 / 65536), (13043817825332782213 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(3711 / 8192), (14845 / 32768), (37695 / 32768), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29689 / 65536), (75391 / 65536), (13043817825332782213 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4203 (h : ∀ c : ℂ, ‖c - (⟨(29691 / 65536), (75389 / 65536), (13043817825332782213 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(14845 / 32768), (7423 / 16384), (18847 / 16384), (37695 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29691 / 65536), (75389 / 65536), (13043817825332782213 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4204 (h : ∀ c : ℂ, ‖c - (⟨(29691 / 65536), (75391 / 65536), (13043817825332782213 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(14845 / 32768), (7423 / 16384), (37695 / 32768), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29691 / 65536), (75391 / 65536), (13043817825332782213 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4205 (h : ∀ c : ℂ, ‖c - (⟨(29693 / 65536), (75385 / 65536), (13043817825332782213 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(7423 / 16384), (14847 / 32768), (9423 / 8192), (37693 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29693 / 65536), (75385 / 65536), (13043817825332782213 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4206 (h : ∀ c : ℂ, ‖c - (⟨(29693 / 65536), (75387 / 65536), (13043817825332782213 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(7423 / 16384), (14847 / 32768), (37693 / 32768), (18847 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29693 / 65536), (75387 / 65536), (13043817825332782213 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4207 (h : ∀ c : ℂ, ‖c - (⟨(29695 / 65536), (75385 / 65536), (13043817825332782213 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(14847 / 32768), (29 / 64), (9423 / 8192), (37693 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29695 / 65536), (75385 / 65536), (13043817825332782213 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4208 (h : ∀ c : ℂ, ‖c - (⟨(29695 / 65536), (75387 / 65536), (13043817825332782213 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(14847 / 32768), (29 / 64), (37693 / 32768), (18847 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29695 / 65536), (75387 / 65536), (13043817825332782213 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4209 (h : ∀ c : ℂ, ‖c - (⟨(29693 / 65536), (75389 / 65536), (13043817825332782213 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(7423 / 16384), (14847 / 32768), (18847 / 16384), (37695 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29693 / 65536), (75389 / 65536), (13043817825332782213 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4210 (h : ∀ c : ℂ, ‖c - (⟨(29693 / 65536), (75391 / 65536), (13043817825332782213 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(7423 / 16384), (14847 / 32768), (37695 / 32768), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29693 / 65536), (75391 / 65536), (13043817825332782213 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4211 (h : ∀ c : ℂ, ‖c - (⟨(29695 / 65536), (75389 / 65536), (13043817825332782213 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(14847 / 32768), (29 / 64), (18847 / 16384), (37695 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29695 / 65536), (75389 / 65536), (13043817825332782213 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4212 (h : ∀ c : ℂ, ‖c - (⟨(29695 / 65536), (75391 / 65536), (13043817825332782213 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(14847 / 32768), (29 / 64), (37695 / 32768), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29695 / 65536), (75391 / 65536), (13043817825332782213 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4213 (h : IntegerParameterRepelling ⟨451660156250, 1150878906250, 704344649⟩) : (⟨(231 / 512), (463 / 1024), (589 / 512), (1179 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4214 (h : IntegerParameterRepelling ⟨451660156250, 1151855468750, 704344649⟩) : (⟨(231 / 512), (463 / 1024), (1179 / 1024), (295 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4215 (h : IntegerParameterRepelling ⟨452270507812, 1150512695312, 176086165⟩) : (⟨(463 / 1024), (1853 / 4096), (589 / 512), (4713 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4216 (h : IntegerParameterRepelling ⟨452270507812, 1150756835938, 176086165⟩) : (⟨(463 / 1024), (1853 / 4096), (4713 / 4096), (2357 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4217 (h : IntegerParameterRepelling ⟨452514648438, 1150512695312, 176086165⟩) : (⟨(1853 / 4096), (927 / 2048), (589 / 512), (4713 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4218 (h : IntegerParameterRepelling ⟨452514648438, 1150756835938, 176086165⟩) : (⟨(1853 / 4096), (927 / 2048), (4713 / 4096), (2357 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4219 (h : IntegerParameterRepelling ⟨452392578125, 1151123046875, 352172326⟩) : (⟨(463 / 1024), (927 / 2048), (2357 / 2048), (1179 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4220 (h : IntegerParameterRepelling ⟨452697753906, 1150451660156, 88043084⟩) : (⟨(927 / 2048), (3709 / 8192), (589 / 512), (9425 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4221 (h : IntegerParameterRepelling ⟨452697753906, 1150573730469, 88043084⟩) : (⟨(927 / 2048), (3709 / 8192), (9425 / 8192), (4713 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4222 (h : IntegerParameterRepelling ⟨452789306641, 1150421142578, 44021544⟩) : (⟨(3709 / 8192), (7419 / 16384), (589 / 512), (18849 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4223 (h : IntegerParameterRepelling ⟨452789306641, 1150482177734, 44021544⟩) : (⟨(3709 / 8192), (7419 / 16384), (18849 / 16384), (9425 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

end Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalParameterCover
