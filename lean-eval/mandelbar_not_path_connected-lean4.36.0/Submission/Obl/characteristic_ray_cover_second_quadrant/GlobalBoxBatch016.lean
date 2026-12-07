import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_second_quadrant.GlobalBoxBatch015

open Complex Set Filter Topology Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar
open Submission.Obl.relative_characteristic_wake
open Submission.Obl.localized_attachment_neutral_data

namespace Submission.Obl.characteristic_ray_cover_second_quadrant.GlobalParameterCover

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalBox2048 (h : ∀ c : ℂ, ‖c - (⟨(-4719 / 4096), (745 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-295 / 256), (-2359 / 2048), (93 / 512), (373 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4719 / 4096), (745 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2049 (h : ∀ c : ℂ, ‖c - (⟨(-4719 / 4096), (747 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-295 / 256), (-2359 / 2048), (373 / 2048), (187 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4719 / 4096), (747 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2050 (h : ∀ c : ℂ, ‖c - (⟨(-4717 / 4096), (745 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-2359 / 2048), (-1179 / 1024), (93 / 512), (373 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4717 / 4096), (745 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2051 (h : ∀ c : ℂ, ‖c - (⟨(-4717 / 4096), (747 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-2359 / 2048), (-1179 / 1024), (373 / 2048), (187 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4717 / 4096), (747 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2052 (h : ∀ c : ℂ, ‖c - (⟨(-4719 / 4096), (749 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-295 / 256), (-2359 / 2048), (187 / 1024), (375 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4719 / 4096), (749 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2053 (h : ∀ c : ℂ, ‖c - (⟨(-4719 / 4096), (751 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-295 / 256), (-2359 / 2048), (375 / 2048), (47 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4719 / 4096), (751 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2054 (h : ∀ c : ℂ, ‖c - (⟨(-4717 / 4096), (749 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-2359 / 2048), (-1179 / 1024), (187 / 1024), (375 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4717 / 4096), (749 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2055 (h : ∀ c : ℂ, ‖c - (⟨(-4717 / 4096), (751 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-2359 / 2048), (-1179 / 1024), (375 / 2048), (47 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4717 / 4096), (751 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2056 (h : IntegerParameterRepelling ⟨-1150878906250, 182128906250, 704344649⟩) : (⟨(-1179 / 1024), (-589 / 512), (93 / 512), (187 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2057 (h : ∀ c : ℂ, ‖c - (⟨(-4715 / 4096), (749 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-1179 / 1024), (-2357 / 2048), (187 / 1024), (375 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4715 / 4096), (749 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2058 (h : ∀ c : ℂ, ‖c - (⟨(-4715 / 4096), (751 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-1179 / 1024), (-2357 / 2048), (375 / 2048), (47 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4715 / 4096), (751 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2059 (h : ∀ c : ℂ, ‖c - (⟨(-4713 / 4096), (749 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-2357 / 2048), (-589 / 512), (187 / 1024), (375 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4713 / 4096), (749 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2060 (h : ∀ c : ℂ, ‖c - (⟨(-4713 / 4096), (751 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-2357 / 2048), (-589 / 512), (375 / 2048), (47 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4713 / 4096), (751 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2061 (h : IntegerParameterRepelling ⟨-1149414062500, 180664062500, 1408689294⟩) : (⟨(-589 / 512), (-147 / 128), (23 / 128), (93 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2062 (h : IntegerParameterRepelling ⟨-1149902343750, 182128906250, 704344649⟩) : (⟨(-589 / 512), (-1177 / 1024), (93 / 512), (187 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2063 (h : ∀ c : ℂ, ‖c - (⟨(-4711 / 4096), (749 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-589 / 512), (-2355 / 2048), (187 / 1024), (375 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4711 / 4096), (749 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2064 (h : ∀ c : ℂ, ‖c - (⟨(-4711 / 4096), (751 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-589 / 512), (-2355 / 2048), (375 / 2048), (47 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4711 / 4096), (751 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2065 (h : ∀ c : ℂ, ‖c - (⟨(-4709 / 4096), (749 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-2355 / 2048), (-1177 / 1024), (187 / 1024), (375 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4709 / 4096), (749 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2066 (h : ∀ c : ℂ, ‖c - (⟨(-4709 / 4096), (751 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-2355 / 2048), (-1177 / 1024), (375 / 2048), (47 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4709 / 4096), (751 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2067 (h : IntegerParameterRepelling ⟨-1148925781250, 182128906250, 704344649⟩) : (⟨(-1177 / 1024), (-147 / 128), (93 / 512), (187 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2068 (h : IntegerParameterRepelling ⟨-1148925781250, 183105468750, 704344649⟩) : (⟨(-1177 / 1024), (-147 / 128), (187 / 1024), (47 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2069 (h : ∀ c : ℂ, ‖c - (⟨(-4719 / 4096), (377 / 2048), (10312043428088987147 / 18889465931478580854784)⟩ : RationalRayDisk).center‖ ≤ ((10312043428088987147 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar) : (⟨(-295 / 256), (-2359 / 2048), (47 / 256), (189 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4719 / 4096), (377 / 2048), (10312043428088987147 / 18889465931478580854784)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2070 (h : ∀ c : ℂ, ‖c - (⟨(-4717 / 4096), (377 / 2048), (10312043428088987147 / 18889465931478580854784)⟩ : RationalRayDisk).center‖ ≤ ((10312043428088987147 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar) : (⟨(-2359 / 2048), (-1179 / 1024), (47 / 256), (189 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4717 / 4096), (377 / 2048), (10312043428088987147 / 18889465931478580854784)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2071 (h : ∀ c : ℂ, ‖c - (⟨(-4719 / 4096), (379 / 2048), (10312043428088987147 / 18889465931478580854784)⟩ : RationalRayDisk).center‖ ≤ ((10312043428088987147 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar) : (⟨(-295 / 256), (-2359 / 2048), (189 / 1024), (95 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4719 / 4096), (379 / 2048), (10312043428088987147 / 18889465931478580854784)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2072 (h : ∀ c : ℂ, ‖c - (⟨(-4717 / 4096), (379 / 2048), (10312043428088987147 / 18889465931478580854784)⟩ : RationalRayDisk).center‖ ≤ ((10312043428088987147 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar) : (⟨(-2359 / 2048), (-1179 / 1024), (189 / 1024), (95 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4717 / 4096), (379 / 2048), (10312043428088987147 / 18889465931478580854784)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2073 (h : ∀ c : ℂ, ‖c - (⟨(-4715 / 4096), (377 / 2048), (10312043428088987147 / 18889465931478580854784)⟩ : RationalRayDisk).center‖ ≤ ((10312043428088987147 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar) : (⟨(-1179 / 1024), (-2357 / 2048), (47 / 256), (189 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4715 / 4096), (377 / 2048), (10312043428088987147 / 18889465931478580854784)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2074 (h : ∀ c : ℂ, ‖c - (⟨(-4713 / 4096), (377 / 2048), (10312043428088987147 / 18889465931478580854784)⟩ : RationalRayDisk).center‖ ≤ ((10312043428088987147 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar) : (⟨(-2357 / 2048), (-589 / 512), (47 / 256), (189 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4713 / 4096), (377 / 2048), (10312043428088987147 / 18889465931478580854784)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2075 (h : ∀ c : ℂ, ‖c - (⟨(-4715 / 4096), (379 / 2048), (10312043428088987147 / 18889465931478580854784)⟩ : RationalRayDisk).center‖ ≤ ((10312043428088987147 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar) : (⟨(-1179 / 1024), (-2357 / 2048), (189 / 1024), (95 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4715 / 4096), (379 / 2048), (10312043428088987147 / 18889465931478580854784)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2076 (h : ∀ c : ℂ, ‖c - (⟨(-4713 / 4096), (379 / 2048), (10312043428088987147 / 18889465931478580854784)⟩ : RationalRayDisk).center‖ ≤ ((10312043428088987147 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar) : (⟨(-2357 / 2048), (-589 / 512), (189 / 1024), (95 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4713 / 4096), (379 / 2048), (10312043428088987147 / 18889465931478580854784)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2077 (h : ∀ c : ℂ, ‖c - (⟨(-4719 / 4096), (381 / 2048), (10312043428088987147 / 18889465931478580854784)⟩ : RationalRayDisk).center‖ ≤ ((10312043428088987147 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar) : (⟨(-295 / 256), (-2359 / 2048), (95 / 512), (191 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4719 / 4096), (381 / 2048), (10312043428088987147 / 18889465931478580854784)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2078 (h : ∀ c : ℂ, ‖c - (⟨(-4717 / 4096), (381 / 2048), (10312043428088987147 / 18889465931478580854784)⟩ : RationalRayDisk).center‖ ≤ ((10312043428088987147 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar) : (⟨(-2359 / 2048), (-1179 / 1024), (95 / 512), (191 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4717 / 4096), (381 / 2048), (10312043428088987147 / 18889465931478580854784)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2079 (h : ∀ c : ℂ, ‖c - (⟨(-2359 / 2048), (383 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(-295 / 256), (-1179 / 1024), (191 / 1024), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-2359 / 2048), (383 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2080 (h : ∀ c : ℂ, ‖c - (⟨(-4715 / 4096), (381 / 2048), (10312043428088987147 / 18889465931478580854784)⟩ : RationalRayDisk).center‖ ≤ ((10312043428088987147 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar) : (⟨(-1179 / 1024), (-2357 / 2048), (95 / 512), (191 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4715 / 4096), (381 / 2048), (10312043428088987147 / 18889465931478580854784)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2081 (h : ∀ c : ℂ, ‖c - (⟨(-4713 / 4096), (381 / 2048), (10312043428088987147 / 18889465931478580854784)⟩ : RationalRayDisk).center‖ ≤ ((10312043428088987147 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar) : (⟨(-2357 / 2048), (-589 / 512), (95 / 512), (191 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4713 / 4096), (381 / 2048), (10312043428088987147 / 18889465931478580854784)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2082 (h : ∀ c : ℂ, ‖c - (⟨(-2357 / 2048), (383 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(-1179 / 1024), (-589 / 512), (191 / 1024), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-2357 / 2048), (383 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2083 (h : ∀ c : ℂ, ‖c - (⟨(-4711 / 4096), (753 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-589 / 512), (-2355 / 2048), (47 / 256), (377 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4711 / 4096), (753 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2084 (h : ∀ c : ℂ, ‖c - (⟨(-4711 / 4096), (755 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-589 / 512), (-2355 / 2048), (377 / 2048), (189 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4711 / 4096), (755 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2085 (h : ∀ c : ℂ, ‖c - (⟨(-4709 / 4096), (753 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-2355 / 2048), (-1177 / 1024), (47 / 256), (377 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4709 / 4096), (753 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2086 (h : ∀ c : ℂ, ‖c - (⟨(-4709 / 4096), (755 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-2355 / 2048), (-1177 / 1024), (377 / 2048), (189 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4709 / 4096), (755 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2087 (h : ∀ c : ℂ, ‖c - (⟨(-4711 / 4096), (379 / 2048), (10312043428088987147 / 18889465931478580854784)⟩ : RationalRayDisk).center‖ ≤ ((10312043428088987147 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar) : (⟨(-589 / 512), (-2355 / 2048), (189 / 1024), (95 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4711 / 4096), (379 / 2048), (10312043428088987147 / 18889465931478580854784)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2088 (h : ∀ c : ℂ, ‖c - (⟨(-4709 / 4096), (379 / 2048), (10312043428088987147 / 18889465931478580854784)⟩ : RationalRayDisk).center‖ ≤ ((10312043428088987147 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar) : (⟨(-2355 / 2048), (-1177 / 1024), (189 / 1024), (95 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4709 / 4096), (379 / 2048), (10312043428088987147 / 18889465931478580854784)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2089 (h : ∀ c : ℂ, ‖c - (⟨(-4707 / 4096), (753 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-1177 / 1024), (-2353 / 2048), (47 / 256), (377 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4707 / 4096), (753 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2090 (h : ∀ c : ℂ, ‖c - (⟨(-4707 / 4096), (755 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-1177 / 1024), (-2353 / 2048), (377 / 2048), (189 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4707 / 4096), (755 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2091 (h : ∀ c : ℂ, ‖c - (⟨(-4705 / 4096), (753 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-2353 / 2048), (-147 / 128), (47 / 256), (377 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4705 / 4096), (753 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2092 (h : ∀ c : ℂ, ‖c - (⟨(-4705 / 4096), (755 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-2353 / 2048), (-147 / 128), (377 / 2048), (189 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4705 / 4096), (755 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2093 (h : ∀ c : ℂ, ‖c - (⟨(-4707 / 4096), (379 / 2048), (10312043428088987147 / 18889465931478580854784)⟩ : RationalRayDisk).center‖ ≤ ((10312043428088987147 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar) : (⟨(-1177 / 1024), (-2353 / 2048), (189 / 1024), (95 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4707 / 4096), (379 / 2048), (10312043428088987147 / 18889465931478580854784)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2094 (h : ∀ c : ℂ, ‖c - (⟨(-4705 / 4096), (379 / 2048), (10312043428088987147 / 18889465931478580854784)⟩ : RationalRayDisk).center‖ ≤ ((10312043428088987147 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar) : (⟨(-2353 / 2048), (-147 / 128), (189 / 1024), (95 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4705 / 4096), (379 / 2048), (10312043428088987147 / 18889465931478580854784)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2095 (h : ∀ c : ℂ, ‖c - (⟨(-4711 / 4096), (381 / 2048), (10312043428088987147 / 18889465931478580854784)⟩ : RationalRayDisk).center‖ ≤ ((10312043428088987147 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar) : (⟨(-589 / 512), (-2355 / 2048), (95 / 512), (191 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4711 / 4096), (381 / 2048), (10312043428088987147 / 18889465931478580854784)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2096 (h : ∀ c : ℂ, ‖c - (⟨(-4709 / 4096), (381 / 2048), (10312043428088987147 / 18889465931478580854784)⟩ : RationalRayDisk).center‖ ≤ ((10312043428088987147 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar) : (⟨(-2355 / 2048), (-1177 / 1024), (95 / 512), (191 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4709 / 4096), (381 / 2048), (10312043428088987147 / 18889465931478580854784)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2097 (h : ∀ c : ℂ, ‖c - (⟨(-2355 / 2048), (383 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(-589 / 512), (-1177 / 1024), (191 / 1024), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-2355 / 2048), (383 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2098 (h : ∀ c : ℂ, ‖c - (⟨(-4707 / 4096), (381 / 2048), (10312043428088987147 / 18889465931478580854784)⟩ : RationalRayDisk).center‖ ≤ ((10312043428088987147 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar) : (⟨(-1177 / 1024), (-2353 / 2048), (95 / 512), (191 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4707 / 4096), (381 / 2048), (10312043428088987147 / 18889465931478580854784)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2099 (h : ∀ c : ℂ, ‖c - (⟨(-4705 / 4096), (381 / 2048), (10312043428088987147 / 18889465931478580854784)⟩ : RationalRayDisk).center‖ ≤ ((10312043428088987147 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar) : (⟨(-2353 / 2048), (-147 / 128), (95 / 512), (191 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4705 / 4096), (381 / 2048), (10312043428088987147 / 18889465931478580854784)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2100 (h : ∀ c : ℂ, ‖c - (⟨(-2353 / 2048), (383 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(-1177 / 1024), (-147 / 128), (191 / 1024), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-2353 / 2048), (383 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2101 (h : IntegerParameterRepelling ⟨-1146484375000, 173828125000, 2817378585⟩) : (⟨(-147 / 128), (-293 / 256), (11 / 64), (45 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2102 (h : IntegerParameterRepelling ⟨-1146484375000, 177734375000, 2817378585⟩) : (⟨(-147 / 128), (-293 / 256), (45 / 256), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2103 (h : IntegerParameterRepelling ⟨-1142578125000, 173828125000, 2817378585⟩) : (⟨(-293 / 256), (-73 / 64), (11 / 64), (45 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2104 (h : IntegerParameterRepelling ⟨-1142578125000, 177734375000, 2817378585⟩) : (⟨(-293 / 256), (-73 / 64), (45 / 256), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2105 (h : IntegerParameterRepelling ⟨-1147460937500, 180664062500, 1408689294⟩) : (⟨(-147 / 128), (-587 / 512), (23 / 128), (93 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2106 (h : IntegerParameterRepelling ⟨-1147460937500, 182617187500, 1408689294⟩) : (⟨(-147 / 128), (-587 / 512), (93 / 512), (47 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2107 (h : IntegerParameterRepelling ⟨-1145507812500, 180664062500, 1408689294⟩) : (⟨(-587 / 512), (-293 / 256), (23 / 128), (93 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2108 (h : IntegerParameterRepelling ⟨-1145507812500, 182617187500, 1408689294⟩) : (⟨(-587 / 512), (-293 / 256), (93 / 512), (47 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2109 (h : IntegerParameterRepelling ⟨-1147949218750, 184082031250, 704344649⟩) : (⟨(-147 / 128), (-1175 / 1024), (47 / 256), (189 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2110 (h : ∀ c : ℂ, ‖c - (⟨(-4703 / 4096), (379 / 2048), (10312043428088987147 / 18889465931478580854784)⟩ : RationalRayDisk).center‖ ≤ ((10312043428088987147 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar) : (⟨(-147 / 128), (-2351 / 2048), (189 / 1024), (95 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4703 / 4096), (379 / 2048), (10312043428088987147 / 18889465931478580854784)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2111 (h : ∀ c : ℂ, ‖c - (⟨(-4701 / 4096), (379 / 2048), (10312043428088987147 / 18889465931478580854784)⟩ : RationalRayDisk).center‖ ≤ ((10312043428088987147 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar) : (⟨(-2351 / 2048), (-1175 / 1024), (189 / 1024), (95 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4701 / 4096), (379 / 2048), (10312043428088987147 / 18889465931478580854784)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2112 (h : IntegerParameterRepelling ⟨-1146972656250, 184082031250, 704344649⟩) : (⟨(-1175 / 1024), (-587 / 512), (47 / 256), (189 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2113 (h : IntegerParameterRepelling ⟨-1146972656250, 185058593750, 704344649⟩) : (⟨(-1175 / 1024), (-587 / 512), (189 / 1024), (95 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2114 (h : ∀ c : ℂ, ‖c - (⟨(-4703 / 4096), (381 / 2048), (10312043428088987147 / 18889465931478580854784)⟩ : RationalRayDisk).center‖ ≤ ((10312043428088987147 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar) : (⟨(-147 / 128), (-2351 / 2048), (95 / 512), (191 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4703 / 4096), (381 / 2048), (10312043428088987147 / 18889465931478580854784)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2115 (h : ∀ c : ℂ, ‖c - (⟨(-4701 / 4096), (381 / 2048), (10312043428088987147 / 18889465931478580854784)⟩ : RationalRayDisk).center‖ ≤ ((10312043428088987147 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar) : (⟨(-2351 / 2048), (-1175 / 1024), (95 / 512), (191 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4701 / 4096), (381 / 2048), (10312043428088987147 / 18889465931478580854784)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2116 (h : ∀ c : ℂ, ‖c - (⟨(-2351 / 2048), (383 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(-147 / 128), (-1175 / 1024), (191 / 1024), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-2351 / 2048), (383 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2117 (h : ∀ c : ℂ, ‖c - (⟨(-4699 / 4096), (381 / 2048), (10312043428088987147 / 18889465931478580854784)⟩ : RationalRayDisk).center‖ ≤ ((10312043428088987147 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar) : (⟨(-1175 / 1024), (-2349 / 2048), (95 / 512), (191 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4699 / 4096), (381 / 2048), (10312043428088987147 / 18889465931478580854784)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2118 (h : ∀ c : ℂ, ‖c - (⟨(-4697 / 4096), (381 / 2048), (10312043428088987147 / 18889465931478580854784)⟩ : RationalRayDisk).center‖ ≤ ((10312043428088987147 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar) : (⟨(-2349 / 2048), (-587 / 512), (95 / 512), (191 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4697 / 4096), (381 / 2048), (10312043428088987147 / 18889465931478580854784)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2119 (h : ∀ c : ℂ, ‖c - (⟨(-2349 / 2048), (383 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(-1175 / 1024), (-587 / 512), (191 / 1024), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-2349 / 2048), (383 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2120 (h : IntegerParameterRepelling ⟨-1145507812500, 184570312500, 1408689294⟩) : (⟨(-587 / 512), (-293 / 256), (47 / 256), (95 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2121 (h : IntegerParameterRepelling ⟨-1145996093750, 186035156250, 704344649⟩) : (⟨(-587 / 512), (-1173 / 1024), (95 / 512), (191 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2122 (h : ∀ c : ℂ, ‖c - (⟨(-2347 / 2048), (383 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(-587 / 512), (-1173 / 1024), (191 / 1024), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-2347 / 2048), (383 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2123 (h : IntegerParameterRepelling ⟨-1145019531250, 186035156250, 704344649⟩) : (⟨(-1173 / 1024), (-293 / 256), (95 / 512), (191 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2124 (h : ∀ c : ℂ, ‖c - (⟨(-2345 / 2048), (383 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(-1173 / 1024), (-293 / 256), (191 / 1024), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-2345 / 2048), (383 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2125 (h : IntegerParameterRepelling ⟨-1142578125000, 181640625000, 2817378585⟩) : (⟨(-293 / 256), (-73 / 64), (23 / 128), (47 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2126 (h : IntegerParameterRepelling ⟨-1143554687500, 184570312500, 1408689294⟩) : (⟨(-293 / 256), (-585 / 512), (47 / 256), (95 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2127 (h : IntegerParameterRepelling ⟨-1143554687500, 186523437500, 1408689294⟩) : (⟨(-293 / 256), (-585 / 512), (95 / 512), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2128 (h : IntegerParameterRepelling ⟨-1141601562500, 184570312500, 1408689294⟩) : (⟨(-585 / 512), (-73 / 64), (47 / 256), (95 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2129 (h : IntegerParameterRepelling ⟨-1141601562500, 186523437500, 1408689294⟩) : (⟨(-585 / 512), (-73 / 64), (95 / 512), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2130 (h : IntegerParameterRepelling ⟨-1132812500000, 164062500000, 11269514329⟩) : (⟨(-73 / 64), (-9 / 8), (5 / 32), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2131 (h : IntegerParameterRepelling ⟨-1136718750000, 175781250000, 5634757166⟩) : (⟨(-73 / 64), (-145 / 128), (11 / 64), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2132 (h : IntegerParameterRepelling ⟨-1138671875000, 181640625000, 2817378585⟩) : (⟨(-73 / 64), (-291 / 256), (23 / 128), (47 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2133 (h : IntegerParameterRepelling ⟨-1138671875000, 185546875000, 2817378585⟩) : (⟨(-73 / 64), (-291 / 256), (47 / 256), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2134 (h : IntegerParameterRepelling ⟨-1134765625000, 181640625000, 2817378585⟩) : (⟨(-291 / 256), (-145 / 128), (23 / 128), (47 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2135 (h : IntegerParameterRepelling ⟨-1134765625000, 185546875000, 2817378585⟩) : (⟨(-291 / 256), (-145 / 128), (47 / 256), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2136 (h : IntegerParameterRepelling ⟨-1128906250000, 175781250000, 5634757166⟩) : (⟨(-145 / 128), (-9 / 8), (11 / 64), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2137 (h : IntegerParameterRepelling ⟨-1128906250000, 183593750000, 5634757166⟩) : (⟨(-145 / 128), (-9 / 8), (23 / 128), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2138 (h : IntegerParameterRepelling ⟨-1183593750000, 191406250000, 5634757166⟩) : (⟨(-19 / 16), (-151 / 128), (3 / 16), (25 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2139 (h : IntegerParameterRepelling ⟨-1183593750000, 199218750000, 5634757166⟩) : (⟨(-19 / 16), (-151 / 128), (25 / 128), (13 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2140 (h : IntegerParameterRepelling ⟨-1175781250000, 191406250000, 5634757166⟩) : (⟨(-151 / 128), (-75 / 64), (3 / 16), (25 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2141 (h : IntegerParameterRepelling ⟨-1175781250000, 199218750000, 5634757166⟩) : (⟨(-151 / 128), (-75 / 64), (25 / 128), (13 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2142 (h : IntegerParameterRepelling ⟨-1179687500000, 210937500000, 11269514329⟩) : (⟨(-19 / 16), (-75 / 64), (13 / 64), (7 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2143 (h : IntegerParameterRepelling ⟨-1167968750000, 191406250000, 5634757166⟩) : (⟨(-75 / 64), (-149 / 128), (3 / 16), (25 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2144 (h : IntegerParameterRepelling ⟨-1167968750000, 199218750000, 5634757166⟩) : (⟨(-75 / 64), (-149 / 128), (25 / 128), (13 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2145 (h : IntegerParameterRepelling ⟨-1162109375000, 189453125000, 2817378585⟩) : (⟨(-149 / 128), (-297 / 256), (3 / 16), (49 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2146 (h : IntegerParameterRepelling ⟨-1162109375000, 193359375000, 2817378585⟩) : (⟨(-149 / 128), (-297 / 256), (49 / 256), (25 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2147 (h : IntegerParameterRepelling ⟨-1158203125000, 189453125000, 2817378585⟩) : (⟨(-297 / 256), (-37 / 32), (3 / 16), (49 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2148 (h : IntegerParameterRepelling ⟨-1158203125000, 193359375000, 2817378585⟩) : (⟨(-297 / 256), (-37 / 32), (49 / 256), (25 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2149 (h : IntegerParameterRepelling ⟨-1160156250000, 199218750000, 5634757166⟩) : (⟨(-149 / 128), (-37 / 32), (25 / 128), (13 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2150 (h : IntegerParameterRepelling ⟨-1164062500000, 210937500000, 11269514329⟩) : (⟨(-75 / 64), (-37 / 32), (13 / 64), (7 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2151 (h : IntegerParameterRepelling ⟨-1171875000000, 234375000000, 22539028654⟩) : (⟨(-19 / 16), (-37 / 32), (7 / 32), (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2152 (h : IntegerParameterRepelling ⟨-1155273437500, 188476562500, 1408689294⟩) : (⟨(-37 / 32), (-591 / 512), (3 / 16), (97 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2153 (h : ∀ c : ℂ, ‖c - (⟨(-1183 / 1024), (195 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-37 / 32), (-591 / 512), (97 / 512), (49 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1183 / 1024), (195 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2154 (h : IntegerParameterRepelling ⟨-1153320312500, 188476562500, 1408689294⟩) : (⟨(-591 / 512), (-295 / 256), (3 / 16), (97 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2155 (h : ∀ c : ℂ, ‖c - (⟨(-1181 / 1024), (195 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-591 / 512), (-295 / 256), (97 / 512), (49 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1181 / 1024), (195 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2156 (h : IntegerParameterRepelling ⟨-1154296875000, 193359375000, 2817378585⟩) : (⟨(-37 / 32), (-295 / 256), (49 / 256), (25 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2157 (h : ∀ c : ℂ, ‖c - (⟨(-2359 / 2048), (385 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(-295 / 256), (-1179 / 1024), (3 / 16), (193 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-2359 / 2048), (385 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2158 (h : ∀ c : ℂ, ‖c - (⟨(-2359 / 2048), (387 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(-295 / 256), (-1179 / 1024), (193 / 1024), (97 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-2359 / 2048), (387 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2159 (h : ∀ c : ℂ, ‖c - (⟨(-2357 / 2048), (385 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(-1179 / 1024), (-589 / 512), (3 / 16), (193 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-2357 / 2048), (385 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2160 (h : ∀ c : ℂ, ‖c - (⟨(-2357 / 2048), (387 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(-1179 / 1024), (-589 / 512), (193 / 1024), (97 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-2357 / 2048), (387 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2161 (h : IntegerParameterRepelling ⟨-1151367187500, 190429687500, 1408689294⟩) : (⟨(-295 / 256), (-589 / 512), (97 / 512), (49 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2162 (h : ∀ c : ℂ, ‖c - (⟨(-2355 / 2048), (385 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(-589 / 512), (-1177 / 1024), (3 / 16), (193 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-2355 / 2048), (385 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2163 (h : ∀ c : ℂ, ‖c - (⟨(-2355 / 2048), (387 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(-589 / 512), (-1177 / 1024), (193 / 1024), (97 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-2355 / 2048), (387 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2164 (h : ∀ c : ℂ, ‖c - (⟨(-2353 / 2048), (385 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(-1177 / 1024), (-147 / 128), (3 / 16), (193 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-2353 / 2048), (385 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2165 (h : ∀ c : ℂ, ‖c - (⟨(-2353 / 2048), (387 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(-1177 / 1024), (-147 / 128), (193 / 1024), (97 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-2353 / 2048), (387 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2166 (h : ∀ c : ℂ, ‖c - (⟨(-2355 / 2048), (195 / 1024), (659970779397695177407 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((659970779397695177407 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-589 / 512), (-1177 / 1024), (97 / 512), (49 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-2355 / 2048), (195 / 1024), (659970779397695177407 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2167 (h : ∀ c : ℂ, ‖c - (⟨(-2353 / 2048), (195 / 1024), (659970779397695177407 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((659970779397695177407 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-1177 / 1024), (-147 / 128), (97 / 512), (49 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-2353 / 2048), (195 / 1024), (659970779397695177407 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2168 (h : ∀ c : ℂ, ‖c - (⟨(-1179 / 1024), (197 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-295 / 256), (-589 / 512), (49 / 256), (99 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1179 / 1024), (197 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2169 (h : ∀ c : ℂ, ‖c - (⟨(-1179 / 1024), (199 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-295 / 256), (-589 / 512), (99 / 512), (25 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1179 / 1024), (199 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2170 (h : ∀ c : ℂ, ‖c - (⟨(-1177 / 1024), (197 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-589 / 512), (-147 / 128), (49 / 256), (99 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1177 / 1024), (197 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2171 (h : ∀ c : ℂ, ‖c - (⟨(-1177 / 1024), (199 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-589 / 512), (-147 / 128), (99 / 512), (25 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1177 / 1024), (199 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2172 (h : IntegerParameterRepelling ⟨-1154296875000, 197265625000, 2817378585⟩) : (⟨(-37 / 32), (-295 / 256), (25 / 128), (51 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2173 (h : IntegerParameterRepelling ⟨-1154296875000, 201171875000, 2817378585⟩) : (⟨(-37 / 32), (-295 / 256), (51 / 256), (13 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2174 (h : IntegerParameterRepelling ⟨-1150390625000, 197265625000, 2817378585⟩) : (⟨(-295 / 256), (-147 / 128), (25 / 128), (51 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2175 (h : IntegerParameterRepelling ⟨-1150390625000, 201171875000, 2817378585⟩) : (⟨(-295 / 256), (-147 / 128), (51 / 256), (13 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

end Submission.Obl.characteristic_ray_cover_second_quadrant.GlobalParameterCover
