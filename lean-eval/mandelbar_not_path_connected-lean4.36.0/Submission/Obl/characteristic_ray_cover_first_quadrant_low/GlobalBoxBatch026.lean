import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.RegionCover

open Submission.Obl.attachment_periodic_access_height
open Complex Set Filter Topology Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalParameterCover

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalBox3328 (h : ∀ c : ℂ, ‖c - (⟨(20303 / 65536), (28125 / 32768), (41248173712355948589 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((41248173712355948589 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(10151 / 32768), (1269 / 4096), (7031 / 8192), (14063 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(20303 / 65536), (28125 / 32768), (41248173712355948589 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3329 (h : ∀ c : ℂ, ‖c - (⟨(20301 / 65536), (28127 / 32768), (41248173712355948589 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((41248173712355948589 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(5075 / 16384), (10151 / 32768), (14063 / 16384), (879 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(20301 / 65536), (28127 / 32768), (41248173712355948589 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3330 (h : ∀ c : ℂ, ‖c - (⟨(20303 / 65536), (28127 / 32768), (41248173712355948589 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((41248173712355948589 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(10151 / 32768), (1269 / 4096), (14063 / 16384), (879 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(20303 / 65536), (28127 / 32768), (41248173712355948589 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3331 (h : IntegerParameterRepelling ⟨309875488281, 857971191406, 88043084⟩) : (⟨(1269 / 4096), (2539 / 8192), (1757 / 2048), (7029 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3332 (h : IntegerParameterRepelling ⟨309875488281, 858093261719, 88043084⟩) : (⟨(1269 / 4096), (2539 / 8192), (7029 / 8192), (3515 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3333 (h : IntegerParameterRepelling ⟨309997558594, 857971191406, 88043084⟩) : (⟨(2539 / 8192), (635 / 2048), (1757 / 2048), (7029 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3334 (h : IntegerParameterRepelling ⟨309997558594, 858093261719, 88043084⟩) : (⟨(2539 / 8192), (635 / 2048), (7029 / 8192), (3515 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3335 (h : IntegerParameterRepelling ⟨309844970703, 858184814453, 44021544⟩) : (⟨(1269 / 4096), (5077 / 16384), (3515 / 4096), (14061 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3336 (h : IntegerParameterRepelling ⟨309844970703, 858245849609, 44021544⟩) : (⟨(1269 / 4096), (5077 / 16384), (14061 / 16384), (7031 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3337 (h : IntegerParameterRepelling ⟨309906005859, 858184814453, 44021544⟩) : (⟨(5077 / 16384), (2539 / 8192), (3515 / 4096), (14061 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3338 (h : IntegerParameterRepelling ⟨309906005859, 858245849609, 44021544⟩) : (⟨(5077 / 16384), (2539 / 8192), (14061 / 16384), (7031 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3339 (h : ∀ c : ℂ, ‖c - (⟨(20305 / 65536), (28125 / 32768), (41248173712355948589 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((41248173712355948589 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1269 / 4096), (10153 / 32768), (7031 / 8192), (14063 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(20305 / 65536), (28125 / 32768), (41248173712355948589 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3340 (h : ∀ c : ℂ, ‖c - (⟨(20307 / 65536), (28125 / 32768), (41248173712355948589 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((41248173712355948589 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(10153 / 32768), (5077 / 16384), (7031 / 8192), (14063 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(20307 / 65536), (28125 / 32768), (41248173712355948589 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3341 (h : ∀ c : ℂ, ‖c - (⟨(20305 / 65536), (28127 / 32768), (41248173712355948589 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((41248173712355948589 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1269 / 4096), (10153 / 32768), (14063 / 16384), (879 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(20305 / 65536), (28127 / 32768), (41248173712355948589 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3342 (h : ∀ c : ℂ, ‖c - (⟨(20307 / 65536), (28127 / 32768), (41248173712355948589 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((41248173712355948589 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(10153 / 32768), (5077 / 16384), (14063 / 16384), (879 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(20307 / 65536), (28127 / 32768), (41248173712355948589 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3343 (h : IntegerParameterRepelling ⟨309906005859, 858306884766, 44021544⟩) : (⟨(5077 / 16384), (2539 / 8192), (7031 / 8192), (14063 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3344 (h : IntegerParameterRepelling ⟨309906005859, 858367919922, 44021544⟩) : (⟨(5077 / 16384), (2539 / 8192), (14063 / 16384), (879 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3345 (h : IntegerParameterRepelling ⟨309997558594, 858215332031, 88043084⟩) : (⟨(2539 / 8192), (635 / 2048), (3515 / 4096), (7031 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3346 (h : IntegerParameterRepelling ⟨309997558594, 858337402344, 88043084⟩) : (⟨(2539 / 8192), (635 / 2048), (7031 / 8192), (879 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3347 (h : IntegerParameterRepelling ⟨310302734375, 857666015625, 352172326⟩) : (⟨(635 / 2048), (159 / 512), (439 / 512), (1757 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3348 (h : IntegerParameterRepelling ⟨310180664062, 858032226562, 176086165⟩) : (⟨(635 / 2048), (1271 / 4096), (1757 / 2048), (3515 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3349 (h : IntegerParameterRepelling ⟨310180664062, 858276367188, 176086165⟩) : (⟨(635 / 2048), (1271 / 4096), (3515 / 4096), (879 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3350 (h : IntegerParameterRepelling ⟨310424804688, 858032226562, 176086165⟩) : (⟨(1271 / 4096), (159 / 512), (1757 / 2048), (3515 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3351 (h : IntegerParameterRepelling ⟨310424804688, 858276367188, 176086165⟩) : (⟨(1271 / 4096), (159 / 512), (3515 / 4096), (879 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3352 (h : IntegerParameterRepelling ⟨309631347656, 858459472656, 88043084⟩) : (⟨(317 / 1024), (2537 / 8192), (879 / 1024), (7033 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3353 (h : IntegerParameterRepelling ⟨309631347656, 858581542969, 88043084⟩) : (⟨(317 / 1024), (2537 / 8192), (7033 / 8192), (3517 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3354 (h : ∀ c : ℂ, ‖c - (⟨(10149 / 32768), (28129 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(2537 / 8192), (5075 / 16384), (879 / 1024), (14065 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10149 / 32768), (28129 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3355 (h : ∀ c : ℂ, ‖c - (⟨(10149 / 32768), (28131 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(2537 / 8192), (5075 / 16384), (14065 / 16384), (7033 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10149 / 32768), (28131 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3356 (h : ∀ c : ℂ, ‖c - (⟨(10151 / 32768), (28129 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(5075 / 16384), (1269 / 4096), (879 / 1024), (14065 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10151 / 32768), (28129 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3357 (h : ∀ c : ℂ, ‖c - (⟨(10151 / 32768), (28131 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(5075 / 16384), (1269 / 4096), (14065 / 16384), (7033 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10151 / 32768), (28131 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3358 (h : ∀ c : ℂ, ‖c - (⟨(10149 / 32768), (28133 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(2537 / 8192), (5075 / 16384), (7033 / 8192), (14067 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10149 / 32768), (28133 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3359 (h : ∀ c : ℂ, ‖c - (⟨(10149 / 32768), (28135 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(2537 / 8192), (5075 / 16384), (14067 / 16384), (3517 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10149 / 32768), (28135 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3360 (h : ∀ c : ℂ, ‖c - (⟨(10151 / 32768), (28133 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(5075 / 16384), (1269 / 4096), (7033 / 8192), (14067 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10151 / 32768), (28133 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3361 (h : ∀ c : ℂ, ‖c - (⟨(10151 / 32768), (28135 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(5075 / 16384), (1269 / 4096), (14067 / 16384), (3517 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10151 / 32768), (28135 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3362 (h : IntegerParameterRepelling ⟨309631347656, 858703613281, 88043084⟩) : (⟨(317 / 1024), (2537 / 8192), (3517 / 4096), (7035 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3363 (h : IntegerParameterRepelling ⟨309631347656, 858825683594, 88043084⟩) : (⟨(317 / 1024), (2537 / 8192), (7035 / 8192), (1759 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3364 (h : IntegerParameterRepelling ⟨309753417969, 858703613281, 88043084⟩) : (⟨(2537 / 8192), (1269 / 4096), (3517 / 4096), (7035 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3365 (h : IntegerParameterRepelling ⟨309753417969, 858825683594, 88043084⟩) : (⟨(2537 / 8192), (1269 / 4096), (7035 / 8192), (1759 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3366 (h : ∀ c : ℂ, ‖c - (⟨(20305 / 65536), (28129 / 32768), (41248173712355948589 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((41248173712355948589 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1269 / 4096), (10153 / 32768), (879 / 1024), (14065 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(20305 / 65536), (28129 / 32768), (41248173712355948589 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3367 (h : ∀ c : ℂ, ‖c - (⟨(20307 / 65536), (28129 / 32768), (41248173712355948589 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((41248173712355948589 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(10153 / 32768), (5077 / 16384), (879 / 1024), (14065 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(20307 / 65536), (28129 / 32768), (41248173712355948589 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3368 (h : ∀ c : ℂ, ‖c - (⟨(10153 / 32768), (28131 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1269 / 4096), (5077 / 16384), (14065 / 16384), (7033 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10153 / 32768), (28131 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3369 (h : ∀ c : ℂ, ‖c - (⟨(20309 / 65536), (28129 / 32768), (41248173712355948589 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((41248173712355948589 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(5077 / 16384), (10155 / 32768), (879 / 1024), (14065 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(20309 / 65536), (28129 / 32768), (41248173712355948589 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3370 (h : ∀ c : ℂ, ‖c - (⟨(20311 / 65536), (28129 / 32768), (41248173712355948589 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((41248173712355948589 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(10155 / 32768), (2539 / 8192), (879 / 1024), (14065 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(20311 / 65536), (28129 / 32768), (41248173712355948589 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3371 (h : ∀ c : ℂ, ‖c - (⟨(20309 / 65536), (28131 / 32768), (41248173712355948589 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((41248173712355948589 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(5077 / 16384), (10155 / 32768), (14065 / 16384), (7033 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(20309 / 65536), (28131 / 32768), (41248173712355948589 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3372 (h : ∀ c : ℂ, ‖c - (⟨(20311 / 65536), (28131 / 32768), (41248173712355948589 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((41248173712355948589 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(10155 / 32768), (2539 / 8192), (14065 / 16384), (7033 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(20311 / 65536), (28131 / 32768), (41248173712355948589 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3373 (h : ∀ c : ℂ, ‖c - (⟨(10153 / 32768), (28133 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1269 / 4096), (5077 / 16384), (7033 / 8192), (14067 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10153 / 32768), (28133 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3374 (h : ∀ c : ℂ, ‖c - (⟨(10153 / 32768), (28135 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1269 / 4096), (5077 / 16384), (14067 / 16384), (3517 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10153 / 32768), (28135 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3375 (h : ∀ c : ℂ, ‖c - (⟨(10155 / 32768), (28133 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(5077 / 16384), (2539 / 8192), (7033 / 8192), (14067 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10155 / 32768), (28133 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3376 (h : ∀ c : ℂ, ‖c - (⟨(10155 / 32768), (28135 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(5077 / 16384), (2539 / 8192), (14067 / 16384), (3517 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10155 / 32768), (28135 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3377 (h : IntegerParameterRepelling ⟨309967041016, 858428955078, 44021544⟩) : (⟨(2539 / 8192), (5079 / 16384), (879 / 1024), (14065 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3378 (h : IntegerParameterRepelling ⟨309967041016, 858489990234, 44021544⟩) : (⟨(2539 / 8192), (5079 / 16384), (14065 / 16384), (7033 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3379 (h : IntegerParameterRepelling ⟨310028076172, 858428955078, 44021544⟩) : (⟨(5079 / 16384), (635 / 2048), (879 / 1024), (14065 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3380 (h : IntegerParameterRepelling ⟨310028076172, 858489990234, 44021544⟩) : (⟨(5079 / 16384), (635 / 2048), (14065 / 16384), (7033 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3381 (h : IntegerParameterRepelling ⟨309967041016, 858551025391, 44021544⟩) : (⟨(2539 / 8192), (5079 / 16384), (7033 / 8192), (14067 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3382 (h : ∀ c : ℂ, ‖c - (⟨(10157 / 32768), (28135 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(2539 / 8192), (5079 / 16384), (14067 / 16384), (3517 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10157 / 32768), (28135 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3383 (h : IntegerParameterRepelling ⟨310028076172, 858551025391, 44021544⟩) : (⟨(5079 / 16384), (635 / 2048), (7033 / 8192), (14067 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3384 (h : IntegerParameterRepelling ⟨310028076172, 858612060547, 44021544⟩) : (⟨(5079 / 16384), (635 / 2048), (14067 / 16384), (3517 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3385 (h : ∀ c : ℂ, ‖c - (⟨(10153 / 32768), (28137 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1269 / 4096), (5077 / 16384), (3517 / 4096), (14069 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10153 / 32768), (28137 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3386 (h : ∀ c : ℂ, ‖c - (⟨(10153 / 32768), (28139 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1269 / 4096), (5077 / 16384), (14069 / 16384), (7035 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10153 / 32768), (28139 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3387 (h : ∀ c : ℂ, ‖c - (⟨(10155 / 32768), (28137 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(5077 / 16384), (2539 / 8192), (3517 / 4096), (14069 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10155 / 32768), (28137 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3388 (h : ∀ c : ℂ, ‖c - (⟨(10155 / 32768), (28139 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(5077 / 16384), (2539 / 8192), (14069 / 16384), (7035 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10155 / 32768), (28139 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3389 (h : ∀ c : ℂ, ‖c - (⟨(10153 / 32768), (28141 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1269 / 4096), (5077 / 16384), (7035 / 8192), (14071 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10153 / 32768), (28141 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3390 (h : ∀ c : ℂ, ‖c - (⟨(10153 / 32768), (28143 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1269 / 4096), (5077 / 16384), (14071 / 16384), (1759 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10153 / 32768), (28143 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3391 (h : ∀ c : ℂ, ‖c - (⟨(10155 / 32768), (28141 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(5077 / 16384), (2539 / 8192), (7035 / 8192), (14071 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10155 / 32768), (28141 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3392 (h : ∀ c : ℂ, ‖c - (⟨(10155 / 32768), (28143 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(5077 / 16384), (2539 / 8192), (14071 / 16384), (1759 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10155 / 32768), (28143 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3393 (h : ∀ c : ℂ, ‖c - (⟨(10157 / 32768), (28137 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(2539 / 8192), (5079 / 16384), (3517 / 4096), (14069 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10157 / 32768), (28137 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3394 (h : ∀ c : ℂ, ‖c - (⟨(10157 / 32768), (28139 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(2539 / 8192), (5079 / 16384), (14069 / 16384), (7035 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10157 / 32768), (28139 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3395 (h : ∀ c : ℂ, ‖c - (⟨(10159 / 32768), (28137 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(5079 / 16384), (635 / 2048), (3517 / 4096), (14069 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10159 / 32768), (28137 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3396 (h : ∀ c : ℂ, ‖c - (⟨(10159 / 32768), (28139 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(5079 / 16384), (635 / 2048), (14069 / 16384), (7035 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10159 / 32768), (28139 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3397 (h : ∀ c : ℂ, ‖c - (⟨(10157 / 32768), (28141 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(2539 / 8192), (5079 / 16384), (7035 / 8192), (14071 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10157 / 32768), (28141 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3398 (h : ∀ c : ℂ, ‖c - (⟨(10157 / 32768), (28143 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(2539 / 8192), (5079 / 16384), (14071 / 16384), (1759 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10157 / 32768), (28143 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3399 (h : ∀ c : ℂ, ‖c - (⟨(10159 / 32768), (28141 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(5079 / 16384), (635 / 2048), (7035 / 8192), (14071 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10159 / 32768), (28141 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3400 (h : ∀ c : ℂ, ‖c - (⟨(10159 / 32768), (28143 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(5079 / 16384), (635 / 2048), (14071 / 16384), (1759 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10159 / 32768), (28143 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3401 (h : IntegerParameterRepelling ⟨309692382812, 859008789062, 176086165⟩) : (⟨(317 / 1024), (1269 / 4096), (1759 / 2048), (3519 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3402 (h : IntegerParameterRepelling ⟨309692382812, 859252929688, 176086165⟩) : (⟨(317 / 1024), (1269 / 4096), (3519 / 4096), (55 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3403 (h : IntegerParameterRepelling ⟨309875488281, 858947753906, 88043084⟩) : (⟨(1269 / 4096), (2539 / 8192), (1759 / 2048), (7037 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3404 (h : IntegerParameterRepelling ⟨309875488281, 859069824219, 88043084⟩) : (⟨(1269 / 4096), (2539 / 8192), (7037 / 8192), (3519 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3405 (h : ∀ c : ℂ, ‖c - (⟨(10157 / 32768), (28145 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(2539 / 8192), (5079 / 16384), (1759 / 2048), (14073 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10157 / 32768), (28145 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3406 (h : ∀ c : ℂ, ‖c - (⟨(10157 / 32768), (28147 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(2539 / 8192), (5079 / 16384), (14073 / 16384), (7037 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10157 / 32768), (28147 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3407 (h : ∀ c : ℂ, ‖c - (⟨(10159 / 32768), (28145 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(5079 / 16384), (635 / 2048), (1759 / 2048), (14073 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10159 / 32768), (28145 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3408 (h : ∀ c : ℂ, ‖c - (⟨(10159 / 32768), (28147 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(5079 / 16384), (635 / 2048), (14073 / 16384), (7037 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10159 / 32768), (28147 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3409 (h : ∀ c : ℂ, ‖c - (⟨(10157 / 32768), (28149 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(2539 / 8192), (5079 / 16384), (7037 / 8192), (14075 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10157 / 32768), (28149 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3410 (h : ∀ c : ℂ, ‖c - (⟨(10157 / 32768), (28151 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(2539 / 8192), (5079 / 16384), (14075 / 16384), (3519 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10157 / 32768), (28151 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3411 (h : ∀ c : ℂ, ‖c - (⟨(10159 / 32768), (28149 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(5079 / 16384), (635 / 2048), (7037 / 8192), (14075 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10159 / 32768), (28149 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3412 (h : ∀ c : ℂ, ‖c - (⟨(10159 / 32768), (28151 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(5079 / 16384), (635 / 2048), (14075 / 16384), (3519 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10159 / 32768), (28151 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3413 (h : IntegerParameterRepelling ⟨309936523438, 859252929688, 176086165⟩) : (⟨(1269 / 4096), (635 / 2048), (3519 / 4096), (55 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3414 (h : IntegerParameterRepelling ⟨310119628906, 858459472656, 88043084⟩) : (⟨(635 / 2048), (2541 / 8192), (879 / 1024), (7033 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3415 (h : IntegerParameterRepelling ⟨310119628906, 858581542969, 88043084⟩) : (⟨(635 / 2048), (2541 / 8192), (7033 / 8192), (3517 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3416 (h : IntegerParameterRepelling ⟨310241699219, 858459472656, 88043084⟩) : (⟨(2541 / 8192), (1271 / 4096), (879 / 1024), (7033 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3417 (h : IntegerParameterRepelling ⟨310241699219, 858581542969, 88043084⟩) : (⟨(2541 / 8192), (1271 / 4096), (7033 / 8192), (3517 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3418 (h : IntegerParameterRepelling ⟨310119628906, 858703613281, 88043084⟩) : (⟨(635 / 2048), (2541 / 8192), (3517 / 4096), (7035 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3419 (h : ∀ c : ℂ, ‖c - (⟨(10161 / 32768), (28141 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(635 / 2048), (5081 / 16384), (7035 / 8192), (14071 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10161 / 32768), (28141 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3420 (h : ∀ c : ℂ, ‖c - (⟨(10161 / 32768), (28143 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(635 / 2048), (5081 / 16384), (14071 / 16384), (1759 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10161 / 32768), (28143 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3421 (h : IntegerParameterRepelling ⟨310150146484, 858795166016, 44021544⟩) : (⟨(5081 / 16384), (2541 / 8192), (7035 / 8192), (14071 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3422 (h : ∀ c : ℂ, ‖c - (⟨(10163 / 32768), (28143 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(5081 / 16384), (2541 / 8192), (14071 / 16384), (1759 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10163 / 32768), (28143 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3423 (h : IntegerParameterRepelling ⟨310241699219, 858703613281, 88043084⟩) : (⟨(2541 / 8192), (1271 / 4096), (3517 / 4096), (7035 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3424 (h : IntegerParameterRepelling ⟨310241699219, 858825683594, 88043084⟩) : (⟨(2541 / 8192), (1271 / 4096), (7035 / 8192), (1759 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3425 (h : IntegerParameterRepelling ⟨310424804688, 858520507812, 176086165⟩) : (⟨(1271 / 4096), (159 / 512), (879 / 1024), (3517 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3426 (h : IntegerParameterRepelling ⟨310424804688, 858764648438, 176086165⟩) : (⟨(1271 / 4096), (159 / 512), (3517 / 4096), (1759 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3427 (h : ∀ c : ℂ, ‖c - (⟨(10161 / 32768), (28145 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(635 / 2048), (5081 / 16384), (1759 / 2048), (14073 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10161 / 32768), (28145 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3428 (h : ∀ c : ℂ, ‖c - (⟨(10161 / 32768), (28147 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(635 / 2048), (5081 / 16384), (14073 / 16384), (7037 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10161 / 32768), (28147 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3429 (h : ∀ c : ℂ, ‖c - (⟨(10163 / 32768), (28145 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(5081 / 16384), (2541 / 8192), (1759 / 2048), (14073 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10163 / 32768), (28145 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3430 (h : ∀ c : ℂ, ‖c - (⟨(10163 / 32768), (28147 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(5081 / 16384), (2541 / 8192), (14073 / 16384), (7037 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10163 / 32768), (28147 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3431 (h : ∀ c : ℂ, ‖c - (⟨(10161 / 32768), (28149 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(635 / 2048), (5081 / 16384), (7037 / 8192), (14075 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10161 / 32768), (28149 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3432 (h : ∀ c : ℂ, ‖c - (⟨(10161 / 32768), (28151 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(635 / 2048), (5081 / 16384), (14075 / 16384), (3519 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10161 / 32768), (28151 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3433 (h : ∀ c : ℂ, ‖c - (⟨(10163 / 32768), (28149 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(5081 / 16384), (2541 / 8192), (7037 / 8192), (14075 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10163 / 32768), (28149 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3434 (h : ∀ c : ℂ, ‖c - (⟨(10163 / 32768), (28151 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(5081 / 16384), (2541 / 8192), (14075 / 16384), (3519 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10163 / 32768), (28151 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3435 (h : ∀ c : ℂ, ‖c - (⟨(10165 / 32768), (28145 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(2541 / 8192), (5083 / 16384), (1759 / 2048), (14073 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10165 / 32768), (28145 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3436 (h : ∀ c : ℂ, ‖c - (⟨(10165 / 32768), (28147 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(2541 / 8192), (5083 / 16384), (14073 / 16384), (7037 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10165 / 32768), (28147 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3437 (h : IntegerParameterRepelling ⟨310272216797, 858917236328, 44021544⟩) : (⟨(5083 / 16384), (1271 / 4096), (1759 / 2048), (14073 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3438 (h : ∀ c : ℂ, ‖c - (⟨(10167 / 32768), (28147 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(5083 / 16384), (1271 / 4096), (14073 / 16384), (7037 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10167 / 32768), (28147 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3439 (h : ∀ c : ℂ, ‖c - (⟨(10165 / 32768), (28149 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(2541 / 8192), (5083 / 16384), (7037 / 8192), (14075 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10165 / 32768), (28149 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3440 (h : ∀ c : ℂ, ‖c - (⟨(10165 / 32768), (28151 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(2541 / 8192), (5083 / 16384), (14075 / 16384), (3519 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10165 / 32768), (28151 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3441 (h : ∀ c : ℂ, ‖c - (⟨(10167 / 32768), (28149 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(5083 / 16384), (1271 / 4096), (7037 / 8192), (14075 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10167 / 32768), (28149 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3442 (h : ∀ c : ℂ, ‖c - (⟨(10167 / 32768), (28151 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(5083 / 16384), (1271 / 4096), (14075 / 16384), (3519 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10167 / 32768), (28151 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3443 (h : ∀ c : ℂ, ‖c - (⟨(10161 / 32768), (28153 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(635 / 2048), (5081 / 16384), (3519 / 4096), (14077 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10161 / 32768), (28153 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3444 (h : ∀ c : ℂ, ‖c - (⟨(10161 / 32768), (28155 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(635 / 2048), (5081 / 16384), (14077 / 16384), (7039 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10161 / 32768), (28155 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3445 (h : ∀ c : ℂ, ‖c - (⟨(10163 / 32768), (28153 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(5081 / 16384), (2541 / 8192), (3519 / 4096), (14077 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10163 / 32768), (28153 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3446 (h : ∀ c : ℂ, ‖c - (⟨(10163 / 32768), (28155 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(5081 / 16384), (2541 / 8192), (14077 / 16384), (7039 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10163 / 32768), (28155 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3447 (h : IntegerParameterRepelling ⟨310119628906, 859313964844, 88043084⟩) : (⟨(635 / 2048), (2541 / 8192), (7039 / 8192), (55 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3448 (h : ∀ c : ℂ, ‖c - (⟨(10165 / 32768), (28153 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(2541 / 8192), (5083 / 16384), (3519 / 4096), (14077 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10165 / 32768), (28153 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3449 (h : ∀ c : ℂ, ‖c - (⟨(10165 / 32768), (28155 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(2541 / 8192), (5083 / 16384), (14077 / 16384), (7039 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10165 / 32768), (28155 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3450 (h : ∀ c : ℂ, ‖c - (⟨(10167 / 32768), (28153 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(5083 / 16384), (1271 / 4096), (3519 / 4096), (14077 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10167 / 32768), (28153 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3451 (h : ∀ c : ℂ, ‖c - (⟨(10167 / 32768), (28155 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(5083 / 16384), (1271 / 4096), (14077 / 16384), (7039 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10167 / 32768), (28155 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3452 (h : ∀ c : ℂ, ‖c - (⟨(10165 / 32768), (28157 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(2541 / 8192), (5083 / 16384), (7039 / 8192), (14079 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10165 / 32768), (28157 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3453 (h : ∀ c : ℂ, ‖c - (⟨(10165 / 32768), (28159 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(2541 / 8192), (5083 / 16384), (14079 / 16384), (55 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10165 / 32768), (28159 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3454 (h : ∀ c : ℂ, ‖c - (⟨(10167 / 32768), (28157 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(5083 / 16384), (1271 / 4096), (7039 / 8192), (14079 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10167 / 32768), (28157 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3455 (h : ∀ c : ℂ, ‖c - (⟨(10167 / 32768), (28159 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(5083 / 16384), (1271 / 4096), (14079 / 16384), (55 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(10167 / 32768), (28159 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

end Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalParameterCover
