import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalParameterCover

open Submission.Obl.relative_characteristic_wake Submission.Obl.localized_attachment_neutral_data
open Complex Set Filter Topology Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalParameterCover

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalBox4352 (h : IntegerParameterRepelling ⟨453857421875, 1151611328125, 352172326⟩) : (⟨(929 / 2048), (465 / 1024), (1179 / 1024), (2359 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4353 (h : IntegerParameterRepelling ⟨453857421875, 1152099609375, 352172326⟩) : (⟨(929 / 2048), (465 / 1024), (2359 / 2048), (295 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4354 (h : ∀ c : ℂ, ‖c - (⟨(7441 / 16384), (18849 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(465 / 1024), (3721 / 8192), (589 / 512), (9425 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7441 / 16384), (18849 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4355 (h : ∀ c : ℂ, ‖c - (⟨(7441 / 16384), (18851 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(465 / 1024), (3721 / 8192), (9425 / 8192), (4713 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7441 / 16384), (18851 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4356 (h : ∀ c : ℂ, ‖c - (⟨(7443 / 16384), (18849 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(3721 / 8192), (1861 / 4096), (589 / 512), (9425 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7443 / 16384), (18849 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4357 (h : ∀ c : ℂ, ‖c - (⟨(7443 / 16384), (18851 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(3721 / 8192), (1861 / 4096), (9425 / 8192), (4713 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7443 / 16384), (18851 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4358 (h : ∀ c : ℂ, ‖c - (⟨(7441 / 16384), (18853 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(465 / 1024), (3721 / 8192), (4713 / 4096), (9427 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7441 / 16384), (18853 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4359 (h : ∀ c : ℂ, ‖c - (⟨(7441 / 16384), (18855 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(465 / 1024), (3721 / 8192), (9427 / 8192), (2357 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7441 / 16384), (18855 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4360 (h : ∀ c : ℂ, ‖c - (⟨(7443 / 16384), (18853 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(3721 / 8192), (1861 / 4096), (4713 / 4096), (9427 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7443 / 16384), (18853 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4361 (h : ∀ c : ℂ, ‖c - (⟨(7443 / 16384), (18855 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(3721 / 8192), (1861 / 4096), (9427 / 8192), (2357 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7443 / 16384), (18855 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4362 (h : ∀ c : ℂ, ‖c - (⟨(7445 / 16384), (18849 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(1861 / 4096), (3723 / 8192), (589 / 512), (9425 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7445 / 16384), (18849 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4363 (h : ∀ c : ℂ, ‖c - (⟨(7445 / 16384), (18851 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(1861 / 4096), (3723 / 8192), (9425 / 8192), (4713 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7445 / 16384), (18851 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4364 (h : ∀ c : ℂ, ‖c - (⟨(7447 / 16384), (9425 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(3723 / 8192), (931 / 2048), (589 / 512), (4713 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7447 / 16384), (9425 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4365 (h : ∀ c : ℂ, ‖c - (⟨(7445 / 16384), (18853 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(1861 / 4096), (3723 / 8192), (4713 / 4096), (9427 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7445 / 16384), (18853 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4366 (h : ∀ c : ℂ, ‖c - (⟨(7445 / 16384), (18855 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(1861 / 4096), (3723 / 8192), (9427 / 8192), (2357 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7445 / 16384), (18855 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4367 (h : ∀ c : ℂ, ‖c - (⟨(7447 / 16384), (18853 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(3723 / 8192), (931 / 2048), (4713 / 4096), (9427 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7447 / 16384), (18853 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4368 (h : ∀ c : ℂ, ‖c - (⟨(7447 / 16384), (18855 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(3723 / 8192), (931 / 2048), (9427 / 8192), (2357 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7447 / 16384), (18855 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4369 (h : IntegerParameterRepelling ⟨454223632812, 1151000976562, 176086165⟩) : (⟨(465 / 1024), (1861 / 4096), (2357 / 2048), (4715 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4370 (h : IntegerParameterRepelling ⟨454223632812, 1151245117188, 176086165⟩) : (⟨(465 / 1024), (1861 / 4096), (4715 / 4096), (1179 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4371 (h : IntegerParameterRepelling ⟨454467773438, 1151000976562, 176086165⟩) : (⟨(1861 / 4096), (931 / 2048), (2357 / 2048), (4715 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4372 (h : IntegerParameterRepelling ⟨454467773438, 1151245117188, 176086165⟩) : (⟨(1861 / 4096), (931 / 2048), (4715 / 4096), (1179 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4373 (h : ∀ c : ℂ, ‖c - (⟨(7449 / 16384), (9425 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(931 / 2048), (3725 / 8192), (589 / 512), (4713 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7449 / 16384), (9425 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4374 (h : ∀ c : ℂ, ‖c - (⟨(7451 / 16384), (9425 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(3725 / 8192), (1863 / 4096), (589 / 512), (4713 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7451 / 16384), (9425 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4375 (h : ∀ c : ℂ, ‖c - (⟨(7449 / 16384), (9427 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(931 / 2048), (3725 / 8192), (4713 / 4096), (2357 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7449 / 16384), (9427 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4376 (h : ∀ c : ℂ, ‖c - (⟨(7451 / 16384), (9427 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(3725 / 8192), (1863 / 4096), (4713 / 4096), (2357 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7451 / 16384), (9427 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4377 (h : ∀ c : ℂ, ‖c - (⟨(3727 / 8192), (9425 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1863 / 4096), (233 / 512), (589 / 512), (4713 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(3727 / 8192), (9425 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4378 (h : ∀ c : ℂ, ‖c - (⟨(7453 / 16384), (9427 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1863 / 4096), (3727 / 8192), (4713 / 4096), (2357 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7453 / 16384), (9427 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4379 (h : ∀ c : ℂ, ‖c - (⟨(7455 / 16384), (9427 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(3727 / 8192), (233 / 512), (4713 / 4096), (2357 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7455 / 16384), (9427 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4380 (h : IntegerParameterRepelling ⟨454711914062, 1151000976562, 176086165⟩) : (⟨(931 / 2048), (1863 / 4096), (2357 / 2048), (4715 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4381 (h : IntegerParameterRepelling ⟨454711914062, 1151245117188, 176086165⟩) : (⟨(931 / 2048), (1863 / 4096), (4715 / 4096), (1179 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4382 (h : IntegerParameterRepelling ⟨454956054688, 1151000976562, 176086165⟩) : (⟨(1863 / 4096), (233 / 512), (2357 / 2048), (4715 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4383 (h : IntegerParameterRepelling ⟨454956054688, 1151245117188, 176086165⟩) : (⟨(1863 / 4096), (233 / 512), (4715 / 4096), (1179 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4384 (h : IntegerParameterRepelling ⟨454345703125, 1151611328125, 352172326⟩) : (⟨(465 / 1024), (931 / 2048), (1179 / 1024), (2359 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4385 (h : IntegerParameterRepelling ⟨454345703125, 1152099609375, 352172326⟩) : (⟨(465 / 1024), (931 / 2048), (2359 / 2048), (295 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4386 (h : IntegerParameterRepelling ⟨454833984375, 1151611328125, 352172326⟩) : (⟨(931 / 2048), (233 / 512), (1179 / 1024), (2359 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4387 (h : IntegerParameterRepelling ⟨454833984375, 1152099609375, 352172326⟩) : (⟨(931 / 2048), (233 / 512), (2359 / 2048), (295 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4388 (h : IntegerParameterRepelling ⟨455566406250, 1148925781250, 704344649⟩) : (⟨(233 / 512), (467 / 1024), (147 / 128), (1177 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4389 (h : IntegerParameterRepelling ⟨455322265625, 1149658203125, 352172326⟩) : (⟨(233 / 512), (933 / 2048), (1177 / 1024), (2355 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4390 (h : ∀ c : ℂ, ‖c - (⟨(3729 / 8192), (9421 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(233 / 512), (1865 / 4096), (2355 / 2048), (4711 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(3729 / 8192), (9421 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4391 (h : ∀ c : ℂ, ‖c - (⟨(3729 / 8192), (9423 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(233 / 512), (1865 / 4096), (4711 / 4096), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(3729 / 8192), (9423 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4392 (h : ∀ c : ℂ, ‖c - (⟨(3731 / 8192), (9421 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1865 / 4096), (933 / 2048), (2355 / 2048), (4711 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(3731 / 8192), (9421 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4393 (h : ∀ c : ℂ, ‖c - (⟨(3731 / 8192), (9423 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1865 / 4096), (933 / 2048), (4711 / 4096), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(3731 / 8192), (9423 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4394 (h : IntegerParameterRepelling ⟨455810546875, 1149658203125, 352172326⟩) : (⟨(933 / 2048), (467 / 1024), (1177 / 1024), (2355 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4395 (h : ∀ c : ℂ, ‖c - (⟨(3733 / 8192), (9421 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(933 / 2048), (1867 / 4096), (2355 / 2048), (4711 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(3733 / 8192), (9421 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4396 (h : ∀ c : ℂ, ‖c - (⟨(3733 / 8192), (9423 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(933 / 2048), (1867 / 4096), (4711 / 4096), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(3733 / 8192), (9423 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4397 (h : ∀ c : ℂ, ‖c - (⟨(3735 / 8192), (4711 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1867 / 4096), (467 / 1024), (2355 / 2048), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(3735 / 8192), (4711 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4398 (h : IntegerParameterRepelling ⟨456542968750, 1148925781250, 704344649⟩) : (⟨(467 / 1024), (117 / 256), (147 / 128), (1177 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4399 (h : ∀ c : ℂ, ‖c - (⟨(1869 / 4096), (4709 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(467 / 1024), (935 / 2048), (1177 / 1024), (2355 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1869 / 4096), (4709 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4400 (h : ∀ c : ℂ, ‖c - (⟨(3737 / 8192), (4711 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(467 / 1024), (1869 / 4096), (2355 / 2048), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(3737 / 8192), (4711 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4401 (h : ∀ c : ℂ, ‖c - (⟨(3739 / 8192), (4711 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1869 / 4096), (935 / 2048), (2355 / 2048), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(3739 / 8192), (4711 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4402 (h : ∀ c : ℂ, ‖c - (⟨(1871 / 4096), (4709 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(935 / 2048), (117 / 256), (1177 / 1024), (2355 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1871 / 4096), (4709 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4403 (h : ∀ c : ℂ, ‖c - (⟨(1871 / 4096), (4711 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(935 / 2048), (117 / 256), (2355 / 2048), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1871 / 4096), (4711 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4404 (h : ∀ c : ℂ, ‖c - (⟨(3729 / 8192), (9425 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(233 / 512), (1865 / 4096), (589 / 512), (4713 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(3729 / 8192), (9425 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4405 (h : ∀ c : ℂ, ‖c - (⟨(3729 / 8192), (9427 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(233 / 512), (1865 / 4096), (4713 / 4096), (2357 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(3729 / 8192), (9427 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4406 (h : ∀ c : ℂ, ‖c - (⟨(3731 / 8192), (9425 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1865 / 4096), (933 / 2048), (589 / 512), (4713 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(3731 / 8192), (9425 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4407 (h : ∀ c : ℂ, ‖c - (⟨(3731 / 8192), (9427 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1865 / 4096), (933 / 2048), (4713 / 4096), (2357 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(3731 / 8192), (9427 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4408 (h : IntegerParameterRepelling ⟨455200195312, 1151000976562, 176086165⟩) : (⟨(233 / 512), (1865 / 4096), (2357 / 2048), (4715 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4409 (h : IntegerParameterRepelling ⟨455200195312, 1151245117188, 176086165⟩) : (⟨(233 / 512), (1865 / 4096), (4715 / 4096), (1179 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4410 (h : ∀ c : ℂ, ‖c - (⟨(3731 / 8192), (9429 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1865 / 4096), (933 / 2048), (2357 / 2048), (4715 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(3731 / 8192), (9429 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4411 (h : IntegerParameterRepelling ⟨455444335938, 1151245117188, 176086165⟩) : (⟨(1865 / 4096), (933 / 2048), (4715 / 4096), (1179 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4412 (h : ∀ c : ℂ, ‖c - (⟨(3733 / 8192), (9425 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(933 / 2048), (1867 / 4096), (589 / 512), (4713 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(3733 / 8192), (9425 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4413 (h : ∀ c : ℂ, ‖c - (⟨(3733 / 8192), (9427 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(933 / 2048), (1867 / 4096), (4713 / 4096), (2357 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(3733 / 8192), (9427 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4414 (h : ∀ c : ℂ, ‖c - (⟨(3735 / 8192), (9425 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1867 / 4096), (467 / 1024), (589 / 512), (4713 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(3735 / 8192), (9425 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4415 (h : ∀ c : ℂ, ‖c - (⟨(3735 / 8192), (9427 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1867 / 4096), (467 / 1024), (4713 / 4096), (2357 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(3735 / 8192), (9427 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4416 (h : ∀ c : ℂ, ‖c - (⟨(3733 / 8192), (9429 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(933 / 2048), (1867 / 4096), (2357 / 2048), (4715 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(3733 / 8192), (9429 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4417 (h : ∀ c : ℂ, ‖c - (⟨(3733 / 8192), (9431 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(933 / 2048), (1867 / 4096), (4715 / 4096), (1179 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(3733 / 8192), (9431 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4418 (h : ∀ c : ℂ, ‖c - (⟨(3735 / 8192), (9429 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1867 / 4096), (467 / 1024), (2357 / 2048), (4715 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(3735 / 8192), (9429 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4419 (h : ∀ c : ℂ, ‖c - (⟨(3735 / 8192), (9431 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1867 / 4096), (467 / 1024), (4715 / 4096), (1179 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(3735 / 8192), (9431 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4420 (h : IntegerParameterRepelling ⟨455322265625, 1151611328125, 352172326⟩) : (⟨(233 / 512), (933 / 2048), (1179 / 1024), (2359 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4421 (h : IntegerParameterRepelling ⟨455322265625, 1152099609375, 352172326⟩) : (⟨(233 / 512), (933 / 2048), (2359 / 2048), (295 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4422 (h : IntegerParameterRepelling ⟨455810546875, 1151611328125, 352172326⟩) : (⟨(933 / 2048), (467 / 1024), (1179 / 1024), (2359 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4423 (h : IntegerParameterRepelling ⟨455810546875, 1152099609375, 352172326⟩) : (⟨(933 / 2048), (467 / 1024), (2359 / 2048), (295 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4424 (h : ∀ c : ℂ, ‖c - (⟨(3737 / 8192), (9425 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(467 / 1024), (1869 / 4096), (589 / 512), (4713 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(3737 / 8192), (9425 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4425 (h : ∀ c : ℂ, ‖c - (⟨(3737 / 8192), (9427 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(467 / 1024), (1869 / 4096), (4713 / 4096), (2357 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(3737 / 8192), (9427 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4426 (h : ∀ c : ℂ, ‖c - (⟨(3739 / 8192), (4713 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1869 / 4096), (935 / 2048), (589 / 512), (2357 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(3739 / 8192), (4713 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4427 (h : ∀ c : ℂ, ‖c - (⟨(3737 / 8192), (9429 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(467 / 1024), (1869 / 4096), (2357 / 2048), (4715 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(3737 / 8192), (9429 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4428 (h : ∀ c : ℂ, ‖c - (⟨(3737 / 8192), (9431 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(467 / 1024), (1869 / 4096), (4715 / 4096), (1179 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(3737 / 8192), (9431 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4429 (h : ∀ c : ℂ, ‖c - (⟨(3739 / 8192), (4715 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1869 / 4096), (935 / 2048), (2357 / 2048), (1179 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(3739 / 8192), (4715 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4430 (h : ∀ c : ℂ, ‖c - (⟨(1871 / 4096), (4713 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(935 / 2048), (117 / 256), (589 / 512), (2357 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1871 / 4096), (4713 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4431 (h : ∀ c : ℂ, ‖c - (⟨(1871 / 4096), (4715 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(935 / 2048), (117 / 256), (2357 / 2048), (1179 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1871 / 4096), (4715 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4432 (h : ∀ c : ℂ, ‖c - (⟨(3737 / 8192), (9433 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(467 / 1024), (1869 / 4096), (1179 / 1024), (4717 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(3737 / 8192), (9433 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4433 (h : ∀ c : ℂ, ‖c - (⟨(3737 / 8192), (9435 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(467 / 1024), (1869 / 4096), (4717 / 4096), (2359 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(3737 / 8192), (9435 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4434 (h : ∀ c : ℂ, ‖c - (⟨(3739 / 8192), (9433 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1869 / 4096), (935 / 2048), (1179 / 1024), (4717 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(3739 / 8192), (9433 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4435 (h : ∀ c : ℂ, ‖c - (⟨(3739 / 8192), (9435 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1869 / 4096), (935 / 2048), (4717 / 4096), (2359 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(3739 / 8192), (9435 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4436 (h : IntegerParameterRepelling ⟨456298828125, 1152099609375, 352172326⟩) : (⟨(467 / 1024), (935 / 2048), (2359 / 2048), (295 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4437 (h : ∀ c : ℂ, ‖c - (⟨(3741 / 8192), (4717 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(935 / 2048), (1871 / 4096), (1179 / 1024), (2359 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(3741 / 8192), (4717 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4438 (h : ∀ c : ℂ, ‖c - (⟨(3743 / 8192), (4717 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1871 / 4096), (117 / 256), (1179 / 1024), (2359 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(3743 / 8192), (4717 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4439 (h : IntegerParameterRepelling ⟨456787109375, 1152099609375, 352172326⟩) : (⟨(935 / 2048), (117 / 256), (2359 / 2048), (295 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4440 (h : IntegerParameterRepelling ⟨453613281250, 1152832031250, 704344649⟩) : (⟨(29 / 64), (465 / 1024), (295 / 256), (1181 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4441 (h : IntegerParameterRepelling ⟨453613281250, 1153808593750, 704344649⟩) : (⟨(29 / 64), (465 / 1024), (1181 / 1024), (591 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4442 (h : IntegerParameterRepelling ⟨454589843750, 1152832031250, 704344649⟩) : (⟨(465 / 1024), (233 / 512), (295 / 256), (1181 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4443 (h : IntegerParameterRepelling ⟨454589843750, 1153808593750, 704344649⟩) : (⟨(465 / 1024), (233 / 512), (1181 / 1024), (591 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4444 (h : IntegerParameterRepelling ⟨454101562500, 1155273437500, 1408689294⟩) : (⟨(29 / 64), (233 / 512), (591 / 512), (37 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4445 (h : IntegerParameterRepelling ⟨455566406250, 1152832031250, 704344649⟩) : (⟨(233 / 512), (467 / 1024), (295 / 256), (1181 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4446 (h : IntegerParameterRepelling ⟨455566406250, 1153808593750, 704344649⟩) : (⟨(233 / 512), (467 / 1024), (1181 / 1024), (591 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4447 (h : IntegerParameterRepelling ⟨456542968750, 1152832031250, 704344649⟩) : (⟨(467 / 1024), (117 / 256), (295 / 256), (1181 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4448 (h : IntegerParameterRepelling ⟨456542968750, 1153808593750, 704344649⟩) : (⟨(467 / 1024), (117 / 256), (1181 / 1024), (591 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4449 (h : IntegerParameterRepelling ⟨456054687500, 1155273437500, 1408689294⟩) : (⟨(233 / 512), (117 / 256), (591 / 512), (37 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4450 (h : IntegerParameterRepelling ⟨457519531250, 1148925781250, 704344649⟩) : (⟨(117 / 256), (469 / 1024), (147 / 128), (1177 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4451 (h : IntegerParameterRepelling ⟨457519531250, 1149902343750, 704344649⟩) : (⟨(117 / 256), (469 / 1024), (1177 / 1024), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4452 (h : ∀ c : ℂ, ‖c - (⟨(939 / 2048), (2353 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(469 / 1024), (235 / 512), (147 / 128), (1177 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(939 / 2048), (2353 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4453 (h : ∀ c : ℂ, ‖c - (⟨(939 / 2048), (2355 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(469 / 1024), (235 / 512), (1177 / 1024), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(939 / 2048), (2355 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4454 (h : ∀ c : ℂ, ‖c - (⟨(1873 / 4096), (4713 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(117 / 256), (937 / 2048), (589 / 512), (2357 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1873 / 4096), (4713 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4455 (h : ∀ c : ℂ, ‖c - (⟨(1873 / 4096), (4715 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(117 / 256), (937 / 2048), (2357 / 2048), (1179 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1873 / 4096), (4715 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4456 (h : ∀ c : ℂ, ‖c - (⟨(1875 / 4096), (4713 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(937 / 2048), (469 / 1024), (589 / 512), (2357 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1875 / 4096), (4713 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4457 (h : ∀ c : ℂ, ‖c - (⟨(1875 / 4096), (4715 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(937 / 2048), (469 / 1024), (2357 / 2048), (1179 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1875 / 4096), (4715 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4458 (h : ∀ c : ℂ, ‖c - (⟨(1873 / 4096), (4717 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(117 / 256), (937 / 2048), (1179 / 1024), (2359 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1873 / 4096), (4717 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4459 (h : ∀ c : ℂ, ‖c - (⟨(1873 / 4096), (4719 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(117 / 256), (937 / 2048), (2359 / 2048), (295 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1873 / 4096), (4719 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4460 (h : ∀ c : ℂ, ‖c - (⟨(1875 / 4096), (4717 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(937 / 2048), (469 / 1024), (1179 / 1024), (2359 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1875 / 4096), (4717 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4461 (h : ∀ c : ℂ, ‖c - (⟨(1875 / 4096), (4719 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(937 / 2048), (469 / 1024), (2359 / 2048), (295 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1875 / 4096), (4719 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4462 (h : ∀ c : ℂ, ‖c - (⟨(1877 / 4096), (2357 / 2048), (10312043428088987147 / 18889465931478580854784)⟩ : RationalRayDisk).center‖ ≤ ((10312043428088987147 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar) : (⟨(469 / 1024), (939 / 2048), (589 / 512), (1179 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1877 / 4096), (2357 / 2048), (10312043428088987147 / 18889465931478580854784)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4463 (h : ∀ c : ℂ, ‖c - (⟨(1879 / 4096), (2357 / 2048), (10312043428088987147 / 18889465931478580854784)⟩ : RationalRayDisk).center‖ ≤ ((10312043428088987147 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar) : (⟨(939 / 2048), (235 / 512), (589 / 512), (1179 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1879 / 4096), (2357 / 2048), (10312043428088987147 / 18889465931478580854784)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4464 (h : ∀ c : ℂ, ‖c - (⟨(1877 / 4096), (4717 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(469 / 1024), (939 / 2048), (1179 / 1024), (2359 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1877 / 4096), (4717 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4465 (h : ∀ c : ℂ, ‖c - (⟨(1877 / 4096), (4719 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(469 / 1024), (939 / 2048), (2359 / 2048), (295 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1877 / 4096), (4719 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4466 (h : ∀ c : ℂ, ‖c - (⟨(1879 / 4096), (2359 / 2048), (10312043428088987147 / 18889465931478580854784)⟩ : RationalRayDisk).center‖ ≤ ((10312043428088987147 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar) : (⟨(939 / 2048), (235 / 512), (1179 / 1024), (295 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1879 / 4096), (2359 / 2048), (10312043428088987147 / 18889465931478580854784)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4467 (h : IntegerParameterRepelling ⟨459960937500, 1149414062500, 1408689294⟩) : (⟨(235 / 512), (59 / 128), (147 / 128), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4468 (h : ∀ c : ℂ, ‖c - (⟨(941 / 2048), (2357 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(235 / 512), (471 / 1024), (589 / 512), (1179 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(941 / 2048), (2357 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4469 (h : ∀ c : ℂ, ‖c - (⟨(941 / 2048), (2359 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(235 / 512), (471 / 1024), (1179 / 1024), (295 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(941 / 2048), (2359 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4470 (h : ∀ c : ℂ, ‖c - (⟨(943 / 2048), (2357 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(471 / 1024), (59 / 128), (589 / 512), (1179 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(943 / 2048), (2357 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4471 (h : ∀ c : ℂ, ‖c - (⟨(943 / 2048), (2359 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(471 / 1024), (59 / 128), (1179 / 1024), (295 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(943 / 2048), (2359 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4472 (h : IntegerParameterRepelling ⟨457275390625, 1152587890625, 352172326⟩) : (⟨(117 / 256), (937 / 2048), (295 / 256), (2361 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4473 (h : IntegerParameterRepelling ⟨457275390625, 1153076171875, 352172326⟩) : (⟨(117 / 256), (937 / 2048), (2361 / 2048), (1181 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4474 (h : ∀ c : ℂ, ‖c - (⟨(1875 / 4096), (4721 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(937 / 2048), (469 / 1024), (295 / 256), (2361 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1875 / 4096), (4721 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4475 (h : ∀ c : ℂ, ‖c - (⟨(1875 / 4096), (4723 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(937 / 2048), (469 / 1024), (2361 / 2048), (1181 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1875 / 4096), (4723 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4476 (h : IntegerParameterRepelling ⟨457519531250, 1153808593750, 704344649⟩) : (⟨(117 / 256), (469 / 1024), (1181 / 1024), (591 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4477 (h : ∀ c : ℂ, ‖c - (⟨(1877 / 4096), (4721 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(469 / 1024), (939 / 2048), (295 / 256), (2361 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1877 / 4096), (4721 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4478 (h : ∀ c : ℂ, ‖c - (⟨(1877 / 4096), (4723 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(469 / 1024), (939 / 2048), (2361 / 2048), (1181 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1877 / 4096), (4723 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4479 (h : ∀ c : ℂ, ‖c - (⟨(1879 / 4096), (2361 / 2048), (10312043428088987147 / 18889465931478580854784)⟩ : RationalRayDisk).center‖ ≤ ((10312043428088987147 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar) : (⟨(939 / 2048), (235 / 512), (295 / 256), (1181 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1879 / 4096), (2361 / 2048), (10312043428088987147 / 18889465931478580854784)⟩) (by decide +kernel) (by simpa using h)

end Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalParameterCover
