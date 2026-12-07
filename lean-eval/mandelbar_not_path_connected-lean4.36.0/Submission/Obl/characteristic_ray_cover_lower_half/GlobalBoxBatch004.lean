import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalParameterCover

open Submission.Obl.attachment_periodic_access_height

open Complex Set Filter Topology Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar
namespace Submission.Obl.characteristic_ray_cover_lower_half.GlobalParameterCover
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalBox0512 (h : IntegerParameterRepelling ⟨-1619750976562, -19409179688, 176086165⟩) : (⟨(-6635 / 4096), (-3317 / 2048), (-5 / 256), (-79 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0513 (h : IntegerParameterRepelling ⟨-1619750976562, -19165039062, 176086165⟩) : (⟨(-6635 / 4096), (-3317 / 2048), (-79 / 4096), (-39 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0514 (h : ∀ c : ℂ, ‖c - (⟨(-26543 / 16384), (-311 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-1659 / 1024), (-13271 / 8192), (-39 / 2048), (-155 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-26543 / 16384), (-311 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0515 (h : ∀ c : ℂ, ‖c - (⟨(-26543 / 16384), (-309 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-1659 / 1024), (-13271 / 8192), (-155 / 8192), (-77 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-26543 / 16384), (-309 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0516 (h : ∀ c : ℂ, ‖c - (⟨(-26541 / 16384), (-311 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-13271 / 8192), (-6635 / 4096), (-39 / 2048), (-155 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-26541 / 16384), (-311 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0517 (h : ∀ c : ℂ, ‖c - (⟨(-26541 / 16384), (-309 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-13271 / 8192), (-6635 / 4096), (-155 / 8192), (-77 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-26541 / 16384), (-309 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0518 (h : ∀ c : ℂ, ‖c - (⟨(-26543 / 16384), (-307 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-1659 / 1024), (-13271 / 8192), (-77 / 4096), (-153 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-26543 / 16384), (-307 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0519 (h : ∀ c : ℂ, ‖c - (⟨(-26543 / 16384), (-305 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-1659 / 1024), (-13271 / 8192), (-153 / 8192), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-26543 / 16384), (-305 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0520 (h : ∀ c : ℂ, ‖c - (⟨(-26541 / 16384), (-307 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-13271 / 8192), (-6635 / 4096), (-77 / 4096), (-153 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-26541 / 16384), (-307 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0521 (h : ∀ c : ℂ, ‖c - (⟨(-26541 / 16384), (-305 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-13271 / 8192), (-6635 / 4096), (-153 / 8192), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-26541 / 16384), (-305 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0522 (h : ∀ c : ℂ, ‖c - (⟨(-26539 / 16384), (-311 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-6635 / 4096), (-13269 / 8192), (-39 / 2048), (-155 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-26539 / 16384), (-311 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0523 (h : ∀ c : ℂ, ‖c - (⟨(-26539 / 16384), (-309 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-6635 / 4096), (-13269 / 8192), (-155 / 8192), (-77 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-26539 / 16384), (-309 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0524 (h : ∀ c : ℂ, ‖c - (⟨(-26537 / 16384), (-155 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-13269 / 8192), (-3317 / 2048), (-39 / 2048), (-77 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-26537 / 16384), (-155 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0525 (h : ∀ c : ℂ, ‖c - (⟨(-26539 / 16384), (-153 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-6635 / 4096), (-13269 / 8192), (-77 / 4096), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-26539 / 16384), (-153 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0526 (h : ∀ c : ℂ, ‖c - (⟨(-26537 / 16384), (-153 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-13269 / 8192), (-3317 / 2048), (-77 / 4096), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-26537 / 16384), (-153 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0527 (h : ∀ c : ℂ, ‖c - (⟨(-13267 / 8192), (-159 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-3317 / 2048), (-6633 / 4096), (-5 / 256), (-79 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-13267 / 8192), (-159 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0528 (h : ∀ c : ℂ, ‖c - (⟨(-13267 / 8192), (-157 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-3317 / 2048), (-6633 / 4096), (-79 / 4096), (-39 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-13267 / 8192), (-157 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0529 (h : ∀ c : ℂ, ‖c - (⟨(-13265 / 8192), (-159 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-6633 / 4096), (-829 / 512), (-5 / 256), (-79 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-13265 / 8192), (-159 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0530 (h : ∀ c : ℂ, ‖c - (⟨(-13265 / 8192), (-157 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-6633 / 4096), (-829 / 512), (-79 / 4096), (-39 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-13265 / 8192), (-157 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0531 (h : ∀ c : ℂ, ‖c - (⟨(-26535 / 16384), (-155 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-3317 / 2048), (-13267 / 8192), (-39 / 2048), (-77 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-26535 / 16384), (-155 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0532 (h : ∀ c : ℂ, ‖c - (⟨(-26533 / 16384), (-155 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-13267 / 8192), (-6633 / 4096), (-39 / 2048), (-77 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-26533 / 16384), (-155 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0533 (h : ∀ c : ℂ, ‖c - (⟨(-26535 / 16384), (-153 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-3317 / 2048), (-13267 / 8192), (-77 / 4096), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-26535 / 16384), (-153 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0534 (h : ∀ c : ℂ, ‖c - (⟨(-26533 / 16384), (-153 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-13267 / 8192), (-6633 / 4096), (-77 / 4096), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-26533 / 16384), (-153 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0535 (h : ∀ c : ℂ, ‖c - (⟨(-13265 / 8192), (-155 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-6633 / 4096), (-829 / 512), (-39 / 2048), (-77 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-13265 / 8192), (-155 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0536 (h : ∀ c : ℂ, ‖c - (⟨(-13265 / 8192), (-153 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-6633 / 4096), (-829 / 512), (-77 / 4096), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-13265 / 8192), (-153 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0537 (h : ∀ c : ℂ, ‖c - (⟨(-26543 / 16384), (-151 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-1659 / 1024), (-13271 / 8192), (-19 / 1024), (-75 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-26543 / 16384), (-151 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0538 (h : ∀ c : ℂ, ‖c - (⟨(-26541 / 16384), (-151 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-13271 / 8192), (-6635 / 4096), (-19 / 1024), (-75 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-26541 / 16384), (-151 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0539 (h : IntegerParameterRepelling ⟨-1619995117188, -18188476562, 176086165⟩) : (⟨(-1659 / 1024), (-6635 / 4096), (-75 / 4096), (-37 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0540 (h : ∀ c : ℂ, ‖c - (⟨(-26539 / 16384), (-151 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-6635 / 4096), (-13269 / 8192), (-19 / 1024), (-75 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-26539 / 16384), (-151 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0541 (h : ∀ c : ℂ, ‖c - (⟨(-26537 / 16384), (-151 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-13269 / 8192), (-3317 / 2048), (-19 / 1024), (-75 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-26537 / 16384), (-151 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0542 (h : IntegerParameterRepelling ⟨-1619750976562, -18188476562, 176086165⟩) : (⟨(-6635 / 4096), (-3317 / 2048), (-75 / 4096), (-37 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0543 (h : IntegerParameterRepelling ⟨-1619873046875, -17822265625, 352172326⟩) : (⟨(-1659 / 1024), (-3317 / 2048), (-37 / 2048), (-9 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0544 (h : IntegerParameterRepelling ⟨-1619506835938, -18432617188, 176086165⟩) : (⟨(-3317 / 2048), (-6633 / 4096), (-19 / 1024), (-75 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0545 (h : IntegerParameterRepelling ⟨-1619506835938, -18188476562, 176086165⟩) : (⟨(-3317 / 2048), (-6633 / 4096), (-75 / 4096), (-37 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0546 (h : IntegerParameterRepelling ⟨-1619262695312, -18432617188, 176086165⟩) : (⟨(-6633 / 4096), (-829 / 512), (-19 / 1024), (-75 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0547 (h : IntegerParameterRepelling ⟨-1619262695312, -18188476562, 176086165⟩) : (⟨(-6633 / 4096), (-829 / 512), (-75 / 4096), (-37 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0548 (h : IntegerParameterRepelling ⟨-1619384765625, -17822265625, 352172326⟩) : (⟨(-3317 / 2048), (-829 / 512), (-37 / 2048), (-9 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0549 (h : IntegerParameterRepelling ⟨-1620605468750, -17089843750, 704344649⟩) : (⟨(-415 / 256), (-1659 / 1024), (-9 / 512), (-17 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0550 (h : IntegerParameterRepelling ⟨-1620605468750, -16113281250, 704344649⟩) : (⟨(-415 / 256), (-1659 / 1024), (-17 / 1024), (-1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0551 (h : IntegerParameterRepelling ⟨-1619628906250, -17089843750, 704344649⟩) : (⟨(-1659 / 1024), (-829 / 512), (-9 / 512), (-17 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0552 (h : IntegerParameterRepelling ⟨-1619628906250, -16113281250, 704344649⟩) : (⟨(-1659 / 1024), (-829 / 512), (-17 / 1024), (-1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0553 (h : ∀ c : ℂ, ‖c - (⟨(-13263 / 8192), (-159 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-829 / 512), (-6631 / 4096), (-5 / 256), (-79 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-13263 / 8192), (-159 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0554 (h : ∀ c : ℂ, ‖c - (⟨(-13263 / 8192), (-157 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-829 / 512), (-6631 / 4096), (-79 / 4096), (-39 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-13263 / 8192), (-157 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0555 (h : ∀ c : ℂ, ‖c - (⟨(-13261 / 8192), (-159 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-6631 / 4096), (-3315 / 2048), (-5 / 256), (-79 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-13261 / 8192), (-159 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0556 (h : ∀ c : ℂ, ‖c - (⟨(-13261 / 8192), (-157 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-6631 / 4096), (-3315 / 2048), (-79 / 4096), (-39 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-13261 / 8192), (-157 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0557 (h : ∀ c : ℂ, ‖c - (⟨(-13263 / 8192), (-155 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-829 / 512), (-6631 / 4096), (-39 / 2048), (-77 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-13263 / 8192), (-155 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0558 (h : ∀ c : ℂ, ‖c - (⟨(-13263 / 8192), (-153 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-829 / 512), (-6631 / 4096), (-77 / 4096), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-13263 / 8192), (-153 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0559 (h : ∀ c : ℂ, ‖c - (⟨(-13261 / 8192), (-155 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-6631 / 4096), (-3315 / 2048), (-39 / 2048), (-77 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-13261 / 8192), (-155 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0560 (h : ∀ c : ℂ, ‖c - (⟨(-13261 / 8192), (-153 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-6631 / 4096), (-3315 / 2048), (-77 / 4096), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-13261 / 8192), (-153 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0561 (h : ∀ c : ℂ, ‖c - (⟨(-13259 / 8192), (-159 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-3315 / 2048), (-6629 / 4096), (-5 / 256), (-79 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-13259 / 8192), (-159 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0562 (h : ∀ c : ℂ, ‖c - (⟨(-13259 / 8192), (-157 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-3315 / 2048), (-6629 / 4096), (-79 / 4096), (-39 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-13259 / 8192), (-157 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0563 (h : ∀ c : ℂ, ‖c - (⟨(-13257 / 8192), (-79 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-6629 / 4096), (-1657 / 1024), (-5 / 256), (-39 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-13257 / 8192), (-79 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0564 (h : ∀ c : ℂ, ‖c - (⟨(-13259 / 8192), (-155 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-3315 / 2048), (-6629 / 4096), (-39 / 2048), (-77 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-13259 / 8192), (-155 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0565 (h : ∀ c : ℂ, ‖c - (⟨(-13259 / 8192), (-153 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-3315 / 2048), (-6629 / 4096), (-77 / 4096), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-13259 / 8192), (-153 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0566 (h : ∀ c : ℂ, ‖c - (⟨(-13257 / 8192), (-155 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-6629 / 4096), (-1657 / 1024), (-39 / 2048), (-77 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-13257 / 8192), (-155 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0567 (h : ∀ c : ℂ, ‖c - (⟨(-13257 / 8192), (-153 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-6629 / 4096), (-1657 / 1024), (-77 / 4096), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-13257 / 8192), (-153 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0568 (h : IntegerParameterRepelling ⟨-1618896484375, -18310546875, 352172326⟩) : (⟨(-829 / 512), (-3315 / 2048), (-19 / 1024), (-37 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0569 (h : IntegerParameterRepelling ⟨-1618896484375, -17822265625, 352172326⟩) : (⟨(-829 / 512), (-3315 / 2048), (-37 / 2048), (-9 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0570 (h : IntegerParameterRepelling ⟨-1618408203125, -18310546875, 352172326⟩) : (⟨(-3315 / 2048), (-1657 / 1024), (-19 / 1024), (-37 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0571 (h : IntegerParameterRepelling ⟨-1618408203125, -17822265625, 352172326⟩) : (⟨(-3315 / 2048), (-1657 / 1024), (-37 / 2048), (-9 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0572 (h : ∀ c : ℂ, ‖c - (⟨(-13255 / 8192), (-79 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-1657 / 1024), (-6627 / 4096), (-5 / 256), (-39 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-13255 / 8192), (-79 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0573 (h : ∀ c : ℂ, ‖c - (⟨(-13253 / 8192), (-79 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-6627 / 4096), (-3313 / 2048), (-5 / 256), (-39 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-13253 / 8192), (-79 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0574 (h : ∀ c : ℂ, ‖c - (⟨(-13255 / 8192), (-155 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-1657 / 1024), (-6627 / 4096), (-39 / 2048), (-77 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-13255 / 8192), (-155 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0575 (h : ∀ c : ℂ, ‖c - (⟨(-13255 / 8192), (-153 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-1657 / 1024), (-6627 / 4096), (-77 / 4096), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-13255 / 8192), (-153 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0576 (h : ∀ c : ℂ, ‖c - (⟨(-13253 / 8192), (-155 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-6627 / 4096), (-3313 / 2048), (-39 / 2048), (-77 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-13253 / 8192), (-155 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0577 (h : ∀ c : ℂ, ‖c - (⟨(-13253 / 8192), (-153 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-6627 / 4096), (-3313 / 2048), (-77 / 4096), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-13253 / 8192), (-153 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0578 (h : ∀ c : ℂ, ‖c - (⟨(-13251 / 8192), (-79 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-3313 / 2048), (-6625 / 4096), (-5 / 256), (-39 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-13251 / 8192), (-79 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0579 (h : ∀ c : ℂ, ‖c - (⟨(-13249 / 8192), (-79 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-6625 / 4096), (-207 / 128), (-5 / 256), (-39 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-13249 / 8192), (-79 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0580 (h : IntegerParameterRepelling ⟨-1617431640625, -18798828125, 352172326⟩) : (⟨(-3313 / 2048), (-207 / 128), (-39 / 2048), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0581 (h : IntegerParameterRepelling ⟨-1617675781250, -18066406250, 704344649⟩) : (⟨(-1657 / 1024), (-207 / 128), (-19 / 1024), (-9 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0582 (h : IntegerParameterRepelling ⟨-1618164062500, -16601562500, 1408689294⟩) : (⟨(-829 / 512), (-207 / 128), (-9 / 512), (-1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0583 (h : ∀ c : ℂ, ‖c - (⟨(-1655 / 1024), (-31 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-207 / 128), (-827 / 512), (-1 / 32), (-15 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1655 / 1024), (-31 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0584 (h : IntegerParameterRepelling ⟨-1616210937500, -28320312500, 1408689294⟩) : (⟨(-207 / 128), (-827 / 512), (-15 / 512), (-7 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0585 (h : ∀ c : ℂ, ‖c - (⟨(-1653 / 1024), (-31 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-827 / 512), (-413 / 256), (-1 / 32), (-15 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1653 / 1024), (-31 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0586 (h : IntegerParameterRepelling ⟨-1614257812500, -28320312500, 1408689294⟩) : (⟨(-827 / 512), (-413 / 256), (-15 / 512), (-7 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0587 (h : IntegerParameterRepelling ⟨-1616210937500, -26367187500, 1408689294⟩) : (⟨(-207 / 128), (-827 / 512), (-7 / 256), (-13 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0588 (h : IntegerParameterRepelling ⟨-1616210937500, -24414062500, 1408689294⟩) : (⟨(-207 / 128), (-827 / 512), (-13 / 512), (-3 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0589 (h : IntegerParameterRepelling ⟨-1614257812500, -26367187500, 1408689294⟩) : (⟨(-827 / 512), (-413 / 256), (-7 / 256), (-13 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0590 (h : ∀ c : ℂ, ‖c - (⟨(-3307 / 2048), (-51 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(-827 / 512), (-1653 / 1024), (-13 / 512), (-25 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-3307 / 2048), (-51 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0591 (h : IntegerParameterRepelling ⟨-1614746093750, -23925781250, 704344649⟩) : (⟨(-827 / 512), (-1653 / 1024), (-25 / 1024), (-3 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0592 (h : ∀ c : ℂ, ‖c - (⟨(-3305 / 2048), (-51 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(-1653 / 1024), (-413 / 256), (-13 / 512), (-25 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-3305 / 2048), (-51 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0593 (h : ∀ c : ℂ, ‖c - (⟨(-3305 / 2048), (-49 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(-1653 / 1024), (-413 / 256), (-25 / 1024), (-3 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-3305 / 2048), (-49 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0594 (h : ∀ c : ℂ, ‖c - (⟨(-1651 / 1024), (-31 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-413 / 256), (-825 / 512), (-1 / 32), (-15 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1651 / 1024), (-31 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0595 (h : ∀ c : ℂ, ‖c - (⟨(-1651 / 1024), (-29 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-413 / 256), (-825 / 512), (-15 / 512), (-7 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1651 / 1024), (-29 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0596 (h : ∀ c : ℂ, ‖c - (⟨(-1649 / 1024), (-31 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-825 / 512), (-103 / 64), (-1 / 32), (-15 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1649 / 1024), (-31 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0597 (h : ∀ c : ℂ, ‖c - (⟨(-1649 / 1024), (-29 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-825 / 512), (-103 / 64), (-15 / 512), (-7 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1649 / 1024), (-29 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0598 (h : ∀ c : ℂ, ‖c - (⟨(-3303 / 2048), (-27 / 1024), (659970779397695177407 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((659970779397695177407 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-413 / 256), (-1651 / 1024), (-7 / 256), (-13 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-3303 / 2048), (-27 / 1024), (659970779397695177407 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0599 (h : ∀ c : ℂ, ‖c - (⟨(-3301 / 2048), (-27 / 1024), (659970779397695177407 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((659970779397695177407 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-1651 / 1024), (-825 / 512), (-7 / 256), (-13 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-3301 / 2048), (-27 / 1024), (659970779397695177407 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0600 (h : ∀ c : ℂ, ‖c - (⟨(-3303 / 2048), (-51 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(-413 / 256), (-1651 / 1024), (-13 / 512), (-25 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-3303 / 2048), (-51 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0601 (h : ∀ c : ℂ, ‖c - (⟨(-3303 / 2048), (-49 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(-413 / 256), (-1651 / 1024), (-25 / 1024), (-3 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-3303 / 2048), (-49 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0602 (h : ∀ c : ℂ, ‖c - (⟨(-3301 / 2048), (-25 / 1024), (659970779397695177407 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((659970779397695177407 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-1651 / 1024), (-825 / 512), (-13 / 512), (-3 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-3301 / 2048), (-25 / 1024), (659970779397695177407 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0603 (h : ∀ c : ℂ, ‖c - (⟨(-3299 / 2048), (-27 / 1024), (659970779397695177407 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((659970779397695177407 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-825 / 512), (-1649 / 1024), (-7 / 256), (-13 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-3299 / 2048), (-27 / 1024), (659970779397695177407 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0604 (h : ∀ c : ℂ, ‖c - (⟨(-3297 / 2048), (-27 / 1024), (659970779397695177407 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((659970779397695177407 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-1649 / 1024), (-103 / 64), (-7 / 256), (-13 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-3297 / 2048), (-27 / 1024), (659970779397695177407 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0605 (h : ∀ c : ℂ, ‖c - (⟨(-3299 / 2048), (-25 / 1024), (659970779397695177407 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((659970779397695177407 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-825 / 512), (-1649 / 1024), (-13 / 512), (-3 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-3299 / 2048), (-25 / 1024), (659970779397695177407 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0606 (h : ∀ c : ℂ, ‖c - (⟨(-3297 / 2048), (-25 / 1024), (659970779397695177407 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((659970779397695177407 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-1649 / 1024), (-103 / 64), (-13 / 512), (-3 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-3297 / 2048), (-25 / 1024), (659970779397695177407 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0607 (h : IntegerParameterRepelling ⟨-1616699218750, -22949218750, 704344649⟩) : (⟨(-207 / 128), (-1655 / 1024), (-3 / 128), (-23 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0608 (h : IntegerParameterRepelling ⟨-1616699218750, -21972656250, 704344649⟩) : (⟨(-207 / 128), (-1655 / 1024), (-23 / 1024), (-11 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0609 (h : IntegerParameterRepelling ⟨-1615722656250, -22949218750, 704344649⟩) : (⟨(-1655 / 1024), (-827 / 512), (-3 / 128), (-23 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0610 (h : ∀ c : ℂ, ‖c - (⟨(-6619 / 4096), (-91 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-1655 / 1024), (-3309 / 2048), (-23 / 1024), (-45 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-6619 / 4096), (-91 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0611 (h : ∀ c : ℂ, ‖c - (⟨(-6619 / 4096), (-89 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-1655 / 1024), (-3309 / 2048), (-45 / 2048), (-11 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-6619 / 4096), (-89 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0612 (h : ∀ c : ℂ, ‖c - (⟨(-6617 / 4096), (-45 / 2048), (10312043428088987147 / 18889465931478580854784)⟩ : RationalRayDisk).center‖ ≤ ((10312043428088987147 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar) : (⟨(-3309 / 2048), (-827 / 512), (-23 / 1024), (-11 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-6617 / 4096), (-45 / 2048), (10312043428088987147 / 18889465931478580854784)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0613 (h : ∀ c : ℂ, ‖c - (⟨(-6623 / 4096), (-87 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-207 / 128), (-3311 / 2048), (-11 / 512), (-43 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-6623 / 4096), (-87 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0614 (h : ∀ c : ℂ, ‖c - (⟨(-6623 / 4096), (-85 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-207 / 128), (-3311 / 2048), (-43 / 2048), (-21 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-6623 / 4096), (-85 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0615 (h : ∀ c : ℂ, ‖c - (⟨(-6621 / 4096), (-87 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-3311 / 2048), (-1655 / 1024), (-11 / 512), (-43 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-6621 / 4096), (-87 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0616 (h : ∀ c : ℂ, ‖c - (⟨(-6621 / 4096), (-85 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-3311 / 2048), (-1655 / 1024), (-43 / 2048), (-21 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-6621 / 4096), (-85 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0617 (h : ∀ c : ℂ, ‖c - (⟨(-6623 / 4096), (-83 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-207 / 128), (-3311 / 2048), (-21 / 1024), (-41 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-6623 / 4096), (-83 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0618 (h : ∀ c : ℂ, ‖c - (⟨(-6623 / 4096), (-81 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-207 / 128), (-3311 / 2048), (-41 / 2048), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-6623 / 4096), (-81 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0619 (h : ∀ c : ℂ, ‖c - (⟨(-6621 / 4096), (-83 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-3311 / 2048), (-1655 / 1024), (-21 / 1024), (-41 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-6621 / 4096), (-83 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0620 (h : ∀ c : ℂ, ‖c - (⟨(-6621 / 4096), (-81 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-3311 / 2048), (-1655 / 1024), (-41 / 2048), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-6621 / 4096), (-81 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0621 (h : ∀ c : ℂ, ‖c - (⟨(-6619 / 4096), (-87 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-1655 / 1024), (-3309 / 2048), (-11 / 512), (-43 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-6619 / 4096), (-87 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0622 (h : ∀ c : ℂ, ‖c - (⟨(-6619 / 4096), (-85 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-1655 / 1024), (-3309 / 2048), (-43 / 2048), (-21 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-6619 / 4096), (-85 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0623 (h : ∀ c : ℂ, ‖c - (⟨(-6617 / 4096), (-87 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-3309 / 2048), (-827 / 512), (-11 / 512), (-43 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-6617 / 4096), (-87 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0624 (h : ∀ c : ℂ, ‖c - (⟨(-6617 / 4096), (-85 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-3309 / 2048), (-827 / 512), (-43 / 2048), (-21 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-6617 / 4096), (-85 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0625 (h : ∀ c : ℂ, ‖c - (⟨(-6619 / 4096), (-83 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-1655 / 1024), (-3309 / 2048), (-21 / 1024), (-41 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-6619 / 4096), (-83 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0626 (h : ∀ c : ℂ, ‖c - (⟨(-6619 / 4096), (-81 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-1655 / 1024), (-3309 / 2048), (-41 / 2048), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-6619 / 4096), (-81 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0627 (h : ∀ c : ℂ, ‖c - (⟨(-6617 / 4096), (-83 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-3309 / 2048), (-827 / 512), (-21 / 1024), (-41 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-6617 / 4096), (-83 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0628 (h : ∀ c : ℂ, ‖c - (⟨(-6617 / 4096), (-81 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-3309 / 2048), (-827 / 512), (-41 / 2048), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-6617 / 4096), (-81 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0629 (h : ∀ c : ℂ, ‖c - (⟨(-6615 / 4096), (-47 / 2048), (10312043428088987147 / 18889465931478580854784)⟩ : RationalRayDisk).center‖ ≤ ((10312043428088987147 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar) : (⟨(-827 / 512), (-3307 / 2048), (-3 / 128), (-23 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-6615 / 4096), (-47 / 2048), (10312043428088987147 / 18889465931478580854784)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0630 (h : ∀ c : ℂ, ‖c - (⟨(-6613 / 4096), (-47 / 2048), (10312043428088987147 / 18889465931478580854784)⟩ : RationalRayDisk).center‖ ≤ ((10312043428088987147 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar) : (⟨(-3307 / 2048), (-1653 / 1024), (-3 / 128), (-23 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-6613 / 4096), (-47 / 2048), (10312043428088987147 / 18889465931478580854784)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0631 (h : ∀ c : ℂ, ‖c - (⟨(-6615 / 4096), (-45 / 2048), (10312043428088987147 / 18889465931478580854784)⟩ : RationalRayDisk).center‖ ≤ ((10312043428088987147 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar) : (⟨(-827 / 512), (-3307 / 2048), (-23 / 1024), (-11 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-6615 / 4096), (-45 / 2048), (10312043428088987147 / 18889465931478580854784)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0632 (h : ∀ c : ℂ, ‖c - (⟨(-6613 / 4096), (-45 / 2048), (10312043428088987147 / 18889465931478580854784)⟩ : RationalRayDisk).center‖ ≤ ((10312043428088987147 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar) : (⟨(-3307 / 2048), (-1653 / 1024), (-23 / 1024), (-11 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-6613 / 4096), (-45 / 2048), (10312043428088987147 / 18889465931478580854784)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0633 (h : ∀ c : ℂ, ‖c - (⟨(-3305 / 2048), (-47 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(-1653 / 1024), (-413 / 256), (-3 / 128), (-23 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-3305 / 2048), (-47 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0634 (h : ∀ c : ℂ, ‖c - (⟨(-3305 / 2048), (-45 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(-1653 / 1024), (-413 / 256), (-23 / 1024), (-11 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-3305 / 2048), (-45 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0635 (h : ∀ c : ℂ, ‖c - (⟨(-6615 / 4096), (-43 / 2048), (10312043428088987147 / 18889465931478580854784)⟩ : RationalRayDisk).center‖ ≤ ((10312043428088987147 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar) : (⟨(-827 / 512), (-3307 / 2048), (-11 / 512), (-21 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-6615 / 4096), (-43 / 2048), (10312043428088987147 / 18889465931478580854784)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0636 (h : ∀ c : ℂ, ‖c - (⟨(-6613 / 4096), (-43 / 2048), (10312043428088987147 / 18889465931478580854784)⟩ : RationalRayDisk).center‖ ≤ ((10312043428088987147 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar) : (⟨(-3307 / 2048), (-1653 / 1024), (-11 / 512), (-21 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-6613 / 4096), (-43 / 2048), (10312043428088987147 / 18889465931478580854784)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0637 (h : ∀ c : ℂ, ‖c - (⟨(-6615 / 4096), (-83 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-827 / 512), (-3307 / 2048), (-21 / 1024), (-41 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-6615 / 4096), (-83 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0638 (h : ∀ c : ℂ, ‖c - (⟨(-6615 / 4096), (-81 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-827 / 512), (-3307 / 2048), (-41 / 2048), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-6615 / 4096), (-81 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0639 (h : ∀ c : ℂ, ‖c - (⟨(-6613 / 4096), (-83 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-3307 / 2048), (-1653 / 1024), (-21 / 1024), (-41 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-6613 / 4096), (-83 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

end Submission.Obl.characteristic_ray_cover_lower_half.GlobalParameterCover
