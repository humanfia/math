import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.RegionCover

open Submission.Obl.attachment_periodic_access_height
open Complex Set Filter Topology Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalParameterCover

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalBox3584 (h : IntegerParameterRepelling ⟨311401367188, 859985351562, 176086165⟩) : (⟨(1275 / 4096), (319 / 1024), (1761 / 2048), (3523 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3585 (h : IntegerParameterRepelling ⟨311401367188, 860229492188, 176086165⟩) : (⟨(1275 / 4096), (319 / 1024), (3523 / 4096), (881 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3586 (h : IntegerParameterRepelling ⟨310668945312, 860473632812, 176086165⟩) : (⟨(159 / 512), (1273 / 4096), (881 / 1024), (3525 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3587 (h : IntegerParameterRepelling ⟨310668945312, 860717773438, 176086165⟩) : (⟨(159 / 512), (1273 / 4096), (3525 / 4096), (1763 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3588 (h : ∀ c : ℂ, ‖c - (⟨(5093 / 16384), (14097 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(1273 / 4096), (2547 / 8192), (881 / 1024), (7049 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(5093 / 16384), (14097 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3589 (h : ∀ c : ℂ, ‖c - (⟨(5093 / 16384), (14099 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(1273 / 4096), (2547 / 8192), (7049 / 8192), (3525 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(5093 / 16384), (14099 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3590 (h : ∀ c : ℂ, ‖c - (⟨(5095 / 16384), (14097 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(2547 / 8192), (637 / 2048), (881 / 1024), (7049 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(5095 / 16384), (14097 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3591 (h : ∀ c : ℂ, ‖c - (⟨(5095 / 16384), (14099 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(2547 / 8192), (637 / 2048), (7049 / 8192), (3525 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(5095 / 16384), (14099 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3592 (h : ∀ c : ℂ, ‖c - (⟨(5093 / 16384), (14101 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(1273 / 4096), (2547 / 8192), (3525 / 4096), (7051 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(5093 / 16384), (14101 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3593 (h : ∀ c : ℂ, ‖c - (⟨(5093 / 16384), (14103 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(1273 / 4096), (2547 / 8192), (7051 / 8192), (1763 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(5093 / 16384), (14103 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3594 (h : ∀ c : ℂ, ‖c - (⟨(5095 / 16384), (14101 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(2547 / 8192), (637 / 2048), (3525 / 4096), (7051 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(5095 / 16384), (14101 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3595 (h : ∀ c : ℂ, ‖c - (⟨(5095 / 16384), (14103 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(2547 / 8192), (637 / 2048), (7051 / 8192), (1763 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(5095 / 16384), (14103 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3596 (h : IntegerParameterRepelling ⟨310791015625, 861083984375, 352172326⟩) : (⟨(159 / 512), (637 / 2048), (1763 / 2048), (441 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3597 (h : ∀ c : ℂ, ‖c - (⟨(5097 / 16384), (14097 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(637 / 2048), (2549 / 8192), (881 / 1024), (7049 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(5097 / 16384), (14097 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3598 (h : ∀ c : ℂ, ‖c - (⟨(5097 / 16384), (14099 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(637 / 2048), (2549 / 8192), (7049 / 8192), (3525 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(5097 / 16384), (14099 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3599 (h : ∀ c : ℂ, ‖c - (⟨(5099 / 16384), (14097 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(2549 / 8192), (1275 / 4096), (881 / 1024), (7049 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(5099 / 16384), (14097 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3600 (h : ∀ c : ℂ, ‖c - (⟨(5099 / 16384), (14099 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(2549 / 8192), (1275 / 4096), (7049 / 8192), (3525 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(5099 / 16384), (14099 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3601 (h : ∀ c : ℂ, ‖c - (⟨(5097 / 16384), (14101 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(637 / 2048), (2549 / 8192), (3525 / 4096), (7051 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(5097 / 16384), (14101 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3602 (h : ∀ c : ℂ, ‖c - (⟨(5097 / 16384), (14103 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(637 / 2048), (2549 / 8192), (7051 / 8192), (1763 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(5097 / 16384), (14103 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3603 (h : ∀ c : ℂ, ‖c - (⟨(5099 / 16384), (14101 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(2549 / 8192), (1275 / 4096), (3525 / 4096), (7051 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(5099 / 16384), (14101 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3604 (h : ∀ c : ℂ, ‖c - (⟨(5099 / 16384), (14103 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(2549 / 8192), (1275 / 4096), (7051 / 8192), (1763 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(5099 / 16384), (14103 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3605 (h : ∀ c : ℂ, ‖c - (⟨(5101 / 16384), (14097 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(1275 / 4096), (2551 / 8192), (881 / 1024), (7049 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(5101 / 16384), (14097 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3606 (h : ∀ c : ℂ, ‖c - (⟨(5101 / 16384), (14099 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(1275 / 4096), (2551 / 8192), (7049 / 8192), (3525 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(5101 / 16384), (14099 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3607 (h : ∀ c : ℂ, ‖c - (⟨(5103 / 16384), (14097 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(2551 / 8192), (319 / 1024), (881 / 1024), (7049 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(5103 / 16384), (14097 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3608 (h : ∀ c : ℂ, ‖c - (⟨(5103 / 16384), (14099 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(2551 / 8192), (319 / 1024), (7049 / 8192), (3525 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(5103 / 16384), (14099 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3609 (h : ∀ c : ℂ, ‖c - (⟨(5101 / 16384), (14101 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(1275 / 4096), (2551 / 8192), (3525 / 4096), (7051 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(5101 / 16384), (14101 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3610 (h : ∀ c : ℂ, ‖c - (⟨(5101 / 16384), (14103 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(1275 / 4096), (2551 / 8192), (7051 / 8192), (1763 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(5101 / 16384), (14103 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3611 (h : ∀ c : ℂ, ‖c - (⟨(5103 / 16384), (14101 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(2551 / 8192), (319 / 1024), (3525 / 4096), (7051 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(5103 / 16384), (14101 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3612 (h : ∀ c : ℂ, ‖c - (⟨(5103 / 16384), (14103 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(2551 / 8192), (319 / 1024), (7051 / 8192), (1763 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(5103 / 16384), (14103 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3613 (h : ∀ c : ℂ, ‖c - (⟨(5097 / 16384), (14105 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(637 / 2048), (2549 / 8192), (1763 / 2048), (7053 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(5097 / 16384), (14105 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3614 (h : ∀ c : ℂ, ‖c - (⟨(5097 / 16384), (14107 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(637 / 2048), (2549 / 8192), (7053 / 8192), (3527 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(5097 / 16384), (14107 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3615 (h : ∀ c : ℂ, ‖c - (⟨(5099 / 16384), (14105 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(2549 / 8192), (1275 / 4096), (1763 / 2048), (7053 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(5099 / 16384), (14105 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3616 (h : ∀ c : ℂ, ‖c - (⟨(5099 / 16384), (14107 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(2549 / 8192), (1275 / 4096), (7053 / 8192), (3527 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(5099 / 16384), (14107 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3617 (h : IntegerParameterRepelling ⟨311157226562, 861206054688, 176086165⟩) : (⟨(637 / 2048), (1275 / 4096), (3527 / 4096), (441 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3618 (h : ∀ c : ℂ, ‖c - (⟨(5101 / 16384), (14105 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(1275 / 4096), (2551 / 8192), (1763 / 2048), (7053 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(5101 / 16384), (14105 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3619 (h : ∀ c : ℂ, ‖c - (⟨(5101 / 16384), (14107 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(1275 / 4096), (2551 / 8192), (7053 / 8192), (3527 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(5101 / 16384), (14107 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3620 (h : ∀ c : ℂ, ‖c - (⟨(5103 / 16384), (14105 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(2551 / 8192), (319 / 1024), (1763 / 2048), (7053 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(5103 / 16384), (14105 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3621 (h : ∀ c : ℂ, ‖c - (⟨(5103 / 16384), (14107 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(2551 / 8192), (319 / 1024), (7053 / 8192), (3527 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(5103 / 16384), (14107 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3622 (h : ∀ c : ℂ, ‖c - (⟨(5101 / 16384), (14109 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(1275 / 4096), (2551 / 8192), (3527 / 4096), (7055 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(5101 / 16384), (14109 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3623 (h : ∀ c : ℂ, ‖c - (⟨(5101 / 16384), (14111 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(1275 / 4096), (2551 / 8192), (7055 / 8192), (441 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(5101 / 16384), (14111 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3624 (h : ∀ c : ℂ, ‖c - (⟨(5103 / 16384), (14109 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(2551 / 8192), (319 / 1024), (3527 / 4096), (7055 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(5103 / 16384), (14109 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3625 (h : ∀ c : ℂ, ‖c - (⟨(5103 / 16384), (14111 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(2551 / 8192), (319 / 1024), (7055 / 8192), (441 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(5103 / 16384), (14111 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3626 (h : IntegerParameterRepelling ⟨312011718750, 859863281250, 704344649⟩) : (⟨(319 / 1024), (5 / 16), (55 / 64), (881 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3627 (h : IntegerParameterRepelling ⟨311645507812, 860473632812, 176086165⟩) : (⟨(319 / 1024), (1277 / 4096), (881 / 1024), (3525 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3628 (h : IntegerParameterRepelling ⟨311645507812, 860717773438, 176086165⟩) : (⟨(319 / 1024), (1277 / 4096), (3525 / 4096), (1763 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3629 (h : IntegerParameterRepelling ⟨311889648438, 860473632812, 176086165⟩) : (⟨(1277 / 4096), (639 / 2048), (881 / 1024), (3525 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3630 (h : IntegerParameterRepelling ⟨311889648438, 860717773438, 176086165⟩) : (⟨(1277 / 4096), (639 / 2048), (3525 / 4096), (1763 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3631 (h : ∀ c : ℂ, ‖c - (⟨(5105 / 16384), (14105 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(319 / 1024), (2553 / 8192), (1763 / 2048), (7053 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(5105 / 16384), (14105 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3632 (h : ∀ c : ℂ, ‖c - (⟨(5105 / 16384), (14107 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(319 / 1024), (2553 / 8192), (7053 / 8192), (3527 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(5105 / 16384), (14107 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3633 (h : ∀ c : ℂ, ‖c - (⟨(5107 / 16384), (14105 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(2553 / 8192), (1277 / 4096), (1763 / 2048), (7053 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(5107 / 16384), (14105 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3634 (h : ∀ c : ℂ, ‖c - (⟨(5107 / 16384), (14107 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(2553 / 8192), (1277 / 4096), (7053 / 8192), (3527 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(5107 / 16384), (14107 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3635 (h : ∀ c : ℂ, ‖c - (⟨(5105 / 16384), (14109 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(319 / 1024), (2553 / 8192), (3527 / 4096), (7055 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(5105 / 16384), (14109 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3636 (h : ∀ c : ℂ, ‖c - (⟨(5105 / 16384), (14111 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(319 / 1024), (2553 / 8192), (7055 / 8192), (441 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(5105 / 16384), (14111 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3637 (h : ∀ c : ℂ, ‖c - (⟨(5107 / 16384), (14109 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(2553 / 8192), (1277 / 4096), (3527 / 4096), (7055 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(5107 / 16384), (14109 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3638 (h : ∀ c : ℂ, ‖c - (⟨(5107 / 16384), (14111 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(2553 / 8192), (1277 / 4096), (7055 / 8192), (441 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(5107 / 16384), (14111 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3639 (h : IntegerParameterRepelling ⟨311889648438, 860961914062, 176086165⟩) : (⟨(1277 / 4096), (639 / 2048), (1763 / 2048), (3527 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3640 (h : IntegerParameterRepelling ⟨311889648438, 861206054688, 176086165⟩) : (⟨(1277 / 4096), (639 / 2048), (3527 / 4096), (441 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3641 (h : IntegerParameterRepelling ⟨312255859375, 860595703125, 352172326⟩) : (⟨(639 / 2048), (5 / 16), (881 / 1024), (1763 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3642 (h : IntegerParameterRepelling ⟨312255859375, 861083984375, 352172326⟩) : (⟨(639 / 2048), (5 / 16), (1763 / 2048), (441 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3643 (h : IntegerParameterRepelling ⟨310791015625, 861572265625, 352172326⟩) : (⟨(159 / 512), (637 / 2048), (441 / 512), (1765 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3644 (h : IntegerParameterRepelling ⟨310791015625, 862060546875, 352172326⟩) : (⟨(159 / 512), (637 / 2048), (1765 / 2048), (883 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3645 (h : IntegerParameterRepelling ⟨311157226562, 861450195312, 176086165⟩) : (⟨(637 / 2048), (1275 / 4096), (441 / 512), (3529 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3646 (h : IntegerParameterRepelling ⟨311157226562, 861694335938, 176086165⟩) : (⟨(637 / 2048), (1275 / 4096), (3529 / 4096), (1765 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3647 (h : ∀ c : ℂ, ‖c - (⟨(5101 / 16384), (7057 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1275 / 4096), (2551 / 8192), (441 / 512), (3529 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(5101 / 16384), (7057 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3648 (h : ∀ c : ℂ, ‖c - (⟨(5103 / 16384), (7057 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(2551 / 8192), (319 / 1024), (441 / 512), (3529 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(5103 / 16384), (7057 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3649 (h : IntegerParameterRepelling ⟨311401367188, 861694335938, 176086165⟩) : (⟨(1275 / 4096), (319 / 1024), (3529 / 4096), (1765 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3650 (h : IntegerParameterRepelling ⟨311279296875, 862060546875, 352172326⟩) : (⟨(637 / 2048), (319 / 1024), (1765 / 2048), (883 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3651 (h : IntegerParameterRepelling ⟨311035156250, 862792968750, 704344649⟩) : (⟨(159 / 512), (319 / 1024), (883 / 1024), (221 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3652 (h : ∀ c : ℂ, ‖c - (⟨(5105 / 16384), (7057 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(319 / 1024), (2553 / 8192), (441 / 512), (3529 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(5105 / 16384), (7057 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3653 (h : ∀ c : ℂ, ‖c - (⟨(5107 / 16384), (7057 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(2553 / 8192), (1277 / 4096), (441 / 512), (3529 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(5107 / 16384), (7057 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3654 (h : ∀ c : ℂ, ‖c - (⟨(5105 / 16384), (7059 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(319 / 1024), (2553 / 8192), (3529 / 4096), (1765 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(5105 / 16384), (7059 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3655 (h : ∀ c : ℂ, ‖c - (⟨(5107 / 16384), (7059 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(2553 / 8192), (1277 / 4096), (3529 / 4096), (1765 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(5107 / 16384), (7059 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3656 (h : ∀ c : ℂ, ‖c - (⟨(5109 / 16384), (7057 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1277 / 4096), (2555 / 8192), (441 / 512), (3529 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(5109 / 16384), (7057 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3657 (h : ∀ c : ℂ, ‖c - (⟨(5111 / 16384), (7057 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(2555 / 8192), (639 / 2048), (441 / 512), (3529 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(5111 / 16384), (7057 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3658 (h : ∀ c : ℂ, ‖c - (⟨(5109 / 16384), (7059 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1277 / 4096), (2555 / 8192), (3529 / 4096), (1765 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(5109 / 16384), (7059 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3659 (h : ∀ c : ℂ, ‖c - (⟨(5111 / 16384), (7059 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(2555 / 8192), (639 / 2048), (3529 / 4096), (1765 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(5111 / 16384), (7059 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3660 (h : ∀ c : ℂ, ‖c - (⟨(2553 / 8192), (7061 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(319 / 1024), (1277 / 4096), (1765 / 2048), (3531 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(2553 / 8192), (7061 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3661 (h : ∀ c : ℂ, ‖c - (⟨(2553 / 8192), (7063 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(319 / 1024), (1277 / 4096), (3531 / 4096), (883 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(2553 / 8192), (7063 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3662 (h : ∀ c : ℂ, ‖c - (⟨(2555 / 8192), (7061 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1277 / 4096), (639 / 2048), (1765 / 2048), (3531 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(2555 / 8192), (7061 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3663 (h : ∀ c : ℂ, ‖c - (⟨(2555 / 8192), (7063 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1277 / 4096), (639 / 2048), (3531 / 4096), (883 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(2555 / 8192), (7063 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3664 (h : IntegerParameterRepelling ⟨312133789062, 861450195312, 176086165⟩) : (⟨(639 / 2048), (1279 / 4096), (441 / 512), (3529 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3665 (h : ∀ c : ℂ, ‖c - (⟨(2557 / 8192), (7059 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(639 / 2048), (1279 / 4096), (3529 / 4096), (1765 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(2557 / 8192), (7059 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3666 (h : IntegerParameterRepelling ⟨312377929688, 861450195312, 176086165⟩) : (⟨(1279 / 4096), (5 / 16), (441 / 512), (3529 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3667 (h : IntegerParameterRepelling ⟨312377929688, 861694335938, 176086165⟩) : (⟨(1279 / 4096), (5 / 16), (3529 / 4096), (1765 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3668 (h : ∀ c : ℂ, ‖c - (⟨(2557 / 8192), (7061 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(639 / 2048), (1279 / 4096), (1765 / 2048), (3531 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(2557 / 8192), (7061 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3669 (h : ∀ c : ℂ, ‖c - (⟨(2557 / 8192), (7063 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(639 / 2048), (1279 / 4096), (3531 / 4096), (883 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(2557 / 8192), (7063 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3670 (h : ∀ c : ℂ, ‖c - (⟨(2559 / 8192), (7061 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1279 / 4096), (5 / 16), (1765 / 2048), (3531 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(2559 / 8192), (7061 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3671 (h : ∀ c : ℂ, ‖c - (⟨(2559 / 8192), (7063 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1279 / 4096), (5 / 16), (3531 / 4096), (883 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(2559 / 8192), (7063 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3672 (h : ∀ c : ℂ, ‖c - (⟨(2553 / 8192), (7065 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(319 / 1024), (1277 / 4096), (883 / 1024), (3533 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(2553 / 8192), (7065 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3673 (h : ∀ c : ℂ, ‖c - (⟨(2553 / 8192), (7067 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(319 / 1024), (1277 / 4096), (3533 / 4096), (1767 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(2553 / 8192), (7067 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3674 (h : ∀ c : ℂ, ‖c - (⟨(2555 / 8192), (7065 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1277 / 4096), (639 / 2048), (883 / 1024), (3533 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(2555 / 8192), (7065 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3675 (h : ∀ c : ℂ, ‖c - (⟨(2555 / 8192), (7067 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1277 / 4096), (639 / 2048), (3533 / 4096), (1767 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(2555 / 8192), (7067 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3676 (h : IntegerParameterRepelling ⟨311767578125, 863037109375, 352172326⟩) : (⟨(319 / 1024), (639 / 2048), (1767 / 2048), (221 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3677 (h : ∀ c : ℂ, ‖c - (⟨(2557 / 8192), (7065 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(639 / 2048), (1279 / 4096), (883 / 1024), (3533 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(2557 / 8192), (7065 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3678 (h : ∀ c : ℂ, ‖c - (⟨(2557 / 8192), (7067 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(639 / 2048), (1279 / 4096), (3533 / 4096), (1767 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(2557 / 8192), (7067 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3679 (h : ∀ c : ℂ, ‖c - (⟨(2559 / 8192), (7065 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1279 / 4096), (5 / 16), (883 / 1024), (3533 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(2559 / 8192), (7065 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3680 (h : ∀ c : ℂ, ‖c - (⟨(2559 / 8192), (7067 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1279 / 4096), (5 / 16), (3533 / 4096), (1767 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(2559 / 8192), (7067 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3681 (h : ∀ c : ℂ, ‖c - (⟨(2557 / 8192), (3535 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(639 / 2048), (1279 / 4096), (1767 / 2048), (221 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(2557 / 8192), (3535 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3682 (h : ∀ c : ℂ, ‖c - (⟨(2559 / 8192), (3535 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1279 / 4096), (5 / 16), (1767 / 2048), (221 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(2559 / 8192), (3535 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3683 (h : IntegerParameterRepelling ⟨309570312500, 864257812500, 1408689294⟩) : (⟨(79 / 256), (159 / 512), (221 / 256), (443 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3684 (h : IntegerParameterRepelling ⟨309570312500, 866210937500, 1408689294⟩) : (⟨(79 / 256), (159 / 512), (443 / 512), (111 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3685 (h : IntegerParameterRepelling ⟨311035156250, 863769531250, 704344649⟩) : (⟨(159 / 512), (319 / 1024), (221 / 256), (885 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3686 (h : ∀ c : ℂ, ‖c - (⟨(637 / 2048), (1771 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(159 / 512), (319 / 1024), (885 / 1024), (443 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(637 / 2048), (1771 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3687 (h : ∀ c : ℂ, ‖c - (⟨(1277 / 4096), (3537 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(319 / 1024), (639 / 2048), (221 / 256), (1769 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1277 / 4096), (3537 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3688 (h : ∀ c : ℂ, ‖c - (⟨(1277 / 4096), (3539 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(319 / 1024), (639 / 2048), (1769 / 2048), (885 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1277 / 4096), (3539 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3689 (h : ∀ c : ℂ, ‖c - (⟨(2557 / 8192), (3537 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(639 / 2048), (1279 / 4096), (221 / 256), (1769 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(2557 / 8192), (3537 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3690 (h : ∀ c : ℂ, ‖c - (⟨(2559 / 8192), (3537 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1279 / 4096), (5 / 16), (221 / 256), (1769 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(2559 / 8192), (3537 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3691 (h : ∀ c : ℂ, ‖c - (⟨(1279 / 4096), (3539 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(639 / 2048), (5 / 16), (1769 / 2048), (885 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1279 / 4096), (3539 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3692 (h : ∀ c : ℂ, ‖c - (⟨(1277 / 4096), (1771 / 2048), (10312043428088987147 / 18889465931478580854784)⟩ : RationalRayDisk).center‖ ≤ ((10312043428088987147 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar) : (⟨(319 / 1024), (639 / 2048), (885 / 1024), (443 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1277 / 4096), (1771 / 2048), (10312043428088987147 / 18889465931478580854784)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3693 (h : ∀ c : ℂ, ‖c - (⟨(1279 / 4096), (3541 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(639 / 2048), (5 / 16), (885 / 1024), (1771 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1279 / 4096), (3541 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3694 (h : ∀ c : ℂ, ‖c - (⟨(1279 / 4096), (3543 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(639 / 2048), (5 / 16), (1771 / 2048), (443 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1279 / 4096), (3543 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3695 (h : ∀ c : ℂ, ‖c - (⟨(637 / 2048), (1773 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(159 / 512), (319 / 1024), (443 / 512), (887 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(637 / 2048), (1773 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3696 (h : ∀ c : ℂ, ‖c - (⟨(637 / 2048), (1775 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(159 / 512), (319 / 1024), (887 / 1024), (111 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(637 / 2048), (1775 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3697 (h : ∀ c : ℂ, ‖c - (⟨(639 / 2048), (1773 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(319 / 1024), (5 / 16), (443 / 512), (887 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(639 / 2048), (1773 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3698 (h : ∀ c : ℂ, ‖c - (⟨(639 / 2048), (1775 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(319 / 1024), (5 / 16), (887 / 1024), (111 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(639 / 2048), (1775 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3699 (h : ∀ c : ℂ, ‖c - (⟨(313 / 1024), (445 / 512), (2639883117590780709627 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((2639883117590780709627 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(39 / 128), (157 / 512), (111 / 128), (223 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(313 / 1024), (445 / 512), (2639883117590780709627 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3700 (h : ∀ c : ℂ, ‖c - (⟨(315 / 1024), (889 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(157 / 512), (79 / 256), (111 / 128), (445 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(315 / 1024), (889 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3701 (h : ∀ c : ℂ, ‖c - (⟨(315 / 1024), (891 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(157 / 512), (79 / 256), (445 / 512), (223 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(315 / 1024), (891 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3702 (h : ∀ c : ℂ, ‖c - (⟨(157 / 512), (447 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(39 / 128), (79 / 256), (223 / 256), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(157 / 512), (447 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3703 (h : ∀ c : ℂ, ‖c - (⟨(317 / 1024), (889 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(79 / 256), (159 / 512), (111 / 128), (445 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(317 / 1024), (889 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3704 (h : ∀ c : ℂ, ‖c - (⟨(317 / 1024), (891 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(79 / 256), (159 / 512), (445 / 512), (223 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(317 / 1024), (891 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3705 (h : ∀ c : ℂ, ‖c - (⟨(637 / 2048), (889 / 1024), (659970779397695177407 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((659970779397695177407 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(159 / 512), (319 / 1024), (111 / 128), (445 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(637 / 2048), (889 / 1024), (659970779397695177407 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3706 (h : ∀ c : ℂ, ‖c - (⟨(639 / 2048), (889 / 1024), (659970779397695177407 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((659970779397695177407 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(319 / 1024), (5 / 16), (111 / 128), (445 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(639 / 2048), (889 / 1024), (659970779397695177407 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3707 (h : ∀ c : ℂ, ‖c - (⟨(319 / 1024), (891 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(159 / 512), (5 / 16), (445 / 512), (223 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(319 / 1024), (891 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3708 (h : ∀ c : ℂ, ‖c - (⟨(317 / 1024), (447 / 512), (2639883117590780709627 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((2639883117590780709627 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(79 / 256), (159 / 512), (223 / 256), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(317 / 1024), (447 / 512), (2639883117590780709627 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3709 (h : ∀ c : ℂ, ‖c - (⟨(319 / 1024), (893 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(159 / 512), (5 / 16), (223 / 256), (447 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(319 / 1024), (893 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3710 (h : ∀ c : ℂ, ‖c - (⟨(319 / 1024), (895 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(159 / 512), (5 / 16), (447 / 512), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(319 / 1024), (895 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3711 (h : IntegerParameterRepelling ⟨343750000000, 781250000000, 45078057304⟩) : (⟨(5 / 16), (3 / 8), (3 / 4), (13 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

end Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalParameterCover
