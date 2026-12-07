import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.RegionCover

open Submission.Obl.attachment_periodic_access_height
open Complex Set Filter Topology Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalParameterCover

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalBox3712 (h : IntegerParameterRepelling ⟨328125000000, 828125000000, 22539028654⟩) : (⟨(5 / 16), (11 / 32), (13 / 16), (27 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3713 (h : IntegerParameterRepelling ⟨316406250000, 847656250000, 5634757166⟩) : (⟨(5 / 16), (41 / 128), (27 / 32), (109 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3714 (h : IntegerParameterRepelling ⟨314453125000, 853515625000, 2817378585⟩) : (⟨(5 / 16), (81 / 256), (109 / 128), (219 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3715 (h : IntegerParameterRepelling ⟨314453125000, 857421875000, 2817378585⟩) : (⟨(5 / 16), (81 / 256), (219 / 256), (55 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3716 (h : IntegerParameterRepelling ⟨318359375000, 853515625000, 2817378585⟩) : (⟨(81 / 256), (41 / 128), (109 / 128), (219 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3717 (h : IntegerParameterRepelling ⟨318359375000, 857421875000, 2817378585⟩) : (⟨(81 / 256), (41 / 128), (219 / 256), (55 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3718 (h : IntegerParameterRepelling ⟨324218750000, 847656250000, 5634757166⟩) : (⟨(41 / 128), (21 / 64), (27 / 32), (109 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3719 (h : IntegerParameterRepelling ⟨324218750000, 855468750000, 5634757166⟩) : (⟨(41 / 128), (21 / 64), (109 / 128), (55 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3720 (h : IntegerParameterRepelling ⟨312988281250, 859863281250, 704344649⟩) : (⟨(5 / 16), (321 / 1024), (55 / 64), (881 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3721 (h : IntegerParameterRepelling ⟨312988281250, 860839843750, 704344649⟩) : (⟨(5 / 16), (321 / 1024), (881 / 1024), (441 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3722 (h : IntegerParameterRepelling ⟨313964843750, 859863281250, 704344649⟩) : (⟨(321 / 1024), (161 / 512), (55 / 64), (881 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3723 (h : IntegerParameterRepelling ⟨313964843750, 860839843750, 704344649⟩) : (⟨(321 / 1024), (161 / 512), (881 / 1024), (441 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3724 (h : IntegerParameterRepelling ⟨312744140625, 861572265625, 352172326⟩) : (⟨(5 / 16), (641 / 2048), (441 / 512), (1765 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3725 (h : IntegerParameterRepelling ⟨312744140625, 862060546875, 352172326⟩) : (⟨(5 / 16), (641 / 2048), (1765 / 2048), (883 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3726 (h : IntegerParameterRepelling ⟨313232421875, 861572265625, 352172326⟩) : (⟨(641 / 2048), (321 / 1024), (441 / 512), (1765 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3727 (h : IntegerParameterRepelling ⟨313232421875, 862060546875, 352172326⟩) : (⟨(641 / 2048), (321 / 1024), (1765 / 2048), (883 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3728 (h : ∀ c : ℂ, ‖c - (⟨(2561 / 8192), (7065 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(5 / 16), (1281 / 4096), (883 / 1024), (3533 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(2561 / 8192), (7065 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3729 (h : ∀ c : ℂ, ‖c - (⟨(2561 / 8192), (7067 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(5 / 16), (1281 / 4096), (3533 / 4096), (1767 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(2561 / 8192), (7067 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3730 (h : ∀ c : ℂ, ‖c - (⟨(2563 / 8192), (7065 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1281 / 4096), (641 / 2048), (883 / 1024), (3533 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(2563 / 8192), (7065 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3731 (h : ∀ c : ℂ, ‖c - (⟨(2563 / 8192), (7067 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1281 / 4096), (641 / 2048), (3533 / 4096), (1767 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(2563 / 8192), (7067 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3732 (h : ∀ c : ℂ, ‖c - (⟨(2561 / 8192), (3535 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(5 / 16), (1281 / 4096), (1767 / 2048), (221 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(2561 / 8192), (3535 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3733 (h : ∀ c : ℂ, ‖c - (⟨(2563 / 8192), (3535 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1281 / 4096), (641 / 2048), (1767 / 2048), (221 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(2563 / 8192), (3535 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3734 (h : IntegerParameterRepelling ⟨313232421875, 862548828125, 352172326⟩) : (⟨(641 / 2048), (321 / 1024), (883 / 1024), (1767 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3735 (h : ∀ c : ℂ, ‖c - (⟨(2565 / 8192), (3535 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(641 / 2048), (1283 / 4096), (1767 / 2048), (221 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(2565 / 8192), (3535 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3736 (h : ∀ c : ℂ, ‖c - (⟨(2567 / 8192), (3535 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1283 / 4096), (321 / 1024), (1767 / 2048), (221 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(2567 / 8192), (3535 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3737 (h : IntegerParameterRepelling ⟨313964843750, 861816406250, 704344649⟩) : (⟨(321 / 1024), (161 / 512), (441 / 512), (883 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3738 (h : IntegerParameterRepelling ⟨313964843750, 862792968750, 704344649⟩) : (⟨(321 / 1024), (161 / 512), (883 / 1024), (221 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3739 (h : IntegerParameterRepelling ⟨315429687500, 860351562500, 1408689294⟩) : (⟨(161 / 512), (81 / 256), (55 / 64), (441 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3740 (h : IntegerParameterRepelling ⟨315429687500, 862304687500, 1408689294⟩) : (⟨(161 / 512), (81 / 256), (441 / 512), (221 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3741 (h : ∀ c : ℂ, ‖c - (⟨(2561 / 8192), (3537 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(5 / 16), (1281 / 4096), (221 / 256), (1769 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(2561 / 8192), (3537 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3742 (h : ∀ c : ℂ, ‖c - (⟨(2563 / 8192), (3537 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1281 / 4096), (641 / 2048), (221 / 256), (1769 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(2563 / 8192), (3537 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3743 (h : ∀ c : ℂ, ‖c - (⟨(1281 / 4096), (3539 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(5 / 16), (641 / 2048), (1769 / 2048), (885 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1281 / 4096), (3539 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3744 (h : ∀ c : ℂ, ‖c - (⟨(2565 / 8192), (3537 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(641 / 2048), (1283 / 4096), (221 / 256), (1769 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(2565 / 8192), (3537 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3745 (h : ∀ c : ℂ, ‖c - (⟨(2567 / 8192), (3537 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1283 / 4096), (321 / 1024), (221 / 256), (1769 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(2567 / 8192), (3537 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3746 (h : ∀ c : ℂ, ‖c - (⟨(1283 / 4096), (3539 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(641 / 2048), (321 / 1024), (1769 / 2048), (885 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1283 / 4096), (3539 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3747 (h : ∀ c : ℂ, ‖c - (⟨(1281 / 4096), (3541 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(5 / 16), (641 / 2048), (885 / 1024), (1771 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1281 / 4096), (3541 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3748 (h : ∀ c : ℂ, ‖c - (⟨(1281 / 4096), (3543 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(5 / 16), (641 / 2048), (1771 / 2048), (443 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1281 / 4096), (3543 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3749 (h : ∀ c : ℂ, ‖c - (⟨(1283 / 4096), (3541 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(641 / 2048), (321 / 1024), (885 / 1024), (1771 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1283 / 4096), (3541 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3750 (h : ∀ c : ℂ, ‖c - (⟨(1283 / 4096), (3543 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(641 / 2048), (321 / 1024), (1771 / 2048), (443 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1283 / 4096), (3543 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3751 (h : IntegerParameterRepelling ⟨313720703125, 863525390625, 352172326⟩) : (⟨(321 / 1024), (643 / 2048), (221 / 256), (1769 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3752 (h : ∀ c : ℂ, ‖c - (⟨(1285 / 4096), (3539 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(321 / 1024), (643 / 2048), (1769 / 2048), (885 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1285 / 4096), (3539 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3753 (h : ∀ c : ℂ, ‖c - (⟨(1287 / 4096), (3537 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(643 / 2048), (161 / 512), (221 / 256), (1769 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1287 / 4096), (3537 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3754 (h : ∀ c : ℂ, ‖c - (⟨(1287 / 4096), (3539 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(643 / 2048), (161 / 512), (1769 / 2048), (885 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1287 / 4096), (3539 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3755 (h : ∀ c : ℂ, ‖c - (⟨(1285 / 4096), (3541 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(321 / 1024), (643 / 2048), (885 / 1024), (1771 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1285 / 4096), (3541 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3756 (h : ∀ c : ℂ, ‖c - (⟨(1285 / 4096), (3543 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(321 / 1024), (643 / 2048), (1771 / 2048), (443 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1285 / 4096), (3543 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3757 (h : ∀ c : ℂ, ‖c - (⟨(1287 / 4096), (3541 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(643 / 2048), (161 / 512), (885 / 1024), (1771 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1287 / 4096), (3541 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3758 (h : ∀ c : ℂ, ‖c - (⟨(1287 / 4096), (3543 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(643 / 2048), (161 / 512), (1771 / 2048), (443 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1287 / 4096), (3543 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3759 (h : ∀ c : ℂ, ‖c - (⟨(1281 / 4096), (1773 / 2048), (10312043428088987147 / 18889465931478580854784)⟩ : RationalRayDisk).center‖ ≤ ((10312043428088987147 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar) : (⟨(5 / 16), (641 / 2048), (443 / 512), (887 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1281 / 4096), (1773 / 2048), (10312043428088987147 / 18889465931478580854784)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3760 (h : ∀ c : ℂ, ‖c - (⟨(1283 / 4096), (1773 / 2048), (10312043428088987147 / 18889465931478580854784)⟩ : RationalRayDisk).center‖ ≤ ((10312043428088987147 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar) : (⟨(641 / 2048), (321 / 1024), (443 / 512), (887 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1283 / 4096), (1773 / 2048), (10312043428088987147 / 18889465931478580854784)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3761 (h : ∀ c : ℂ, ‖c - (⟨(641 / 2048), (1775 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(5 / 16), (321 / 1024), (887 / 1024), (111 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(641 / 2048), (1775 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3762 (h : ∀ c : ℂ, ‖c - (⟨(1285 / 4096), (3545 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(321 / 1024), (643 / 2048), (443 / 512), (1773 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1285 / 4096), (3545 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3763 (h : ∀ c : ℂ, ‖c - (⟨(1285 / 4096), (3547 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(321 / 1024), (643 / 2048), (1773 / 2048), (887 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1285 / 4096), (3547 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3764 (h : ∀ c : ℂ, ‖c - (⟨(1287 / 4096), (3545 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(643 / 2048), (161 / 512), (443 / 512), (1773 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1287 / 4096), (3545 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3765 (h : ∀ c : ℂ, ‖c - (⟨(1287 / 4096), (3547 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(643 / 2048), (161 / 512), (1773 / 2048), (887 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1287 / 4096), (3547 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3766 (h : ∀ c : ℂ, ‖c - (⟨(643 / 2048), (1775 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(321 / 1024), (161 / 512), (887 / 1024), (111 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(643 / 2048), (1775 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3767 (h : IntegerParameterRepelling ⟨314941406250, 863769531250, 704344649⟩) : (⟨(161 / 512), (323 / 1024), (221 / 256), (885 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3768 (h : IntegerParameterRepelling ⟨314941406250, 864746093750, 704344649⟩) : (⟨(161 / 512), (323 / 1024), (885 / 1024), (443 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3769 (h : IntegerParameterRepelling ⟨315917968750, 863769531250, 704344649⟩) : (⟨(323 / 1024), (81 / 256), (221 / 256), (885 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3770 (h : IntegerParameterRepelling ⟨315917968750, 864746093750, 704344649⟩) : (⟨(323 / 1024), (81 / 256), (885 / 1024), (443 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3771 (h : ∀ c : ℂ, ‖c - (⟨(1289 / 4096), (3545 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(161 / 512), (645 / 2048), (443 / 512), (1773 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1289 / 4096), (3545 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3772 (h : ∀ c : ℂ, ‖c - (⟨(1289 / 4096), (3547 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(161 / 512), (645 / 2048), (1773 / 2048), (887 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1289 / 4096), (3547 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3773 (h : ∀ c : ℂ, ‖c - (⟨(1291 / 4096), (3545 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(645 / 2048), (323 / 1024), (443 / 512), (1773 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1291 / 4096), (3545 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3774 (h : ∀ c : ℂ, ‖c - (⟨(1291 / 4096), (3547 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(645 / 2048), (323 / 1024), (1773 / 2048), (887 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1291 / 4096), (3547 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3775 (h : ∀ c : ℂ, ‖c - (⟨(1289 / 4096), (1775 / 2048), (10312043428088987147 / 18889465931478580854784)⟩ : RationalRayDisk).center‖ ≤ ((10312043428088987147 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar) : (⟨(161 / 512), (645 / 2048), (887 / 1024), (111 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1289 / 4096), (1775 / 2048), (10312043428088987147 / 18889465931478580854784)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3776 (h : ∀ c : ℂ, ‖c - (⟨(1291 / 4096), (1775 / 2048), (10312043428088987147 / 18889465931478580854784)⟩ : RationalRayDisk).center‖ ≤ ((10312043428088987147 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar) : (⟨(645 / 2048), (323 / 1024), (887 / 1024), (111 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1291 / 4096), (1775 / 2048), (10312043428088987147 / 18889465931478580854784)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3777 (h : IntegerParameterRepelling ⟨315917968750, 865722656250, 704344649⟩) : (⟨(323 / 1024), (81 / 256), (443 / 512), (887 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3778 (h : IntegerParameterRepelling ⟨315917968750, 866699218750, 704344649⟩) : (⟨(323 / 1024), (81 / 256), (887 / 1024), (111 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3779 (h : IntegerParameterRepelling ⟨318359375000, 861328125000, 2817378585⟩) : (⟨(81 / 256), (41 / 128), (55 / 64), (221 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3780 (h : IntegerParameterRepelling ⟨317382812500, 864257812500, 1408689294⟩) : (⟨(81 / 256), (163 / 512), (221 / 256), (443 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3781 (h : IntegerParameterRepelling ⟨317382812500, 866210937500, 1408689294⟩) : (⟨(81 / 256), (163 / 512), (443 / 512), (111 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3782 (h : IntegerParameterRepelling ⟨319335937500, 864257812500, 1408689294⟩) : (⟨(163 / 512), (41 / 128), (221 / 256), (443 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3783 (h : IntegerParameterRepelling ⟨319335937500, 866210937500, 1408689294⟩) : (⟨(163 / 512), (41 / 128), (443 / 512), (111 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3784 (h : ∀ c : ℂ, ‖c - (⟨(641 / 2048), (1777 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(5 / 16), (321 / 1024), (111 / 128), (889 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(641 / 2048), (1777 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3785 (h : ∀ c : ℂ, ‖c - (⟨(641 / 2048), (1779 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(5 / 16), (321 / 1024), (889 / 1024), (445 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(641 / 2048), (1779 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3786 (h : ∀ c : ℂ, ‖c - (⟨(643 / 2048), (1777 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(321 / 1024), (161 / 512), (111 / 128), (889 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(643 / 2048), (1777 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3787 (h : ∀ c : ℂ, ‖c - (⟨(643 / 2048), (1779 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(321 / 1024), (161 / 512), (889 / 1024), (445 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(643 / 2048), (1779 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3788 (h : ∀ c : ℂ, ‖c - (⟨(321 / 1024), (891 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(5 / 16), (161 / 512), (445 / 512), (223 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(321 / 1024), (891 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3789 (h : ∀ c : ℂ, ‖c - (⟨(645 / 2048), (1777 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(161 / 512), (323 / 1024), (111 / 128), (889 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(645 / 2048), (1777 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3790 (h : ∀ c : ℂ, ‖c - (⟨(645 / 2048), (1779 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(161 / 512), (323 / 1024), (889 / 1024), (445 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(645 / 2048), (1779 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3791 (h : ∀ c : ℂ, ‖c - (⟨(647 / 2048), (1777 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(323 / 1024), (81 / 256), (111 / 128), (889 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(647 / 2048), (1777 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3792 (h : ∀ c : ℂ, ‖c - (⟨(647 / 2048), (1779 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(323 / 1024), (81 / 256), (889 / 1024), (445 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(647 / 2048), (1779 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3793 (h : ∀ c : ℂ, ‖c - (⟨(645 / 2048), (891 / 1024), (659970779397695177407 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((659970779397695177407 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(161 / 512), (323 / 1024), (445 / 512), (223 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(645 / 2048), (891 / 1024), (659970779397695177407 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3794 (h : ∀ c : ℂ, ‖c - (⟨(647 / 2048), (1781 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(323 / 1024), (81 / 256), (445 / 512), (891 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(647 / 2048), (1781 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3795 (h : ∀ c : ℂ, ‖c - (⟨(647 / 2048), (1783 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(323 / 1024), (81 / 256), (891 / 1024), (223 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(647 / 2048), (1783 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3796 (h : ∀ c : ℂ, ‖c - (⟨(321 / 1024), (893 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(5 / 16), (161 / 512), (223 / 256), (447 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(321 / 1024), (893 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3797 (h : ∀ c : ℂ, ‖c - (⟨(321 / 1024), (895 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(5 / 16), (161 / 512), (447 / 512), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(321 / 1024), (895 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3798 (h : ∀ c : ℂ, ‖c - (⟨(323 / 1024), (893 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(161 / 512), (81 / 256), (223 / 256), (447 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(323 / 1024), (893 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3799 (h : ∀ c : ℂ, ‖c - (⟨(323 / 1024), (895 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(161 / 512), (81 / 256), (447 / 512), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(323 / 1024), (895 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3800 (h : IntegerParameterRepelling ⟨316894531250, 867675781250, 704344649⟩) : (⟨(81 / 256), (325 / 1024), (111 / 128), (889 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3801 (h : ∀ c : ℂ, ‖c - (⟨(649 / 2048), (1779 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(81 / 256), (325 / 1024), (889 / 1024), (445 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(649 / 2048), (1779 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3802 (h : IntegerParameterRepelling ⟨317871093750, 867675781250, 704344649⟩) : (⟨(325 / 1024), (163 / 512), (111 / 128), (889 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3803 (h : ∀ c : ℂ, ‖c - (⟨(651 / 2048), (1779 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(325 / 1024), (163 / 512), (889 / 1024), (445 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(651 / 2048), (1779 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3804 (h : ∀ c : ℂ, ‖c - (⟨(649 / 2048), (1781 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(81 / 256), (325 / 1024), (445 / 512), (891 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(649 / 2048), (1781 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3805 (h : ∀ c : ℂ, ‖c - (⟨(649 / 2048), (1783 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(81 / 256), (325 / 1024), (891 / 1024), (223 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(649 / 2048), (1783 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3806 (h : ∀ c : ℂ, ‖c - (⟨(651 / 2048), (1781 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(325 / 1024), (163 / 512), (445 / 512), (891 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(651 / 2048), (1781 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3807 (h : ∀ c : ℂ, ‖c - (⟨(651 / 2048), (1783 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(325 / 1024), (163 / 512), (891 / 1024), (223 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(651 / 2048), (1783 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3808 (h : IntegerParameterRepelling ⟨319335937500, 868164062500, 1408689294⟩) : (⟨(163 / 512), (41 / 128), (111 / 128), (445 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3809 (h : IntegerParameterRepelling ⟨319335937500, 870117187500, 1408689294⟩) : (⟨(163 / 512), (41 / 128), (445 / 512), (223 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3810 (h : ∀ c : ℂ, ‖c - (⟨(649 / 2048), (893 / 1024), (659970779397695177407 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((659970779397695177407 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(81 / 256), (325 / 1024), (223 / 256), (447 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(649 / 2048), (893 / 1024), (659970779397695177407 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3811 (h : ∀ c : ℂ, ‖c - (⟨(651 / 2048), (893 / 1024), (659970779397695177407 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((659970779397695177407 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(325 / 1024), (163 / 512), (223 / 256), (447 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(651 / 2048), (893 / 1024), (659970779397695177407 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3812 (h : ∀ c : ℂ, ‖c - (⟨(325 / 1024), (895 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(81 / 256), (163 / 512), (447 / 512), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(325 / 1024), (895 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3813 (h : IntegerParameterRepelling ⟨319335937500, 872070312500, 1408689294⟩) : (⟨(163 / 512), (41 / 128), (223 / 256), (447 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3814 (h : IntegerParameterRepelling ⟨319335937500, 874023437500, 1408689294⟩) : (⟨(163 / 512), (41 / 128), (447 / 512), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3815 (h : IntegerParameterRepelling ⟨324218750000, 863281250000, 5634757166⟩) : (⟨(41 / 128), (21 / 64), (55 / 64), (111 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3816 (h : IntegerParameterRepelling ⟨322265625000, 869140625000, 2817378585⟩) : (⟨(41 / 128), (83 / 256), (111 / 128), (223 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3817 (h : IntegerParameterRepelling ⟨321289062500, 872070312500, 1408689294⟩) : (⟨(41 / 128), (165 / 512), (223 / 256), (447 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3818 (h : IntegerParameterRepelling ⟨321289062500, 874023437500, 1408689294⟩) : (⟨(41 / 128), (165 / 512), (447 / 512), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3819 (h : IntegerParameterRepelling ⟨323242187500, 872070312500, 1408689294⟩) : (⟨(165 / 512), (83 / 256), (223 / 256), (447 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3820 (h : IntegerParameterRepelling ⟨323242187500, 874023437500, 1408689294⟩) : (⟨(165 / 512), (83 / 256), (447 / 512), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3821 (h : IntegerParameterRepelling ⟨326171875000, 869140625000, 2817378585⟩) : (⟨(83 / 256), (21 / 64), (111 / 128), (223 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3822 (h : IntegerParameterRepelling ⟨326171875000, 873046875000, 2817378585⟩) : (⟨(83 / 256), (21 / 64), (223 / 256), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3823 (h : IntegerParameterRepelling ⟨335937500000, 851562500000, 11269514329⟩) : (⟨(21 / 64), (11 / 32), (27 / 32), (55 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3824 (h : IntegerParameterRepelling ⟨335937500000, 867187500000, 11269514329⟩) : (⟨(21 / 64), (11 / 32), (55 / 64), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3825 (h : IntegerParameterRepelling ⟨359375000000, 828125000000, 22539028654⟩) : (⟨(11 / 32), (3 / 8), (13 / 16), (27 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3826 (h : IntegerParameterRepelling ⟨359375000000, 859375000000, 22539028654⟩) : (⟨(11 / 32), (3 / 8), (27 / 32), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3827 (h : ∀ c : ℂ, ‖c - (⟨(33 / 128), (113 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1 / 4), (17 / 64), (7 / 8), (57 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(33 / 128), (113 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3828 (h : ∀ c : ℂ, ‖c - (⟨(33 / 128), (115 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1 / 4), (17 / 64), (57 / 64), (29 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(33 / 128), (115 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3829 (h : ∀ c : ℂ, ‖c - (⟨(69 / 256), (113 / 128), (10559532470363122838505 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((10559532470363122838505 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(17 / 64), (35 / 128), (7 / 8), (57 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(69 / 256), (113 / 128), (10559532470363122838505 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3830 (h : ∀ c : ℂ, ‖c - (⟨(71 / 256), (225 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(35 / 128), (9 / 32), (7 / 8), (113 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(71 / 256), (225 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3831 (h : ∀ c : ℂ, ‖c - (⟨(71 / 256), (227 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(35 / 128), (9 / 32), (113 / 128), (57 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(71 / 256), (227 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3832 (h : ∀ c : ℂ, ‖c - (⟨(35 / 128), (115 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(17 / 64), (9 / 32), (57 / 64), (29 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(35 / 128), (115 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3833 (h : ∀ c : ℂ, ‖c - (⟨(33 / 128), (117 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1 / 4), (17 / 64), (29 / 32), (59 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(33 / 128), (117 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3834 (h : ∀ c : ℂ, ‖c - (⟨(33 / 128), (119 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1 / 4), (17 / 64), (59 / 64), (15 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(33 / 128), (119 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3835 (h : ∀ c : ℂ, ‖c - (⟨(35 / 128), (117 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(17 / 64), (9 / 32), (29 / 32), (59 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(35 / 128), (117 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3836 (h : ∀ c : ℂ, ‖c - (⟨(35 / 128), (119 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(17 / 64), (9 / 32), (59 / 64), (15 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(35 / 128), (119 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3837 (h : ∀ c : ℂ, ‖c - (⟨(73 / 256), (225 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(9 / 32), (37 / 128), (7 / 8), (113 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(73 / 256), (225 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3838 (h : ∀ c : ℂ, ‖c - (⟨(73 / 256), (227 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(9 / 32), (37 / 128), (113 / 128), (57 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(73 / 256), (227 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3839 (h : ∀ c : ℂ, ‖c - (⟨(75 / 256), (225 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(37 / 128), (19 / 64), (7 / 8), (113 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(75 / 256), (225 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

end Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalParameterCover
