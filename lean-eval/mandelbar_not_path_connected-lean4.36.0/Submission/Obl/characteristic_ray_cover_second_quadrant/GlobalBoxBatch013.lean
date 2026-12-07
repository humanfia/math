import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_second_quadrant.GlobalBoxBatch012

open Complex Set Filter Topology Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar
open Submission.Obl.relative_characteristic_wake
open Submission.Obl.localized_attachment_neutral_data

namespace Submission.Obl.characteristic_ray_cover_second_quadrant.GlobalParameterCover

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalBox1664 (h : IntegerParameterRepelling ⟨-1166442871094, 179260253906, 88043084⟩) : (⟨(-2389 / 2048), (-9555 / 8192), (367 / 2048), (1469 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1665 (h : IntegerParameterRepelling ⟨-1166442871094, 179382324219, 88043084⟩) : (⟨(-2389 / 2048), (-9555 / 8192), (1469 / 8192), (735 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1666 (h : IntegerParameterRepelling ⟨-1166320800781, 179260253906, 88043084⟩) : (⟨(-9555 / 8192), (-4777 / 4096), (367 / 2048), (1469 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1667 (h : IntegerParameterRepelling ⟨-1166320800781, 179382324219, 88043084⟩) : (⟨(-9555 / 8192), (-4777 / 4096), (1469 / 8192), (735 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1668 (h : IntegerParameterRepelling ⟨-1166381835938, 179565429688, 176086165⟩) : (⟨(-2389 / 2048), (-4777 / 4096), (735 / 4096), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1669 (h : IntegerParameterRepelling ⟨-1166198730469, 179260253906, 88043084⟩) : (⟨(-4777 / 4096), (-9553 / 8192), (367 / 2048), (1469 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1670 (h : IntegerParameterRepelling ⟨-1166198730469, 179382324219, 88043084⟩) : (⟨(-4777 / 4096), (-9553 / 8192), (1469 / 8192), (735 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1671 (h : IntegerParameterRepelling ⟨-1166076660156, 179260253906, 88043084⟩) : (⟨(-9553 / 8192), (-597 / 512), (367 / 2048), (1469 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1672 (h : IntegerParameterRepelling ⟨-1166076660156, 179382324219, 88043084⟩) : (⟨(-9553 / 8192), (-597 / 512), (1469 / 8192), (735 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1673 (h : IntegerParameterRepelling ⟨-1166137695312, 179565429688, 176086165⟩) : (⟨(-4777 / 4096), (-597 / 512), (735 / 4096), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1674 (h : IntegerParameterRepelling ⟨-1165039062500, 176757812500, 1408689294⟩) : (⟨(-597 / 512), (-149 / 128), (45 / 256), (91 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1675 (h : IntegerParameterRepelling ⟨-1165771484375, 177978515625, 352172326⟩) : (⟨(-597 / 512), (-2387 / 2048), (91 / 512), (365 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1676 (h : ∀ c : ℂ, ‖c - (⟨(-9551 / 8192), (1461 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-597 / 512), (-4775 / 4096), (365 / 2048), (731 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-9551 / 8192), (1461 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1677 (h : IntegerParameterRepelling ⟨-1165893554688, 178588867188, 176086165⟩) : (⟨(-597 / 512), (-4775 / 4096), (731 / 4096), (183 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1678 (h : ∀ c : ℂ, ‖c - (⟨(-9549 / 8192), (1461 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-4775 / 4096), (-2387 / 2048), (365 / 2048), (731 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-9549 / 8192), (1461 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1679 (h : IntegerParameterRepelling ⟨-1165649414062, 178588867188, 176086165⟩) : (⟨(-4775 / 4096), (-2387 / 2048), (731 / 4096), (183 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1680 (h : IntegerParameterRepelling ⟨-1165283203125, 177978515625, 352172326⟩) : (⟨(-2387 / 2048), (-1193 / 1024), (91 / 512), (365 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1681 (h : ∀ c : ℂ, ‖c - (⟨(-9547 / 8192), (1461 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-2387 / 2048), (-4773 / 4096), (365 / 2048), (731 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-9547 / 8192), (1461 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1682 (h : ∀ c : ℂ, ‖c - (⟨(-9547 / 8192), (1463 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-2387 / 2048), (-4773 / 4096), (731 / 4096), (183 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-9547 / 8192), (1463 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1683 (h : ∀ c : ℂ, ‖c - (⟨(-9545 / 8192), (1461 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-4773 / 4096), (-1193 / 1024), (365 / 2048), (731 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-9545 / 8192), (1461 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1684 (h : ∀ c : ℂ, ‖c - (⟨(-9545 / 8192), (1463 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-4773 / 4096), (-1193 / 1024), (731 / 4096), (183 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-9545 / 8192), (1463 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1685 (h : ∀ c : ℂ, ‖c - (⟨(-19103 / 16384), (2929 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-597 / 512), (-9551 / 8192), (183 / 1024), (1465 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-19103 / 16384), (2929 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1686 (h : ∀ c : ℂ, ‖c - (⟨(-19103 / 16384), (2931 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-597 / 512), (-9551 / 8192), (1465 / 8192), (733 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-19103 / 16384), (2931 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1687 (h : ∀ c : ℂ, ‖c - (⟨(-19101 / 16384), (1465 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-9551 / 8192), (-4775 / 4096), (183 / 1024), (733 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-19101 / 16384), (1465 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1688 (h : ∀ c : ℂ, ‖c - (⟨(-19103 / 16384), (2933 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-597 / 512), (-9551 / 8192), (733 / 4096), (1467 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-19103 / 16384), (2933 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1689 (h : ∀ c : ℂ, ‖c - (⟨(-19103 / 16384), (2935 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-597 / 512), (-9551 / 8192), (1467 / 8192), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-19103 / 16384), (2935 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1690 (h : ∀ c : ℂ, ‖c - (⟨(-19101 / 16384), (2933 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-9551 / 8192), (-4775 / 4096), (733 / 4096), (1467 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-19101 / 16384), (2933 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1691 (h : ∀ c : ℂ, ‖c - (⟨(-19101 / 16384), (2935 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-9551 / 8192), (-4775 / 4096), (1467 / 8192), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-19101 / 16384), (2935 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1692 (h : ∀ c : ℂ, ‖c - (⟨(-19099 / 16384), (1465 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-4775 / 4096), (-9549 / 8192), (183 / 1024), (733 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-19099 / 16384), (1465 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1693 (h : ∀ c : ℂ, ‖c - (⟨(-19097 / 16384), (1465 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-9549 / 8192), (-2387 / 2048), (183 / 1024), (733 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-19097 / 16384), (1465 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1694 (h : ∀ c : ℂ, ‖c - (⟨(-19099 / 16384), (2933 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-4775 / 4096), (-9549 / 8192), (733 / 4096), (1467 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-19099 / 16384), (2933 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1695 (h : ∀ c : ℂ, ‖c - (⟨(-19099 / 16384), (2935 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-4775 / 4096), (-9549 / 8192), (1467 / 8192), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-19099 / 16384), (2935 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1696 (h : ∀ c : ℂ, ‖c - (⟨(-19097 / 16384), (2933 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-9549 / 8192), (-2387 / 2048), (733 / 4096), (1467 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-19097 / 16384), (2933 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1697 (h : ∀ c : ℂ, ‖c - (⟨(-19097 / 16384), (2935 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-9549 / 8192), (-2387 / 2048), (1467 / 8192), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-19097 / 16384), (2935 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1698 (h : IntegerParameterRepelling ⟨-1165954589844, 179260253906, 88043084⟩) : (⟨(-597 / 512), (-9551 / 8192), (367 / 2048), (1469 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1699 (h : IntegerParameterRepelling ⟨-1165954589844, 179382324219, 88043084⟩) : (⟨(-597 / 512), (-9551 / 8192), (1469 / 8192), (735 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1700 (h : IntegerParameterRepelling ⟨-1165832519531, 179260253906, 88043084⟩) : (⟨(-9551 / 8192), (-4775 / 4096), (367 / 2048), (1469 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1701 (h : IntegerParameterRepelling ⟨-1165832519531, 179382324219, 88043084⟩) : (⟨(-9551 / 8192), (-4775 / 4096), (1469 / 8192), (735 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1702 (h : IntegerParameterRepelling ⟨-1165893554688, 179565429688, 176086165⟩) : (⟨(-597 / 512), (-4775 / 4096), (735 / 4096), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1703 (h : IntegerParameterRepelling ⟨-1165710449219, 179260253906, 88043084⟩) : (⟨(-4775 / 4096), (-9549 / 8192), (367 / 2048), (1469 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1704 (h : IntegerParameterRepelling ⟨-1165710449219, 179382324219, 88043084⟩) : (⟨(-4775 / 4096), (-9549 / 8192), (1469 / 8192), (735 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1705 (h : ∀ c : ℂ, ‖c - (⟨(-19097 / 16384), (2937 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-9549 / 8192), (-2387 / 2048), (367 / 2048), (1469 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-19097 / 16384), (2937 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1706 (h : IntegerParameterRepelling ⟨-1165588378906, 179382324219, 88043084⟩) : (⟨(-9549 / 8192), (-2387 / 2048), (1469 / 8192), (735 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1707 (h : IntegerParameterRepelling ⟨-1165649414062, 179565429688, 176086165⟩) : (⟨(-4775 / 4096), (-2387 / 2048), (735 / 4096), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1708 (h : ∀ c : ℂ, ‖c - (⟨(-19095 / 16384), (1465 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-2387 / 2048), (-9547 / 8192), (183 / 1024), (733 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-19095 / 16384), (1465 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1709 (h : ∀ c : ℂ, ‖c - (⟨(-19093 / 16384), (1465 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-9547 / 8192), (-4773 / 4096), (183 / 1024), (733 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-19093 / 16384), (1465 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1710 (h : ∀ c : ℂ, ‖c - (⟨(-19095 / 16384), (2933 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-2387 / 2048), (-9547 / 8192), (733 / 4096), (1467 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-19095 / 16384), (2933 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1711 (h : ∀ c : ℂ, ‖c - (⟨(-19095 / 16384), (2935 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-2387 / 2048), (-9547 / 8192), (1467 / 8192), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-19095 / 16384), (2935 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1712 (h : ∀ c : ℂ, ‖c - (⟨(-19093 / 16384), (2933 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-9547 / 8192), (-4773 / 4096), (733 / 4096), (1467 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-19093 / 16384), (2933 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1713 (h : ∀ c : ℂ, ‖c - (⟨(-19093 / 16384), (2935 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-9547 / 8192), (-4773 / 4096), (1467 / 8192), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-19093 / 16384), (2935 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1714 (h : ∀ c : ℂ, ‖c - (⟨(-19091 / 16384), (1465 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-4773 / 4096), (-9545 / 8192), (183 / 1024), (733 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-19091 / 16384), (1465 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1715 (h : ∀ c : ℂ, ‖c - (⟨(-19089 / 16384), (1465 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-9545 / 8192), (-1193 / 1024), (183 / 1024), (733 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-19089 / 16384), (1465 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1716 (h : ∀ c : ℂ, ‖c - (⟨(-19091 / 16384), (2933 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-4773 / 4096), (-9545 / 8192), (733 / 4096), (1467 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-19091 / 16384), (2933 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1717 (h : ∀ c : ℂ, ‖c - (⟨(-19091 / 16384), (2935 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-4773 / 4096), (-9545 / 8192), (1467 / 8192), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-19091 / 16384), (2935 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1718 (h : ∀ c : ℂ, ‖c - (⟨(-19089 / 16384), (1467 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-9545 / 8192), (-1193 / 1024), (733 / 4096), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-19089 / 16384), (1467 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1719 (h : ∀ c : ℂ, ‖c - (⟨(-19095 / 16384), (2937 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-2387 / 2048), (-9547 / 8192), (367 / 2048), (1469 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-19095 / 16384), (2937 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1720 (h : IntegerParameterRepelling ⟨-1165466308594, 179382324219, 88043084⟩) : (⟨(-2387 / 2048), (-9547 / 8192), (1469 / 8192), (735 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1721 (h : ∀ c : ℂ, ‖c - (⟨(-19093 / 16384), (2937 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-9547 / 8192), (-4773 / 4096), (367 / 2048), (1469 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-19093 / 16384), (2937 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1722 (h : IntegerParameterRepelling ⟨-1165344238281, 179382324219, 88043084⟩) : (⟨(-9547 / 8192), (-4773 / 4096), (1469 / 8192), (735 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1723 (h : IntegerParameterRepelling ⟨-1165405273438, 179565429688, 176086165⟩) : (⟨(-2387 / 2048), (-4773 / 4096), (735 / 4096), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1724 (h : ∀ c : ℂ, ‖c - (⟨(-19091 / 16384), (2937 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-4773 / 4096), (-9545 / 8192), (367 / 2048), (1469 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-19091 / 16384), (2937 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1725 (h : IntegerParameterRepelling ⟨-1165222167969, 179382324219, 88043084⟩) : (⟨(-4773 / 4096), (-9545 / 8192), (1469 / 8192), (735 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1726 (h : ∀ c : ℂ, ‖c - (⟨(-19089 / 16384), (2937 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-9545 / 8192), (-1193 / 1024), (367 / 2048), (1469 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-19089 / 16384), (2937 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1727 (h : IntegerParameterRepelling ⟨-1165100097656, 179382324219, 88043084⟩) : (⟨(-9545 / 8192), (-1193 / 1024), (1469 / 8192), (735 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1728 (h : IntegerParameterRepelling ⟨-1165161132812, 179565429688, 176086165⟩) : (⟨(-4773 / 4096), (-1193 / 1024), (735 / 4096), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1729 (h : IntegerParameterRepelling ⟨-1164794921875, 177978515625, 352172326⟩) : (⟨(-1193 / 1024), (-2385 / 2048), (91 / 512), (365 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1730 (h : IntegerParameterRepelling ⟨-1164794921875, 178466796875, 352172326⟩) : (⟨(-1193 / 1024), (-2385 / 2048), (365 / 2048), (183 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1731 (h : IntegerParameterRepelling ⟨-1164306640625, 177978515625, 352172326⟩) : (⟨(-2385 / 2048), (-149 / 128), (91 / 512), (365 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1732 (h : IntegerParameterRepelling ⟨-1164306640625, 178466796875, 352172326⟩) : (⟨(-2385 / 2048), (-149 / 128), (365 / 2048), (183 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1733 (h : ∀ c : ℂ, ‖c - (⟨(-19087 / 16384), (1465 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-1193 / 1024), (-9543 / 8192), (183 / 1024), (733 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-19087 / 16384), (1465 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1734 (h : ∀ c : ℂ, ‖c - (⟨(-19085 / 16384), (1465 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-9543 / 8192), (-4771 / 4096), (183 / 1024), (733 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-19085 / 16384), (1465 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1735 (h : ∀ c : ℂ, ‖c - (⟨(-19087 / 16384), (1467 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-1193 / 1024), (-9543 / 8192), (733 / 4096), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-19087 / 16384), (1467 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1736 (h : ∀ c : ℂ, ‖c - (⟨(-19085 / 16384), (1467 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-9543 / 8192), (-4771 / 4096), (733 / 4096), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-19085 / 16384), (1467 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1737 (h : ∀ c : ℂ, ‖c - (⟨(-9541 / 8192), (1465 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-4771 / 4096), (-2385 / 2048), (183 / 1024), (733 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-9541 / 8192), (1465 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1738 (h : ∀ c : ℂ, ‖c - (⟨(-19083 / 16384), (1467 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-4771 / 4096), (-9541 / 8192), (733 / 4096), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-19083 / 16384), (1467 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1739 (h : ∀ c : ℂ, ‖c - (⟨(-19081 / 16384), (1467 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-9541 / 8192), (-2385 / 2048), (733 / 4096), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-19081 / 16384), (1467 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1740 (h : ∀ c : ℂ, ‖c - (⟨(-19087 / 16384), (2937 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-1193 / 1024), (-9543 / 8192), (367 / 2048), (1469 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-19087 / 16384), (2937 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1741 (h : ∀ c : ℂ, ‖c - (⟨(-19087 / 16384), (2939 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-1193 / 1024), (-9543 / 8192), (1469 / 8192), (735 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-19087 / 16384), (2939 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1742 (h : ∀ c : ℂ, ‖c - (⟨(-19085 / 16384), (2937 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-9543 / 8192), (-4771 / 4096), (367 / 2048), (1469 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-19085 / 16384), (2937 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1743 (h : ∀ c : ℂ, ‖c - (⟨(-19085 / 16384), (2939 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-9543 / 8192), (-4771 / 4096), (1469 / 8192), (735 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-19085 / 16384), (2939 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1744 (h : IntegerParameterRepelling ⟨-1164916992188, 179565429688, 176086165⟩) : (⟨(-1193 / 1024), (-4771 / 4096), (735 / 4096), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1745 (h : ∀ c : ℂ, ‖c - (⟨(-19083 / 16384), (2937 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-4771 / 4096), (-9541 / 8192), (367 / 2048), (1469 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-19083 / 16384), (2937 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1746 (h : ∀ c : ℂ, ‖c - (⟨(-19083 / 16384), (2939 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-4771 / 4096), (-9541 / 8192), (1469 / 8192), (735 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-19083 / 16384), (2939 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1747 (h : ∀ c : ℂ, ‖c - (⟨(-19081 / 16384), (2937 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-9541 / 8192), (-2385 / 2048), (367 / 2048), (1469 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-19081 / 16384), (2937 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1748 (h : ∀ c : ℂ, ‖c - (⟨(-19081 / 16384), (2939 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-9541 / 8192), (-2385 / 2048), (1469 / 8192), (735 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-19081 / 16384), (2939 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1749 (h : IntegerParameterRepelling ⟨-1164672851562, 179565429688, 176086165⟩) : (⟨(-4771 / 4096), (-2385 / 2048), (735 / 4096), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1750 (h : ∀ c : ℂ, ‖c - (⟨(-9539 / 8192), (1465 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-2385 / 2048), (-4769 / 4096), (183 / 1024), (733 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-9539 / 8192), (1465 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1751 (h : ∀ c : ℂ, ‖c - (⟨(-19079 / 16384), (1467 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-2385 / 2048), (-9539 / 8192), (733 / 4096), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-19079 / 16384), (1467 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1752 (h : ∀ c : ℂ, ‖c - (⟨(-19077 / 16384), (1467 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-9539 / 8192), (-4769 / 4096), (733 / 4096), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-19077 / 16384), (1467 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1753 (h : ∀ c : ℂ, ‖c - (⟨(-9537 / 8192), (1465 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-4769 / 4096), (-149 / 128), (183 / 1024), (733 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-9537 / 8192), (1465 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1754 (h : ∀ c : ℂ, ‖c - (⟨(-19075 / 16384), (1467 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-4769 / 4096), (-9537 / 8192), (733 / 4096), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-19075 / 16384), (1467 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1755 (h : ∀ c : ℂ, ‖c - (⟨(-19073 / 16384), (1467 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-9537 / 8192), (-149 / 128), (733 / 4096), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-19073 / 16384), (1467 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1756 (h : ∀ c : ℂ, ‖c - (⟨(-19079 / 16384), (2937 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-2385 / 2048), (-9539 / 8192), (367 / 2048), (1469 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-19079 / 16384), (2937 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1757 (h : ∀ c : ℂ, ‖c - (⟨(-19079 / 16384), (2939 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-2385 / 2048), (-9539 / 8192), (1469 / 8192), (735 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-19079 / 16384), (2939 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1758 (h : ∀ c : ℂ, ‖c - (⟨(-19077 / 16384), (2937 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-9539 / 8192), (-4769 / 4096), (367 / 2048), (1469 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-19077 / 16384), (2937 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1759 (h : ∀ c : ℂ, ‖c - (⟨(-19077 / 16384), (2939 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-9539 / 8192), (-4769 / 4096), (1469 / 8192), (735 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-19077 / 16384), (2939 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1760 (h : IntegerParameterRepelling ⟨-1164428710938, 179565429688, 176086165⟩) : (⟨(-2385 / 2048), (-4769 / 4096), (735 / 4096), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1761 (h : ∀ c : ℂ, ‖c - (⟨(-19075 / 16384), (1469 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-4769 / 4096), (-9537 / 8192), (367 / 2048), (735 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-19075 / 16384), (1469 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1762 (h : ∀ c : ℂ, ‖c - (⟨(-19073 / 16384), (1469 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-9537 / 8192), (-149 / 128), (367 / 2048), (735 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-19073 / 16384), (1469 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1763 (h : IntegerParameterRepelling ⟨-1164184570312, 179565429688, 176086165⟩) : (⟨(-4769 / 4096), (-149 / 128), (735 / 4096), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1764 : (⟨(-75 / 64), (-299 / 256), (23 / 128), (47 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.target (by decide +kernel)

theorem globalBox1765 (h : IntegerParameterRepelling ⟨-1169921875000, 185546875000, 2817378585⟩) : (⟨(-75 / 64), (-299 / 256), (47 / 256), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1766 : (⟨(-299 / 256), (-1195 / 1024), (23 / 128), (185 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.target (by decide +kernel)

theorem globalBox1767 : (⟨(-299 / 256), (-2391 / 2048), (185 / 1024), (93 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.target (by decide +kernel)

theorem globalBox1768 : (⟨(-2391 / 2048), (-1195 / 1024), (185 / 1024), (371 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.target (by decide +kernel)

theorem globalBox1769 (h : IntegerParameterRepelling ⟨-1167236328125, 181396484375, 352172326⟩) : (⟨(-2391 / 2048), (-1195 / 1024), (371 / 2048), (93 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1770 (h : IntegerParameterRepelling ⟨-1166748046875, 179931640625, 352172326⟩) : (⟨(-1195 / 1024), (-2389 / 2048), (23 / 128), (369 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1771 (h : IntegerParameterRepelling ⟨-1166748046875, 180419921875, 352172326⟩) : (⟨(-1195 / 1024), (-2389 / 2048), (369 / 2048), (185 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1772 (h : IntegerParameterRepelling ⟨-1166259765625, 179931640625, 352172326⟩) : (⟨(-2389 / 2048), (-597 / 512), (23 / 128), (369 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1773 (h : IntegerParameterRepelling ⟨-1166259765625, 180419921875, 352172326⟩) : (⟨(-2389 / 2048), (-597 / 512), (369 / 2048), (185 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1774 (h : IntegerParameterRepelling ⟨-1166748046875, 180908203125, 352172326⟩) : (⟨(-1195 / 1024), (-2389 / 2048), (185 / 1024), (371 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1775 (h : IntegerParameterRepelling ⟨-1166748046875, 181396484375, 352172326⟩) : (⟨(-1195 / 1024), (-2389 / 2048), (371 / 2048), (93 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1776 (h : IntegerParameterRepelling ⟨-1166259765625, 180908203125, 352172326⟩) : (⟨(-2389 / 2048), (-597 / 512), (185 / 1024), (371 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1777 (h : IntegerParameterRepelling ⟨-1166259765625, 181396484375, 352172326⟩) : (⟨(-2389 / 2048), (-597 / 512), (371 / 2048), (93 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1778 (h : IntegerParameterRepelling ⟨-1167480468750, 182128906250, 704344649⟩) : (⟨(-299 / 256), (-1195 / 1024), (93 / 512), (187 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1779 (h : IntegerParameterRepelling ⟨-1167480468750, 183105468750, 704344649⟩) : (⟨(-299 / 256), (-1195 / 1024), (187 / 1024), (47 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1780 (h : IntegerParameterRepelling ⟨-1166503906250, 182128906250, 704344649⟩) : (⟨(-1195 / 1024), (-597 / 512), (93 / 512), (187 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1781 (h : IntegerParameterRepelling ⟨-1166503906250, 183105468750, 704344649⟩) : (⟨(-1195 / 1024), (-597 / 512), (187 / 1024), (47 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1782 (h : IntegerParameterRepelling ⟨-1165771484375, 179931640625, 352172326⟩) : (⟨(-597 / 512), (-2387 / 2048), (23 / 128), (369 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1783 (h : IntegerParameterRepelling ⟨-1165771484375, 180419921875, 352172326⟩) : (⟨(-597 / 512), (-2387 / 2048), (369 / 2048), (185 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1784 (h : IntegerParameterRepelling ⟨-1165283203125, 179931640625, 352172326⟩) : (⟨(-2387 / 2048), (-1193 / 1024), (23 / 128), (369 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1785 (h : IntegerParameterRepelling ⟨-1165283203125, 180419921875, 352172326⟩) : (⟨(-2387 / 2048), (-1193 / 1024), (369 / 2048), (185 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1786 (h : IntegerParameterRepelling ⟨-1165527343750, 181152343750, 704344649⟩) : (⟨(-597 / 512), (-1193 / 1024), (185 / 1024), (93 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1787 (h : IntegerParameterRepelling ⟨-1164794921875, 179931640625, 352172326⟩) : (⟨(-1193 / 1024), (-2385 / 2048), (23 / 128), (369 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1788 (h : IntegerParameterRepelling ⟨-1164794921875, 180419921875, 352172326⟩) : (⟨(-1193 / 1024), (-2385 / 2048), (369 / 2048), (185 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1789 (h : IntegerParameterRepelling ⟨-1164306640625, 179931640625, 352172326⟩) : (⟨(-2385 / 2048), (-149 / 128), (23 / 128), (369 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1790 (h : IntegerParameterRepelling ⟨-1164306640625, 180419921875, 352172326⟩) : (⟨(-2385 / 2048), (-149 / 128), (369 / 2048), (185 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1791 (h : IntegerParameterRepelling ⟨-1164550781250, 181152343750, 704344649⟩) : (⟨(-1193 / 1024), (-149 / 128), (185 / 1024), (93 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

end Submission.Obl.characteristic_ray_cover_second_quadrant.GlobalParameterCover
