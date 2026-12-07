import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_second_quadrant.GlobalBoxBatch013

open Complex Set Filter Topology Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar
open Submission.Obl.relative_characteristic_wake
open Submission.Obl.localized_attachment_neutral_data

namespace Submission.Obl.characteristic_ray_cover_second_quadrant.GlobalParameterCover

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalBox1792 (h : IntegerParameterRepelling ⟨-1165527343750, 182128906250, 704344649⟩) : (⟨(-597 / 512), (-1193 / 1024), (93 / 512), (187 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1793 (h : IntegerParameterRepelling ⟨-1165527343750, 183105468750, 704344649⟩) : (⟨(-597 / 512), (-1193 / 1024), (187 / 1024), (47 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1794 (h : IntegerParameterRepelling ⟨-1164550781250, 182128906250, 704344649⟩) : (⟨(-1193 / 1024), (-149 / 128), (93 / 512), (187 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1795 (h : IntegerParameterRepelling ⟨-1164550781250, 183105468750, 704344649⟩) : (⟨(-1193 / 1024), (-149 / 128), (187 / 1024), (47 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1796 (h : IntegerParameterRepelling ⟨-1166015625000, 185546875000, 2817378585⟩) : (⟨(-299 / 256), (-149 / 128), (47 / 256), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1797 (h : IntegerParameterRepelling ⟨-1162109375000, 173828125000, 2817378585⟩) : (⟨(-149 / 128), (-297 / 256), (11 / 64), (45 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1798 (h : IntegerParameterRepelling ⟨-1163085937500, 176757812500, 1408689294⟩) : (⟨(-149 / 128), (-595 / 512), (45 / 256), (91 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1799 (h : IntegerParameterRepelling ⟨-1163818359375, 177978515625, 352172326⟩) : (⟨(-149 / 128), (-2383 / 2048), (91 / 512), (365 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1800 (h : IntegerParameterRepelling ⟨-1163818359375, 178466796875, 352172326⟩) : (⟨(-149 / 128), (-2383 / 2048), (365 / 2048), (183 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1801 (h : IntegerParameterRepelling ⟨-1163330078125, 177978515625, 352172326⟩) : (⟨(-2383 / 2048), (-1191 / 1024), (91 / 512), (365 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1802 (h : IntegerParameterRepelling ⟨-1163330078125, 178466796875, 352172326⟩) : (⟨(-2383 / 2048), (-1191 / 1024), (365 / 2048), (183 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1803 (h : ∀ c : ℂ, ‖c - (⟨(-9535 / 8192), (1465 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-149 / 128), (-4767 / 4096), (183 / 1024), (733 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-9535 / 8192), (1465 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1804 (h : ∀ c : ℂ, ‖c - (⟨(-19071 / 16384), (1467 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-149 / 128), (-9535 / 8192), (733 / 4096), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-19071 / 16384), (1467 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1805 (h : ∀ c : ℂ, ‖c - (⟨(-19069 / 16384), (1467 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-9535 / 8192), (-4767 / 4096), (733 / 4096), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-19069 / 16384), (1467 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1806 (h : ∀ c : ℂ, ‖c - (⟨(-9533 / 8192), (1465 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-4767 / 4096), (-2383 / 2048), (183 / 1024), (733 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-9533 / 8192), (1465 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1807 (h : ∀ c : ℂ, ‖c - (⟨(-9533 / 8192), (1467 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-4767 / 4096), (-2383 / 2048), (733 / 4096), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-9533 / 8192), (1467 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1808 (h : ∀ c : ℂ, ‖c - (⟨(-19071 / 16384), (1469 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-149 / 128), (-9535 / 8192), (367 / 2048), (735 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-19071 / 16384), (1469 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1809 (h : ∀ c : ℂ, ‖c - (⟨(-19069 / 16384), (1469 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-9535 / 8192), (-4767 / 4096), (367 / 2048), (735 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-19069 / 16384), (1469 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1810 (h : IntegerParameterRepelling ⟨-1163940429688, 179565429688, 176086165⟩) : (⟨(-149 / 128), (-4767 / 4096), (735 / 4096), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1811 (h : ∀ c : ℂ, ‖c - (⟨(-19067 / 16384), (1469 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-4767 / 4096), (-9533 / 8192), (367 / 2048), (735 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-19067 / 16384), (1469 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1812 (h : ∀ c : ℂ, ‖c - (⟨(-19065 / 16384), (1469 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-9533 / 8192), (-2383 / 2048), (367 / 2048), (735 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-19065 / 16384), (1469 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1813 (h : IntegerParameterRepelling ⟨-1163696289062, 179565429688, 176086165⟩) : (⟨(-4767 / 4096), (-2383 / 2048), (735 / 4096), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1814 (h : ∀ c : ℂ, ‖c - (⟨(-9531 / 8192), (1465 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-2383 / 2048), (-4765 / 4096), (183 / 1024), (733 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-9531 / 8192), (1465 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1815 (h : ∀ c : ℂ, ‖c - (⟨(-9531 / 8192), (1467 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-2383 / 2048), (-4765 / 4096), (733 / 4096), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-9531 / 8192), (1467 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1816 (h : ∀ c : ℂ, ‖c - (⟨(-9529 / 8192), (1465 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-4765 / 4096), (-1191 / 1024), (183 / 1024), (733 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-9529 / 8192), (1465 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1817 (h : ∀ c : ℂ, ‖c - (⟨(-9529 / 8192), (1467 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-4765 / 4096), (-1191 / 1024), (733 / 4096), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-9529 / 8192), (1467 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1818 (h : ∀ c : ℂ, ‖c - (⟨(-9531 / 8192), (1469 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-2383 / 2048), (-4765 / 4096), (367 / 2048), (735 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-9531 / 8192), (1469 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1819 (h : IntegerParameterRepelling ⟨-1163452148438, 179565429688, 176086165⟩) : (⟨(-2383 / 2048), (-4765 / 4096), (735 / 4096), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1820 (h : ∀ c : ℂ, ‖c - (⟨(-9529 / 8192), (1469 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-4765 / 4096), (-1191 / 1024), (367 / 2048), (735 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-9529 / 8192), (1469 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1821 (h : ∀ c : ℂ, ‖c - (⟨(-9529 / 8192), (1471 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-4765 / 4096), (-1191 / 1024), (735 / 4096), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-9529 / 8192), (1471 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1822 (h : IntegerParameterRepelling ⟨-1162597656250, 178222656250, 704344649⟩) : (⟨(-1191 / 1024), (-595 / 512), (91 / 512), (183 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1823 (h : ∀ c : ℂ, ‖c - (⟨(-9527 / 8192), (1465 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-1191 / 1024), (-4763 / 4096), (183 / 1024), (733 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-9527 / 8192), (1465 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1824 (h : ∀ c : ℂ, ‖c - (⟨(-9527 / 8192), (1467 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-1191 / 1024), (-4763 / 4096), (733 / 4096), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-9527 / 8192), (1467 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1825 (h : ∀ c : ℂ, ‖c - (⟨(-9525 / 8192), (1465 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-4763 / 4096), (-2381 / 2048), (183 / 1024), (733 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-9525 / 8192), (1465 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1826 (h : ∀ c : ℂ, ‖c - (⟨(-9525 / 8192), (1467 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-4763 / 4096), (-2381 / 2048), (733 / 4096), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-9525 / 8192), (1467 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1827 (h : ∀ c : ℂ, ‖c - (⟨(-9527 / 8192), (1469 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-1191 / 1024), (-4763 / 4096), (367 / 2048), (735 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-9527 / 8192), (1469 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1828 (h : ∀ c : ℂ, ‖c - (⟨(-9527 / 8192), (1471 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-1191 / 1024), (-4763 / 4096), (735 / 4096), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-9527 / 8192), (1471 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1829 (h : ∀ c : ℂ, ‖c - (⟨(-9525 / 8192), (1469 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-4763 / 4096), (-2381 / 2048), (367 / 2048), (735 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-9525 / 8192), (1469 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1830 (h : ∀ c : ℂ, ‖c - (⟨(-9525 / 8192), (1471 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-4763 / 4096), (-2381 / 2048), (735 / 4096), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-9525 / 8192), (1471 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1831 (h : ∀ c : ℂ, ‖c - (⟨(-9523 / 8192), (1465 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-2381 / 2048), (-4761 / 4096), (183 / 1024), (733 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-9523 / 8192), (1465 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1832 (h : ∀ c : ℂ, ‖c - (⟨(-9523 / 8192), (1467 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-2381 / 2048), (-4761 / 4096), (733 / 4096), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-9523 / 8192), (1467 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1833 (h : ∀ c : ℂ, ‖c - (⟨(-9521 / 8192), (1465 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-4761 / 4096), (-595 / 512), (183 / 1024), (733 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-9521 / 8192), (1465 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1834 (h : ∀ c : ℂ, ‖c - (⟨(-9521 / 8192), (1467 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-4761 / 4096), (-595 / 512), (733 / 4096), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-9521 / 8192), (1467 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1835 (h : ∀ c : ℂ, ‖c - (⟨(-9523 / 8192), (1469 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-2381 / 2048), (-4761 / 4096), (367 / 2048), (735 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-9523 / 8192), (1469 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1836 (h : ∀ c : ℂ, ‖c - (⟨(-9523 / 8192), (1471 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-2381 / 2048), (-4761 / 4096), (735 / 4096), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-9523 / 8192), (1471 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1837 (h : ∀ c : ℂ, ‖c - (⟨(-9521 / 8192), (1469 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-4761 / 4096), (-595 / 512), (367 / 2048), (735 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-9521 / 8192), (1469 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1838 (h : ∀ c : ℂ, ‖c - (⟨(-9521 / 8192), (1471 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-4761 / 4096), (-595 / 512), (735 / 4096), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-9521 / 8192), (1471 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1839 (h : IntegerParameterRepelling ⟨-1161132812500, 176757812500, 1408689294⟩) : (⟨(-595 / 512), (-297 / 256), (45 / 256), (91 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1840 (h : IntegerParameterRepelling ⟨-1161621093750, 178222656250, 704344649⟩) : (⟨(-595 / 512), (-1189 / 1024), (91 / 512), (183 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1841 (h : ∀ c : ℂ, ‖c - (⟨(-9519 / 8192), (1465 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-595 / 512), (-4759 / 4096), (183 / 1024), (733 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-9519 / 8192), (1465 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1842 (h : ∀ c : ℂ, ‖c - (⟨(-9519 / 8192), (1467 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-595 / 512), (-4759 / 4096), (733 / 4096), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-9519 / 8192), (1467 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1843 (h : ∀ c : ℂ, ‖c - (⟨(-9517 / 8192), (1465 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-4759 / 4096), (-2379 / 2048), (183 / 1024), (733 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-9517 / 8192), (1465 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1844 (h : ∀ c : ℂ, ‖c - (⟨(-9517 / 8192), (1467 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-4759 / 4096), (-2379 / 2048), (733 / 4096), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-9517 / 8192), (1467 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1845 (h : ∀ c : ℂ, ‖c - (⟨(-9519 / 8192), (1469 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-595 / 512), (-4759 / 4096), (367 / 2048), (735 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-9519 / 8192), (1469 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1846 (h : ∀ c : ℂ, ‖c - (⟨(-9519 / 8192), (1471 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-595 / 512), (-4759 / 4096), (735 / 4096), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-9519 / 8192), (1471 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1847 (h : ∀ c : ℂ, ‖c - (⟨(-9517 / 8192), (1469 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-4759 / 4096), (-2379 / 2048), (367 / 2048), (735 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-9517 / 8192), (1469 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1848 (h : ∀ c : ℂ, ‖c - (⟨(-9517 / 8192), (1471 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-4759 / 4096), (-2379 / 2048), (735 / 4096), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-9517 / 8192), (1471 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1849 (h : IntegerParameterRepelling ⟨-1161376953125, 178955078125, 352172326⟩) : (⟨(-2379 / 2048), (-1189 / 1024), (183 / 1024), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1850 (h : ∀ c : ℂ, ‖c - (⟨(-9515 / 8192), (1469 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-2379 / 2048), (-4757 / 4096), (367 / 2048), (735 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-9515 / 8192), (1469 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1851 (h : ∀ c : ℂ, ‖c - (⟨(-9515 / 8192), (1471 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-2379 / 2048), (-4757 / 4096), (735 / 4096), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-9515 / 8192), (1471 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1852 (h : ∀ c : ℂ, ‖c - (⟨(-9513 / 8192), (735 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-4757 / 4096), (-1189 / 1024), (367 / 2048), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-9513 / 8192), (735 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1853 (h : IntegerParameterRepelling ⟨-1160644531250, 178222656250, 704344649⟩) : (⟨(-1189 / 1024), (-297 / 256), (91 / 512), (183 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1854 (h : IntegerParameterRepelling ⟨-1160888671875, 178955078125, 352172326⟩) : (⟨(-1189 / 1024), (-2377 / 2048), (183 / 1024), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1855 (h : ∀ c : ℂ, ‖c - (⟨(-9511 / 8192), (735 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-1189 / 1024), (-4755 / 4096), (367 / 2048), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-9511 / 8192), (735 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1856 (h : ∀ c : ℂ, ‖c - (⟨(-9509 / 8192), (735 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-4755 / 4096), (-2377 / 2048), (367 / 2048), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-9509 / 8192), (735 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1857 (h : IntegerParameterRepelling ⟨-1160400390625, 178955078125, 352172326⟩) : (⟨(-2377 / 2048), (-297 / 256), (183 / 1024), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1858 (h : ∀ c : ℂ, ‖c - (⟨(-9507 / 8192), (735 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-2377 / 2048), (-4753 / 4096), (367 / 2048), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-9507 / 8192), (735 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1859 (h : ∀ c : ℂ, ‖c - (⟨(-9505 / 8192), (735 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-4753 / 4096), (-297 / 256), (367 / 2048), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-9505 / 8192), (735 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1860 (h : IntegerParameterRepelling ⟨-1158203125000, 173828125000, 2817378585⟩) : (⟨(-297 / 256), (-37 / 32), (11 / 64), (45 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1861 (h : IntegerParameterRepelling ⟨-1159179687500, 176757812500, 1408689294⟩) : (⟨(-297 / 256), (-593 / 512), (45 / 256), (91 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1862 (h : IntegerParameterRepelling ⟨-1159667968750, 178222656250, 704344649⟩) : (⟨(-297 / 256), (-1187 / 1024), (91 / 512), (183 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1863 (h : IntegerParameterRepelling ⟨-1159912109375, 178955078125, 352172326⟩) : (⟨(-297 / 256), (-2375 / 2048), (183 / 1024), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1864 (h : ∀ c : ℂ, ‖c - (⟨(-9503 / 8192), (735 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-297 / 256), (-4751 / 4096), (367 / 2048), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-9503 / 8192), (735 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1865 (h : ∀ c : ℂ, ‖c - (⟨(-9501 / 8192), (735 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-4751 / 4096), (-2375 / 2048), (367 / 2048), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-9501 / 8192), (735 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1866 (h : IntegerParameterRepelling ⟨-1159423828125, 178955078125, 352172326⟩) : (⟨(-2375 / 2048), (-1187 / 1024), (183 / 1024), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1867 (h : ∀ c : ℂ, ‖c - (⟨(-9499 / 8192), (735 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-2375 / 2048), (-4749 / 4096), (367 / 2048), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-9499 / 8192), (735 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1868 (h : ∀ c : ℂ, ‖c - (⟨(-9497 / 8192), (735 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-4749 / 4096), (-1187 / 1024), (367 / 2048), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-9497 / 8192), (735 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1869 (h : IntegerParameterRepelling ⟨-1158691406250, 178222656250, 704344649⟩) : (⟨(-1187 / 1024), (-593 / 512), (91 / 512), (183 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1870 (h : ∀ c : ℂ, ‖c - (⟨(-4747 / 4096), (733 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-1187 / 1024), (-2373 / 2048), (183 / 1024), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4747 / 4096), (733 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1871 (h : ∀ c : ℂ, ‖c - (⟨(-4747 / 4096), (735 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-1187 / 1024), (-2373 / 2048), (367 / 2048), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4747 / 4096), (735 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1872 (h : ∀ c : ℂ, ‖c - (⟨(-4745 / 4096), (733 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-2373 / 2048), (-593 / 512), (183 / 1024), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4745 / 4096), (733 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1873 (h : ∀ c : ℂ, ‖c - (⟨(-4745 / 4096), (735 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-2373 / 2048), (-593 / 512), (367 / 2048), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4745 / 4096), (735 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1874 (h : IntegerParameterRepelling ⟨-1157226562500, 176757812500, 1408689294⟩) : (⟨(-593 / 512), (-37 / 32), (45 / 256), (91 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1875 (h : IntegerParameterRepelling ⟨-1157714843750, 178222656250, 704344649⟩) : (⟨(-593 / 512), (-1185 / 1024), (91 / 512), (183 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1876 (h : IntegerParameterRepelling ⟨-1157714843750, 179199218750, 704344649⟩) : (⟨(-593 / 512), (-1185 / 1024), (183 / 1024), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1877 (h : IntegerParameterRepelling ⟨-1156738281250, 178222656250, 704344649⟩) : (⟨(-1185 / 1024), (-37 / 32), (91 / 512), (183 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1878 (h : IntegerParameterRepelling ⟨-1156738281250, 179199218750, 704344649⟩) : (⟨(-1185 / 1024), (-37 / 32), (183 / 1024), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1879 (h : IntegerParameterRepelling ⟨-1163818359375, 179931640625, 352172326⟩) : (⟨(-149 / 128), (-2383 / 2048), (23 / 128), (369 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1880 (h : IntegerParameterRepelling ⟨-1163818359375, 180419921875, 352172326⟩) : (⟨(-149 / 128), (-2383 / 2048), (369 / 2048), (185 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1881 (h : IntegerParameterRepelling ⟨-1163330078125, 179931640625, 352172326⟩) : (⟨(-2383 / 2048), (-1191 / 1024), (23 / 128), (369 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1882 (h : IntegerParameterRepelling ⟨-1163330078125, 180419921875, 352172326⟩) : (⟨(-2383 / 2048), (-1191 / 1024), (369 / 2048), (185 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1883 (h : IntegerParameterRepelling ⟨-1163574218750, 181152343750, 704344649⟩) : (⟨(-149 / 128), (-1191 / 1024), (185 / 1024), (93 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1884 (h : IntegerParameterRepelling ⟨-1162841796875, 179931640625, 352172326⟩) : (⟨(-1191 / 1024), (-2381 / 2048), (23 / 128), (369 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1885 (h : IntegerParameterRepelling ⟨-1162841796875, 180419921875, 352172326⟩) : (⟨(-1191 / 1024), (-2381 / 2048), (369 / 2048), (185 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1886 (h : IntegerParameterRepelling ⟨-1162353515625, 179931640625, 352172326⟩) : (⟨(-2381 / 2048), (-595 / 512), (23 / 128), (369 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1887 (h : IntegerParameterRepelling ⟨-1162353515625, 180419921875, 352172326⟩) : (⟨(-2381 / 2048), (-595 / 512), (369 / 2048), (185 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1888 (h : IntegerParameterRepelling ⟨-1162597656250, 181152343750, 704344649⟩) : (⟨(-1191 / 1024), (-595 / 512), (185 / 1024), (93 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1889 (h : IntegerParameterRepelling ⟨-1163574218750, 182128906250, 704344649⟩) : (⟨(-149 / 128), (-1191 / 1024), (93 / 512), (187 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1890 (h : IntegerParameterRepelling ⟨-1163574218750, 183105468750, 704344649⟩) : (⟨(-149 / 128), (-1191 / 1024), (187 / 1024), (47 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1891 (h : IntegerParameterRepelling ⟨-1162597656250, 182128906250, 704344649⟩) : (⟨(-1191 / 1024), (-595 / 512), (93 / 512), (187 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1892 (h : IntegerParameterRepelling ⟨-1162597656250, 183105468750, 704344649⟩) : (⟨(-1191 / 1024), (-595 / 512), (187 / 1024), (47 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1893 (h : ∀ c : ℂ, ‖c - (⟨(-9519 / 8192), (1473 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-595 / 512), (-4759 / 4096), (23 / 128), (737 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-9519 / 8192), (1473 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1894 (h : ∀ c : ℂ, ‖c - (⟨(-9519 / 8192), (1475 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-595 / 512), (-4759 / 4096), (737 / 4096), (369 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-9519 / 8192), (1475 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1895 (h : ∀ c : ℂ, ‖c - (⟨(-9517 / 8192), (1473 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-4759 / 4096), (-2379 / 2048), (23 / 128), (737 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-9517 / 8192), (1473 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1896 (h : ∀ c : ℂ, ‖c - (⟨(-9517 / 8192), (1475 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-4759 / 4096), (-2379 / 2048), (737 / 4096), (369 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-9517 / 8192), (1475 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1897 (h : IntegerParameterRepelling ⟨-1161865234375, 180419921875, 352172326⟩) : (⟨(-595 / 512), (-2379 / 2048), (369 / 2048), (185 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1898 (h : ∀ c : ℂ, ‖c - (⟨(-9515 / 8192), (1473 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-2379 / 2048), (-4757 / 4096), (23 / 128), (737 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-9515 / 8192), (1473 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1899 (h : ∀ c : ℂ, ‖c - (⟨(-9515 / 8192), (1475 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-2379 / 2048), (-4757 / 4096), (737 / 4096), (369 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-9515 / 8192), (1475 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1900 (h : ∀ c : ℂ, ‖c - (⟨(-9513 / 8192), (737 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-4757 / 4096), (-1189 / 1024), (23 / 128), (369 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-9513 / 8192), (737 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1901 (h : IntegerParameterRepelling ⟨-1161376953125, 180419921875, 352172326⟩) : (⟨(-2379 / 2048), (-1189 / 1024), (369 / 2048), (185 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1902 (h : IntegerParameterRepelling ⟨-1161621093750, 181152343750, 704344649⟩) : (⟨(-595 / 512), (-1189 / 1024), (185 / 1024), (93 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1903 (h : ∀ c : ℂ, ‖c - (⟨(-9511 / 8192), (737 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-1189 / 1024), (-4755 / 4096), (23 / 128), (369 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-9511 / 8192), (737 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1904 (h : ∀ c : ℂ, ‖c - (⟨(-9509 / 8192), (737 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-4755 / 4096), (-2377 / 2048), (23 / 128), (369 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-9509 / 8192), (737 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1905 (h : IntegerParameterRepelling ⟨-1160888671875, 180419921875, 352172326⟩) : (⟨(-1189 / 1024), (-2377 / 2048), (369 / 2048), (185 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1906 (h : ∀ c : ℂ, ‖c - (⟨(-9507 / 8192), (737 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-2377 / 2048), (-4753 / 4096), (23 / 128), (369 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-9507 / 8192), (737 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1907 (h : ∀ c : ℂ, ‖c - (⟨(-9505 / 8192), (737 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-4753 / 4096), (-297 / 256), (23 / 128), (369 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-9505 / 8192), (737 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1908 (h : IntegerParameterRepelling ⟨-1160400390625, 180419921875, 352172326⟩) : (⟨(-2377 / 2048), (-297 / 256), (369 / 2048), (185 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1909 (h : IntegerParameterRepelling ⟨-1160644531250, 181152343750, 704344649⟩) : (⟨(-1189 / 1024), (-297 / 256), (185 / 1024), (93 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1910 (h : IntegerParameterRepelling ⟨-1161132812500, 182617187500, 1408689294⟩) : (⟨(-595 / 512), (-297 / 256), (93 / 512), (47 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1911 (h : IntegerParameterRepelling ⟨-1163085937500, 184570312500, 1408689294⟩) : (⟨(-149 / 128), (-595 / 512), (47 / 256), (95 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1912 (h : IntegerParameterRepelling ⟨-1163085937500, 186523437500, 1408689294⟩) : (⟨(-149 / 128), (-595 / 512), (95 / 512), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1913 (h : IntegerParameterRepelling ⟨-1161132812500, 184570312500, 1408689294⟩) : (⟨(-595 / 512), (-297 / 256), (47 / 256), (95 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1914 (h : IntegerParameterRepelling ⟨-1161132812500, 186523437500, 1408689294⟩) : (⟨(-595 / 512), (-297 / 256), (95 / 512), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1915 (h : ∀ c : ℂ, ‖c - (⟨(-9503 / 8192), (737 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-297 / 256), (-4751 / 4096), (23 / 128), (369 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-9503 / 8192), (737 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1916 (h : ∀ c : ℂ, ‖c - (⟨(-9501 / 8192), (737 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-4751 / 4096), (-2375 / 2048), (23 / 128), (369 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-9501 / 8192), (737 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1917 (h : ∀ c : ℂ, ‖c - (⟨(-9503 / 8192), (739 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-297 / 256), (-4751 / 4096), (369 / 2048), (185 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-9503 / 8192), (739 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1918 (h : ∀ c : ℂ, ‖c - (⟨(-9501 / 8192), (739 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-4751 / 4096), (-2375 / 2048), (369 / 2048), (185 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-9501 / 8192), (739 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1919 (h : ∀ c : ℂ, ‖c - (⟨(-9499 / 8192), (737 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-2375 / 2048), (-4749 / 4096), (23 / 128), (369 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-9499 / 8192), (737 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

end Submission.Obl.characteristic_ray_cover_second_quadrant.GlobalParameterCover
