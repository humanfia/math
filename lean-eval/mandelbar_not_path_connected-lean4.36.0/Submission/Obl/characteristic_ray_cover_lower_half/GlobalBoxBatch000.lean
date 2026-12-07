import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalParameterCover

open Submission.Obl.attachment_periodic_access_height

open Complex Set Filter Topology Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar
namespace Submission.Obl.characteristic_ray_cover_lower_half.GlobalParameterCover
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalBox0000 (h : ∀ c : ℂ, ‖c - (⟨(-7 / 4), (-3 / 2), (42238129881452491354013 / 75557863725914323419136)⟩ : RationalRayDisk).center‖ ≤ ((42238129881452491354013 / 75557863725914323419136) : ℝ) → c ∉ Mandelbar) : (⟨-2, (-3 / 2), -2, -1⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-7 / 4), (-3 / 2), (42238129881452491354013 / 75557863725914323419136)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0001 (h : ∀ c : ℂ, ‖c - (⟨(-5 / 4), (-3 / 2), (42238129881452491354013 / 75557863725914323419136)⟩ : RationalRayDisk).center‖ ≤ ((42238129881452491354013 / 75557863725914323419136) : ℝ) → c ∉ Mandelbar) : (⟨(-3 / 2), -1, -2, -1⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-5 / 4), (-3 / 2), (42238129881452491354013 / 75557863725914323419136)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0002 (h : ∀ c : ℂ, ‖c - (⟨(-15 / 8), (-3 / 4), (337905039051619930832105 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((337905039051619930832105 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨-2, (-7 / 4), -1, (-1 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-15 / 8), (-3 / 4), (337905039051619930832105 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0003 (h : ∀ c : ℂ, ‖c - (⟨(-13 / 8), (-7 / 8), (213709911250252303767137 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((213709911250252303767137 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-7 / 4), (-3 / 2), -1, (-3 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-13 / 8), (-7 / 8), (213709911250252303767137 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0004 (h : ∀ c : ℂ, ‖c - (⟨(-13 / 8), (-5 / 8), (213709911250252303767137 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((213709911250252303767137 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-7 / 4), (-3 / 2), (-3 / 4), (-1 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-13 / 8), (-5 / 8), (213709911250252303767137 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0005 (h : ∀ c : ℂ, ‖c - (⟨(-31 / 16), (-3 / 8), (168952519525809965416053 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((168952519525809965416053 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨-2, (-15 / 8), (-1 / 2), (-1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-31 / 16), (-3 / 8), (168952519525809965416053 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0006 (h : ∀ c : ℂ, ‖c - (⟨(-29 / 16), (-7 / 16), (106854955625126151883569 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((106854955625126151883569 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-15 / 8), (-7 / 4), (-1 / 2), (-3 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-29 / 16), (-7 / 16), (106854955625126151883569 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0007 (h : ∀ c : ℂ, ‖c - (⟨(-29 / 16), (-5 / 16), (106854955625126151883569 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((106854955625126151883569 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-15 / 8), (-7 / 4), (-3 / 8), (-1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-29 / 16), (-5 / 16), (106854955625126151883569 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0008 (h : IntegerParameterRepelling ⟨-1937500000000, -187500000000, 90156114605⟩) : (⟨-2, (-15 / 8), (-1 / 4), (-1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0009 (h : IntegerParameterRepelling ⟨-1968750000000, -93750000000, 45078057304⟩) : (⟨-2, (-31 / 16), (-1 / 8), (-1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0010 (h : IntegerParameterRepelling ⟨-1968750000000, -31250000000, 45078057304⟩) : (⟨-2, (-31 / 16), (-1 / 16), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0011 (h : IntegerParameterRepelling ⟨-1906250000000, -93750000000, 45078057304⟩) : (⟨(-31 / 16), (-15 / 8), (-1 / 8), (-1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0012 (h : IntegerParameterRepelling ⟨-1921875000000, -46875000000, 22539028654⟩) : (⟨(-31 / 16), (-61 / 32), (-1 / 16), (-1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0013 (h : IntegerParameterRepelling ⟨-1921875000000, -15625000000, 22539028654⟩) : (⟨(-31 / 16), (-61 / 32), (-1 / 32), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0014 (h : IntegerParameterRepelling ⟨-1890625000000, -46875000000, 22539028654⟩) : (⟨(-61 / 32), (-15 / 8), (-1 / 16), (-1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0015 (h : IntegerParameterRepelling ⟨-1898437500000, -23437500000, 11269514329⟩) : (⟨(-61 / 32), (-121 / 64), (-1 / 32), (-1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0016 (h : IntegerParameterRepelling ⟨-1898437500000, -7812500000, 11269514329⟩) : (⟨(-61 / 32), (-121 / 64), (-1 / 64), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0017 (h : IntegerParameterRepelling ⟨-1882812500000, -23437500000, 11269514329⟩) : (⟨(-121 / 64), (-15 / 8), (-1 / 32), (-1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0018 (h : IntegerParameterRepelling ⟨-1882812500000, -7812500000, 11269514329⟩) : (⟨(-121 / 64), (-15 / 8), (-1 / 64), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0019 (h : ∀ c : ℂ, ‖c - (⟨(-59 / 32), (-7 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((53427477812563075941785 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-15 / 8), (-29 / 16), (-1 / 4), (-3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-59 / 32), (-7 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0020 (h : ∀ c : ℂ, ‖c - (⟨(-59 / 32), (-5 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((53427477812563075941785 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-15 / 8), (-29 / 16), (-3 / 16), (-1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-59 / 32), (-5 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0021 (h : ∀ c : ℂ, ‖c - (⟨(-57 / 32), (-7 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((53427477812563075941785 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-29 / 16), (-7 / 4), (-1 / 4), (-3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-57 / 32), (-7 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0022 (h : ∀ c : ℂ, ‖c - (⟨(-115 / 64), (-5 / 32), (21119064940726245677007 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((21119064940726245677007 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-29 / 16), (-57 / 32), (-3 / 16), (-1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-115 / 64), (-5 / 32), (21119064940726245677007 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0023 (h : ∀ c : ℂ, ‖c - (⟨(-113 / 64), (-5 / 32), (21119064940726245677007 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((21119064940726245677007 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-57 / 32), (-7 / 4), (-3 / 16), (-1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-113 / 64), (-5 / 32), (21119064940726245677007 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0024 (h : IntegerParameterRepelling ⟨-1843750000000, -93750000000, 45078057304⟩) : (⟨(-15 / 8), (-29 / 16), (-1 / 8), (-1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0025 (h : IntegerParameterRepelling ⟨-1859375000000, -46875000000, 22539028654⟩) : (⟨(-15 / 8), (-59 / 32), (-1 / 16), (-1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0026 (h : IntegerParameterRepelling ⟨-1867187500000, -23437500000, 11269514329⟩) : (⟨(-15 / 8), (-119 / 64), (-1 / 32), (-1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0027 (h : IntegerParameterRepelling ⟨-1871093750000, -11718750000, 5634757166⟩) : (⟨(-15 / 8), (-239 / 128), (-1 / 64), (-1 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0028 (h : IntegerParameterRepelling ⟨-1871093750000, -3906250000, 5634757166⟩) : (⟨(-15 / 8), (-239 / 128), (-1 / 128), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0029 (h : IntegerParameterRepelling ⟨-1863281250000, -11718750000, 5634757166⟩) : (⟨(-239 / 128), (-119 / 64), (-1 / 64), (-1 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0030 (h : IntegerParameterRepelling ⟨-1863281250000, -3906250000, 5634757166⟩) : (⟨(-239 / 128), (-119 / 64), (-1 / 128), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0031 (h : IntegerParameterRepelling ⟨-1851562500000, -23437500000, 11269514329⟩) : (⟨(-119 / 64), (-59 / 32), (-1 / 32), (-1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0032 (h : IntegerParameterRepelling ⟨-1855468750000, -11718750000, 5634757166⟩) : (⟨(-119 / 64), (-237 / 128), (-1 / 64), (-1 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0033 (h : IntegerParameterRepelling ⟨-1857421875000, -5859375000, 2817378585⟩) : (⟨(-119 / 64), (-475 / 256), (-1 / 128), (-1 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0034 (h : IntegerParameterRepelling ⟨-1857421875000, -1953125000, 2817378585⟩) : (⟨(-119 / 64), (-475 / 256), (-1 / 256), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0035 (h : IntegerParameterRepelling ⟨-1853515625000, -5859375000, 2817378585⟩) : (⟨(-475 / 256), (-237 / 128), (-1 / 128), (-1 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0036 (h : IntegerParameterRepelling ⟨-1853515625000, -1953125000, 2817378585⟩) : (⟨(-475 / 256), (-237 / 128), (-1 / 256), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0037 (h : IntegerParameterRepelling ⟨-1847656250000, -11718750000, 5634757166⟩) : (⟨(-237 / 128), (-59 / 32), (-1 / 64), (-1 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0038 (h : IntegerParameterRepelling ⟨-1849609375000, -5859375000, 2817378585⟩) : (⟨(-237 / 128), (-473 / 256), (-1 / 128), (-1 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0039 (h : IntegerParameterRepelling ⟨-1850585937500, -2929687500, 1408689294⟩) : (⟨(-237 / 128), (-947 / 512), (-1 / 256), (-1 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0040 (h : IntegerParameterRepelling ⟨-1850585937500, -976562500, 1408689294⟩) : (⟨(-237 / 128), (-947 / 512), (-1 / 512), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0041 (h : IntegerParameterRepelling ⟨-1848632812500, -2929687500, 1408689294⟩) : (⟨(-947 / 512), (-473 / 256), (-1 / 256), (-1 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0042 (h : IntegerParameterRepelling ⟨-1849121093750, -1464843750, 704344649⟩) : (⟨(-947 / 512), (-1893 / 1024), (-1 / 512), (-1 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0043 (h : IntegerParameterRepelling ⟨-1849121093750, -488281250, 704344649⟩) : (⟨(-947 / 512), (-1893 / 1024), (-1 / 1024), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0044 (h : IntegerParameterRepelling ⟨-1848144531250, -1464843750, 704344649⟩) : (⟨(-1893 / 1024), (-473 / 256), (-1 / 512), (-1 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0045 (h : IntegerParameterRepelling ⟨-1848144531250, -488281250, 704344649⟩) : (⟨(-1893 / 1024), (-473 / 256), (-1 / 1024), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0046 (h : IntegerParameterRepelling ⟨-1845703125000, -5859375000, 2817378585⟩) : (⟨(-473 / 256), (-59 / 32), (-1 / 128), (-1 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0047 (h : IntegerParameterRepelling ⟨-1846679687500, -2929687500, 1408689294⟩) : (⟨(-473 / 256), (-945 / 512), (-1 / 256), (-1 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0048 (h : IntegerParameterRepelling ⟨-1847167968750, -1464843750, 704344649⟩) : (⟨(-473 / 256), (-1891 / 1024), (-1 / 512), (-1 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0049 (h : IntegerParameterRepelling ⟨-1847412109375, -732421875, 352172326⟩) : (⟨(-473 / 256), (-3783 / 2048), (-1 / 1024), (-1 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0050 (h : IntegerParameterRepelling ⟨-1847412109375, -244140625, 352172326⟩) : (⟨(-473 / 256), (-3783 / 2048), (-1 / 2048), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0051 (h : IntegerParameterRepelling ⟨-1846923828125, -732421875, 352172326⟩) : (⟨(-3783 / 2048), (-1891 / 1024), (-1 / 1024), (-1 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0052 (h : IntegerParameterRepelling ⟨-1847045898438, -366210938, 176086165⟩) : (⟨(-3783 / 2048), (-7565 / 4096), (-1 / 2048), (-1 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0053 (h : IntegerParameterRepelling ⟨-1847045898438, -122070312, 176086165⟩) : (⟨(-3783 / 2048), (-7565 / 4096), (-1 / 4096), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0054 (h : IntegerParameterRepelling ⟨-1846801757812, -366210938, 176086165⟩) : (⟨(-7565 / 4096), (-1891 / 1024), (-1 / 2048), (-1 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0055 (h : IntegerParameterRepelling ⟨-1846862792969, -183105469, 88043084⟩) : (⟨(-7565 / 4096), (-15129 / 8192), (-1 / 4096), (-1 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0056 (h : IntegerParameterRepelling ⟨-1846862792969, -61035156, 88043084⟩) : (⟨(-7565 / 4096), (-15129 / 8192), (-1 / 8192), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0057 (h : IntegerParameterRepelling ⟨-1846740722656, -183105469, 88043084⟩) : (⟨(-15129 / 8192), (-1891 / 1024), (-1 / 4096), (-1 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0058 (h : IntegerParameterRepelling ⟨-1846771240234, -91552734, 44021544⟩) : (⟨(-15129 / 8192), (-30257 / 16384), (-1 / 8192), (-1 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0059 (h : IntegerParameterRepelling ⟨-1846771240234, -30517578, 44021544⟩) : (⟨(-15129 / 8192), (-30257 / 16384), (-1 / 16384), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0060 (h : IntegerParameterRepelling ⟨-1846710205078, -91552734, 44021544⟩) : (⟨(-30257 / 16384), (-1891 / 1024), (-1 / 8192), (-1 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0061 (h : IntegerParameterRepelling ⟨-1846725463867, -45776367, 22010774⟩) : (⟨(-30257 / 16384), (-60513 / 32768), (-1 / 16384), (-1 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0062 (h : IntegerParameterRepelling ⟨-1846725463867, -15258789, 22010774⟩) : (⟨(-30257 / 16384), (-60513 / 32768), (-1 / 32768), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0063 (h : IntegerParameterRepelling ⟨-1846694946289, -45776367, 22010774⟩) : (⟨(-60513 / 32768), (-1891 / 1024), (-1 / 16384), (-1 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0064 (h : IntegerParameterRepelling ⟨-1846694946289, -15258789, 22010774⟩) : (⟨(-60513 / 32768), (-1891 / 1024), (-1 / 32768), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0065 (h : IntegerParameterRepelling ⟨-1846191406250, -1464843750, 704344649⟩) : (⟨(-1891 / 1024), (-945 / 512), (-1 / 512), (-1 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0066 (h : IntegerParameterRepelling ⟨-1846435546875, -732421875, 352172326⟩) : (⟨(-1891 / 1024), (-3781 / 2048), (-1 / 1024), (-1 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0067 (h : IntegerParameterRepelling ⟨-1846557617188, -366210938, 176086165⟩) : (⟨(-1891 / 1024), (-7563 / 4096), (-1 / 2048), (-1 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0068 (h : IntegerParameterRepelling ⟨-1846618652344, -183105469, 88043084⟩) : (⟨(-1891 / 1024), (-15127 / 8192), (-1 / 4096), (-1 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0069 (h : IntegerParameterRepelling ⟨-1846649169922, -91552734, 44021544⟩) : (⟨(-1891 / 1024), (-30255 / 16384), (-1 / 8192), (-1 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0070 (h : IntegerParameterRepelling ⟨-1846664428711, -45776367, 22010774⟩) : (⟨(-1891 / 1024), (-60511 / 32768), (-1 / 16384), (-1 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0071 (h : IntegerParameterRepelling ⟨-1846672058105, -22888184, 11005389⟩) : (⟨(-1891 / 1024), (-121023 / 65536), (-1 / 32768), (-1 / 65536)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0072 (h : IntegerParameterRepelling ⟨-1846672058105, -7629395, 11005389⟩) : (⟨(-1891 / 1024), (-121023 / 65536), (-1 / 65536), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0073 (h : IntegerParameterRepelling ⟨-1846656799316, -22888184, 11005389⟩) : (⟨(-121023 / 65536), (-60511 / 32768), (-1 / 32768), (-1 / 65536)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0074 (h : IntegerParameterRepelling ⟨-1846656799316, -7629395, 11005389⟩) : (⟨(-121023 / 65536), (-60511 / 32768), (-1 / 65536), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0075 (h : IntegerParameterRepelling ⟨-1846633911133, -45776367, 22010774⟩) : (⟨(-60511 / 32768), (-30255 / 16384), (-1 / 16384), (-1 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0076 (h : IntegerParameterRepelling ⟨-1846641540527, -22888184, 11005389⟩) : (⟨(-60511 / 32768), (-121021 / 65536), (-1 / 32768), (-1 / 65536)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0077 (h : IntegerParameterNotCommon ⟨-1846627211199, 0, 1000000100⟩) : (⟨(-60511 / 32768), (-242043 / 131072), (-1 / 65536), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.notCommon (by decide +kernel) h

theorem globalBox0078 (h : IntegerParameterNotCommon ⟨-1846627211199, 0, 1000000100⟩) : (⟨(-242043 / 131072), (-121021 / 65536), (-1 / 65536), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.notCommon (by decide +kernel) h

theorem globalBox0079 (h : IntegerParameterNotCommon ⟨-1846627211199, 0, 1000000100⟩) : (⟨(-121021 / 65536), (-30255 / 16384), (-1 / 32768), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.notCommon (by decide +kernel) h

theorem globalBox0080 (h : IntegerParameterNotCommon ⟨-1846627211199, 0, 1000000100⟩) : (⟨(-30255 / 16384), (-15127 / 8192), (-1 / 8192), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.notCommon (by decide +kernel) h

theorem globalBox0081 (h : IntegerParameterNotCommon ⟨-1846627211199, 0, 1000000100⟩) : (⟨(-15127 / 8192), (-7563 / 4096), (-1 / 4096), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.notCommon (by decide +kernel) h

theorem globalBox0082 (h : IntegerParameterNotCommon ⟨-1846627211199, 0, 1000000100⟩) : (⟨(-7563 / 4096), (-3781 / 2048), (-1 / 2048), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.notCommon (by decide +kernel) h

theorem globalBox0083 (h : IntegerParameterRepelling ⟨-1845947265625, -732421875, 352172326⟩) : (⟨(-3781 / 2048), (-945 / 512), (-1 / 1024), (-1 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0084 (h : IntegerParameterNotCommon ⟨-1846627211199, 0, 1000000100⟩) : (⟨(-3781 / 2048), (-7561 / 4096), (-1 / 2048), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.notCommon (by decide +kernel) h

theorem globalBox0085 (h : IntegerParameterRepelling ⟨-1845825195312, -366210938, 176086165⟩) : (⟨(-7561 / 4096), (-945 / 512), (-1 / 2048), (-1 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0086 (h : IntegerParameterNotCommon ⟨-1846627211199, 0, 1000000100⟩) : (⟨(-7561 / 4096), (-945 / 512), (-1 / 4096), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.notCommon (by decide +kernel) h

theorem globalBox0087 (h : IntegerParameterRepelling ⟨-1844726562500, -2929687500, 1408689294⟩) : (⟨(-945 / 512), (-59 / 32), (-1 / 256), (-1 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0088 (h : IntegerParameterRepelling ⟨-1845214843750, -1464843750, 704344649⟩) : (⟨(-945 / 512), (-1889 / 1024), (-1 / 512), (-1 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0089 (h : IntegerParameterRepelling ⟨-1845458984375, -732421875, 352172326⟩) : (⟨(-945 / 512), (-3779 / 2048), (-1 / 1024), (-1 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0090 (h : IntegerParameterRepelling ⟨-1845458984375, -244140625, 352172326⟩) : (⟨(-945 / 512), (-3779 / 2048), (-1 / 2048), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0091 (h : IntegerParameterRepelling ⟨-1844970703125, -732421875, 352172326⟩) : (⟨(-3779 / 2048), (-1889 / 1024), (-1 / 1024), (-1 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0092 (h : IntegerParameterRepelling ⟨-1844970703125, -244140625, 352172326⟩) : (⟨(-3779 / 2048), (-1889 / 1024), (-1 / 2048), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0093 (h : IntegerParameterRepelling ⟨-1844238281250, -1464843750, 704344649⟩) : (⟨(-1889 / 1024), (-59 / 32), (-1 / 512), (-1 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0094 (h : IntegerParameterRepelling ⟨-1844238281250, -488281250, 704344649⟩) : (⟨(-1889 / 1024), (-59 / 32), (-1 / 1024), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0095 (h : IntegerParameterRepelling ⟨-1828125000000, -46875000000, 22539028654⟩) : (⟨(-59 / 32), (-29 / 16), (-1 / 16), (-1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0096 (h : IntegerParameterRepelling ⟨-1835937500000, -23437500000, 11269514329⟩) : (⟨(-59 / 32), (-117 / 64), (-1 / 32), (-1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0097 (h : IntegerParameterRepelling ⟨-1839843750000, -11718750000, 5634757166⟩) : (⟨(-59 / 32), (-235 / 128), (-1 / 64), (-1 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0098 (h : IntegerParameterRepelling ⟨-1841796875000, -5859375000, 2817378585⟩) : (⟨(-59 / 32), (-471 / 256), (-1 / 128), (-1 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0099 (h : IntegerParameterRepelling ⟨-1842773437500, -2929687500, 1408689294⟩) : (⟨(-59 / 32), (-943 / 512), (-1 / 256), (-1 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0100 (h : IntegerParameterRepelling ⟨-1842773437500, -976562500, 1408689294⟩) : (⟨(-59 / 32), (-943 / 512), (-1 / 512), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0101 (h : IntegerParameterRepelling ⟨-1840820312500, -2929687500, 1408689294⟩) : (⟨(-943 / 512), (-471 / 256), (-1 / 256), (-1 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0102 (h : IntegerParameterRepelling ⟨-1840820312500, -976562500, 1408689294⟩) : (⟨(-943 / 512), (-471 / 256), (-1 / 512), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0103 (h : IntegerParameterRepelling ⟨-1837890625000, -5859375000, 2817378585⟩) : (⟨(-471 / 256), (-235 / 128), (-1 / 128), (-1 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0104 (h : IntegerParameterRepelling ⟨-1837890625000, -1953125000, 2817378585⟩) : (⟨(-471 / 256), (-235 / 128), (-1 / 256), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0105 (h : IntegerParameterRepelling ⟨-1832031250000, -11718750000, 5634757166⟩) : (⟨(-235 / 128), (-117 / 64), (-1 / 64), (-1 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0106 (h : IntegerParameterRepelling ⟨-1832031250000, -3906250000, 5634757166⟩) : (⟨(-235 / 128), (-117 / 64), (-1 / 128), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0107 (h : IntegerParameterRepelling ⟨-1820312500000, -23437500000, 11269514329⟩) : (⟨(-117 / 64), (-29 / 16), (-1 / 32), (-1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0108 (h : IntegerParameterRepelling ⟨-1820312500000, -7812500000, 11269514329⟩) : (⟨(-117 / 64), (-29 / 16), (-1 / 64), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0109 (h : IntegerParameterRepelling ⟨-1781250000000, -93750000000, 45078057304⟩) : (⟨(-29 / 16), (-7 / 4), (-1 / 8), (-1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0110 (h : IntegerParameterRepelling ⟨-1796875000000, -46875000000, 22539028654⟩) : (⟨(-29 / 16), (-57 / 32), (-1 / 16), (-1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0111 (h : IntegerParameterRepelling ⟨-1796875000000, -15625000000, 22539028654⟩) : (⟨(-29 / 16), (-57 / 32), (-1 / 32), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0112 (h : IntegerParameterRepelling ⟨-1765625000000, -46875000000, 22539028654⟩) : (⟨(-57 / 32), (-7 / 4), (-1 / 16), (-1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0113 (h : IntegerParameterRepelling ⟨-1765625000000, -15625000000, 22539028654⟩) : (⟨(-57 / 32), (-7 / 4), (-1 / 32), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0114 (h : ∀ c : ℂ, ‖c - (⟨(-27 / 16), (-7 / 16), (106854955625126151883569 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((106854955625126151883569 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-7 / 4), (-13 / 8), (-1 / 2), (-3 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-27 / 16), (-7 / 16), (106854955625126151883569 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0115 (h : ∀ c : ℂ, ‖c - (⟨(-55 / 32), (-5 / 16), (84476259762904982708027 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((84476259762904982708027 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-7 / 4), (-27 / 16), (-3 / 8), (-1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-55 / 32), (-5 / 16), (84476259762904982708027 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0116 (h : ∀ c : ℂ, ‖c - (⟨(-53 / 32), (-5 / 16), (84476259762904982708027 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((84476259762904982708027 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-27 / 16), (-13 / 8), (-3 / 8), (-1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-53 / 32), (-5 / 16), (84476259762904982708027 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0117 (h : ∀ c : ℂ, ‖c - (⟨(-25 / 16), (-7 / 16), (106854955625126151883569 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((106854955625126151883569 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-13 / 8), (-3 / 2), (-1 / 2), (-3 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-25 / 16), (-7 / 16), (106854955625126151883569 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0118 (h : IntegerParameterRepelling ⟨-1562500000000, -312500000000, 90156114605⟩) : (⟨(-13 / 8), (-3 / 2), (-3 / 8), (-1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0119 (h : ∀ c : ℂ, ‖c - (⟨(-55 / 32), (-7 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((53427477812563075941785 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-7 / 4), (-27 / 16), (-1 / 4), (-3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-55 / 32), (-7 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0120 (h : ∀ c : ℂ, ‖c - (⟨(-111 / 64), (-5 / 32), (21119064940726245677007 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((21119064940726245677007 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-7 / 4), (-55 / 32), (-3 / 16), (-1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-111 / 64), (-5 / 32), (21119064940726245677007 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0121 (h : ∀ c : ℂ, ‖c - (⟨(-109 / 64), (-11 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-55 / 32), (-27 / 16), (-3 / 16), (-5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-109 / 64), (-11 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0122 (h : ∀ c : ℂ, ‖c - (⟨(-109 / 64), (-9 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-55 / 32), (-27 / 16), (-5 / 32), (-1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-109 / 64), (-9 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0123 (h : ∀ c : ℂ, ‖c - (⟨(-53 / 32), (-7 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((53427477812563075941785 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-27 / 16), (-13 / 8), (-1 / 4), (-3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-53 / 32), (-7 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0124 (h : ∀ c : ℂ, ‖c - (⟨(-107 / 64), (-11 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-27 / 16), (-53 / 32), (-3 / 16), (-5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-107 / 64), (-11 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0125 (h : ∀ c : ℂ, ‖c - (⟨(-107 / 64), (-9 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-27 / 16), (-53 / 32), (-5 / 32), (-1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-107 / 64), (-9 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0126 (h : ∀ c : ℂ, ‖c - (⟨(-105 / 64), (-11 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-53 / 32), (-13 / 8), (-3 / 16), (-5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-105 / 64), (-11 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0127 (h : ∀ c : ℂ, ‖c - (⟨(-105 / 64), (-9 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-53 / 32), (-13 / 8), (-5 / 32), (-1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-105 / 64), (-9 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

end Submission.Obl.characteristic_ray_cover_lower_half.GlobalParameterCover
