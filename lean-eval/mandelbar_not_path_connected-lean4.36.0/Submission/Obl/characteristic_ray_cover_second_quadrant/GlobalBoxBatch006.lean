import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_second_quadrant.RegionCover

open Complex Set Filter Topology Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar
open Submission.Obl.relative_characteristic_wake
open Submission.Obl.localized_attachment_neutral_data

namespace Submission.Obl.characteristic_ray_cover_second_quadrant.GlobalParameterCover

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalBox0805 (h : IntegerParameterRepelling ⟨-1968750000000, 31250000000, 45078057304⟩) : (⟨-2, (-31 / 16), 0, (1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0806 (h : ∀ c : ℂ, ‖c - (⟨(-127 / 64), (5 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨-2, (-63 / 32), (1 / 16), (3 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-127 / 64), (5 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0807 (h : ∀ c : ℂ, ‖c - (⟨(-127 / 64), (7 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨-2, (-63 / 32), (3 / 32), (1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-127 / 64), (7 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0808 (h : ∀ c : ℂ, ‖c - (⟨(-125 / 64), (5 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-63 / 32), (-31 / 16), (1 / 16), (3 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-125 / 64), (5 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0809 (h : ∀ c : ℂ, ‖c - (⟨(-125 / 64), (7 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-63 / 32), (-31 / 16), (3 / 32), (1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-125 / 64), (7 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0810 (h : IntegerParameterRepelling ⟨-1921875000000, 15625000000, 22539028654⟩) : (⟨(-31 / 16), (-61 / 32), 0, (1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0811 (h : IntegerParameterRepelling ⟨-1921875000000, 46875000000, 22539028654⟩) : (⟨(-31 / 16), (-61 / 32), (1 / 32), (1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0812 (h : IntegerParameterRepelling ⟨-1898437500000, 7812500000, 11269514329⟩) : (⟨(-61 / 32), (-121 / 64), 0, (1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0813 (h : IntegerParameterRepelling ⟨-1898437500000, 23437500000, 11269514329⟩) : (⟨(-61 / 32), (-121 / 64), (1 / 64), (1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0814 (h : IntegerParameterRepelling ⟨-1882812500000, 7812500000, 11269514329⟩) : (⟨(-121 / 64), (-15 / 8), 0, (1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0815 (h : IntegerParameterRepelling ⟨-1882812500000, 23437500000, 11269514329⟩) : (⟨(-121 / 64), (-15 / 8), (1 / 64), (1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0816 (h : IntegerParameterRepelling ⟨-1898437500000, 39062500000, 11269514329⟩) : (⟨(-61 / 32), (-121 / 64), (1 / 32), (3 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0817 (h : ∀ c : ℂ, ‖c - (⟨(-243 / 128), (7 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-61 / 32), (-121 / 64), (3 / 64), (1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-243 / 128), (7 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0818 (h : IntegerParameterRepelling ⟨-1882812500000, 39062500000, 11269514329⟩) : (⟨(-121 / 64), (-15 / 8), (1 / 32), (3 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0819 (h : ∀ c : ℂ, ‖c - (⟨(-241 / 128), (7 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-121 / 64), (-15 / 8), (3 / 64), (1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-241 / 128), (7 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0820 (h : ∀ c : ℂ, ‖c - (⟨(-123 / 64), (5 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-31 / 16), (-61 / 32), (1 / 16), (3 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-123 / 64), (5 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0821 (h : ∀ c : ℂ, ‖c - (⟨(-123 / 64), (7 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-31 / 16), (-61 / 32), (3 / 32), (1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-123 / 64), (7 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0822 (h : ∀ c : ℂ, ‖c - (⟨(-243 / 128), (5 / 64), (1319941558795390354813 / 75557863725914323419136)⟩ : RationalRayDisk).center‖ ≤ ((1319941558795390354813 / 75557863725914323419136) : ℝ) → c ∉ Mandelbar) : (⟨(-61 / 32), (-121 / 64), (1 / 16), (3 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-243 / 128), (5 / 64), (1319941558795390354813 / 75557863725914323419136)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0823 (h : ∀ c : ℂ, ‖c - (⟨(-241 / 128), (5 / 64), (1319941558795390354813 / 75557863725914323419136)⟩ : RationalRayDisk).center‖ ≤ ((1319941558795390354813 / 75557863725914323419136) : ℝ) → c ∉ Mandelbar) : (⟨(-121 / 64), (-15 / 8), (1 / 16), (3 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-241 / 128), (5 / 64), (1319941558795390354813 / 75557863725914323419136)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0824 (h : ∀ c : ℂ, ‖c - (⟨(-121 / 64), (7 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-61 / 32), (-15 / 8), (3 / 32), (1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-121 / 64), (7 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0825 (h : ∀ c : ℂ, ‖c - (⟨(-63 / 32), (5 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((53427477812563075941785 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨-2, (-31 / 16), (1 / 8), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-63 / 32), (5 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0826 (h : ∀ c : ℂ, ‖c - (⟨(-63 / 32), (7 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((53427477812563075941785 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨-2, (-31 / 16), (3 / 16), (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-63 / 32), (7 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0827 (h : ∀ c : ℂ, ‖c - (⟨(-61 / 32), (5 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((53427477812563075941785 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-31 / 16), (-15 / 8), (1 / 8), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-61 / 32), (5 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0828 (h : ∀ c : ℂ, ‖c - (⟨(-61 / 32), (7 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((53427477812563075941785 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-31 / 16), (-15 / 8), (3 / 16), (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-61 / 32), (7 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0829 (h : IntegerParameterRepelling ⟨-1871093750000, 3906250000, 5634757166⟩) : (⟨(-15 / 8), (-239 / 128), 0, (1 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0830 (h : IntegerParameterRepelling ⟨-1871093750000, 11718750000, 5634757166⟩) : (⟨(-15 / 8), (-239 / 128), (1 / 128), (1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0831 (h : IntegerParameterRepelling ⟨-1863281250000, 3906250000, 5634757166⟩) : (⟨(-239 / 128), (-119 / 64), 0, (1 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0832 (h : IntegerParameterRepelling ⟨-1863281250000, 11718750000, 5634757166⟩) : (⟨(-239 / 128), (-119 / 64), (1 / 128), (1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0833 (h : IntegerParameterRepelling ⟨-1871093750000, 19531250000, 5634757166⟩) : (⟨(-15 / 8), (-239 / 128), (1 / 64), (3 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0834 (h : ∀ c : ℂ, ‖c - (⟨(-479 / 256), (7 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-15 / 8), (-239 / 128), (3 / 128), (1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-479 / 256), (7 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0835 (h : IntegerParameterRepelling ⟨-1863281250000, 19531250000, 5634757166⟩) : (⟨(-239 / 128), (-119 / 64), (1 / 64), (3 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0836 (h : ∀ c : ℂ, ‖c - (⟨(-477 / 256), (7 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-239 / 128), (-119 / 64), (3 / 128), (1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-477 / 256), (7 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0837 (h : IntegerParameterRepelling ⟨-1857421875000, 1953125000, 2817378585⟩) : (⟨(-119 / 64), (-475 / 256), 0, (1 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0838 (h : IntegerParameterRepelling ⟨-1857421875000, 5859375000, 2817378585⟩) : (⟨(-119 / 64), (-475 / 256), (1 / 256), (1 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0839 (h : IntegerParameterRepelling ⟨-1853515625000, 1953125000, 2817378585⟩) : (⟨(-475 / 256), (-237 / 128), 0, (1 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0840 (h : IntegerParameterRepelling ⟨-1853515625000, 5859375000, 2817378585⟩) : (⟨(-475 / 256), (-237 / 128), (1 / 256), (1 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0841 (h : IntegerParameterRepelling ⟨-1857421875000, 9765625000, 2817378585⟩) : (⟨(-119 / 64), (-475 / 256), (1 / 128), (3 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0842 (h : ∀ c : ℂ, ‖c - (⟨(-951 / 512), (7 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-119 / 64), (-475 / 256), (3 / 256), (1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-951 / 512), (7 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0843 (h : IntegerParameterRepelling ⟨-1853515625000, 9765625000, 2817378585⟩) : (⟨(-475 / 256), (-237 / 128), (1 / 128), (3 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0844 (h : ∀ c : ℂ, ‖c - (⟨(-949 / 512), (7 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-475 / 256), (-237 / 128), (3 / 256), (1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-949 / 512), (7 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0845 (h : IntegerParameterRepelling ⟨-1850585937500, 976562500, 1408689294⟩) : (⟨(-237 / 128), (-947 / 512), 0, (1 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0846 (h : IntegerParameterRepelling ⟨-1850585937500, 2929687500, 1408689294⟩) : (⟨(-237 / 128), (-947 / 512), (1 / 512), (1 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0847 (h : IntegerParameterRepelling ⟨-1849121093750, 488281250, 704344649⟩) : (⟨(-947 / 512), (-1893 / 1024), 0, (1 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0848 (h : IntegerParameterRepelling ⟨-1849121093750, 1464843750, 704344649⟩) : (⟨(-947 / 512), (-1893 / 1024), (1 / 1024), (1 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0849 (h : IntegerParameterRepelling ⟨-1848144531250, 488281250, 704344649⟩) : (⟨(-1893 / 1024), (-473 / 256), 0, (1 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0850 (h : IntegerParameterRepelling ⟨-1848144531250, 1464843750, 704344649⟩) : (⟨(-1893 / 1024), (-473 / 256), (1 / 1024), (1 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0851 (h : IntegerParameterRepelling ⟨-1849121093750, 2441406250, 704344649⟩) : (⟨(-947 / 512), (-1893 / 1024), (1 / 512), (3 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0852 (h : ∀ c : ℂ, ‖c - (⟨(-3787 / 2048), (7 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(-947 / 512), (-1893 / 1024), (3 / 1024), (1 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-3787 / 2048), (7 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0853 (h : IntegerParameterRepelling ⟨-1848144531250, 2441406250, 704344649⟩) : (⟨(-1893 / 1024), (-473 / 256), (1 / 512), (3 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0854 (h : ∀ c : ℂ, ‖c - (⟨(-3785 / 2048), (7 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(-1893 / 1024), (-473 / 256), (3 / 1024), (1 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-3785 / 2048), (7 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0855 (h : IntegerParameterRepelling ⟨-1850585937500, 4882812500, 1408689294⟩) : (⟨(-237 / 128), (-947 / 512), (1 / 256), (3 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0856 (h : IntegerParameterRepelling ⟨-1850585937500, 6835937500, 1408689294⟩) : (⟨(-237 / 128), (-947 / 512), (3 / 512), (1 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0857 (h : ∀ c : ℂ, ‖c - (⟨(-3787 / 2048), (9 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(-947 / 512), (-1893 / 1024), (1 / 256), (5 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-3787 / 2048), (9 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0858 (h : ∀ c : ℂ, ‖c - (⟨(-3787 / 2048), (11 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(-947 / 512), (-1893 / 1024), (5 / 1024), (3 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-3787 / 2048), (11 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0859 (h : ∀ c : ℂ, ‖c - (⟨(-3785 / 2048), (9 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(-1893 / 1024), (-473 / 256), (1 / 256), (5 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-3785 / 2048), (9 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0860 (h : ∀ c : ℂ, ‖c - (⟨(-3785 / 2048), (11 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(-1893 / 1024), (-473 / 256), (5 / 1024), (3 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-3785 / 2048), (11 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0861 (h : IntegerParameterRepelling ⟨-1848632812500, 6835937500, 1408689294⟩) : (⟨(-947 / 512), (-473 / 256), (3 / 512), (1 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0862 (h : IntegerParameterRepelling ⟨-1847412109375, 244140625, 352172326⟩) : (⟨(-473 / 256), (-3783 / 2048), 0, (1 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0863 (h : IntegerParameterRepelling ⟨-1847412109375, 732421875, 352172326⟩) : (⟨(-473 / 256), (-3783 / 2048), (1 / 2048), (1 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0864 (h : IntegerParameterNotCommon ⟨-1846627211199, 0, 1000000100⟩) : (⟨(-3783 / 2048), (-1891 / 1024), 0, (1 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.notCommon (by decide +kernel) h

theorem globalBox0865 (h : IntegerParameterNotCommon ⟨-1846627211199, 0, 1000000100⟩) : (⟨(-3783 / 2048), (-7565 / 4096), (1 / 2048), (3 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.notCommon (by decide +kernel) h

theorem globalBox0866 (h : ∀ c : ℂ, ‖c - (⟨(-15131 / 8192), (7 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-3783 / 2048), (-7565 / 4096), (3 / 4096), (1 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-15131 / 8192), (7 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0867 (h : IntegerParameterNotCommon ⟨-1846627211199, 0, 1000000100⟩) : (⟨(-7565 / 4096), (-1891 / 1024), (1 / 2048), (3 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.notCommon (by decide +kernel) h

theorem globalBox0868 (h : ∀ c : ℂ, ‖c - (⟨(-15129 / 8192), (7 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-7565 / 4096), (-1891 / 1024), (3 / 4096), (1 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-15129 / 8192), (7 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0869 (h : IntegerParameterRepelling ⟨-1847412109375, 1220703125, 352172326⟩) : (⟨(-473 / 256), (-3783 / 2048), (1 / 1024), (3 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0870 (h : IntegerParameterRepelling ⟨-1847412109375, 1708984375, 352172326⟩) : (⟨(-473 / 256), (-3783 / 2048), (3 / 2048), (1 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0871 (h : IntegerParameterRepelling ⟨-1846923828125, 1220703125, 352172326⟩) : (⟨(-3783 / 2048), (-1891 / 1024), (1 / 1024), (3 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0872 (h : IntegerParameterRepelling ⟨-1846923828125, 1708984375, 352172326⟩) : (⟨(-3783 / 2048), (-1891 / 1024), (3 / 2048), (1 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0873 (h : IntegerParameterNotCommon ⟨-1846627211199, 0, 1000000100⟩) : (⟨(-1891 / 1024), (-3781 / 2048), 0, (1 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.notCommon (by decide +kernel) h

theorem globalBox0874 (h : IntegerParameterNotCommon ⟨-1846627211199, 0, 1000000100⟩) : (⟨(-1891 / 1024), (-7563 / 4096), (1 / 2048), (1 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.notCommon (by decide +kernel) h

theorem globalBox0875 (h : IntegerParameterNotCommon ⟨-1846627211199, 0, 1000000100⟩) : (⟨(-7563 / 4096), (-3781 / 2048), (1 / 2048), (3 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.notCommon (by decide +kernel) h

theorem globalBox0876 (h : ∀ c : ℂ, ‖c - (⟨(-15125 / 8192), (7 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-7563 / 4096), (-3781 / 2048), (3 / 4096), (1 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-15125 / 8192), (7 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0877 (h : IntegerParameterNotCommon ⟨-1846627211199, 0, 1000000100⟩) : (⟨(-3781 / 2048), (-7561 / 4096), 0, (1 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.notCommon (by decide +kernel) h

theorem globalBox0878 (h : IntegerParameterNotCommon ⟨-1846627211199, 0, 1000000100⟩) : (⟨(-7561 / 4096), (-945 / 512), 0, (1 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.notCommon (by decide +kernel) h

theorem globalBox0879 (h : IntegerParameterNotCommon ⟨-1846627211199, 0, 1000000100⟩) : (⟨(-7561 / 4096), (-15121 / 8192), (1 / 4096), (1 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.notCommon (by decide +kernel) h

theorem globalBox0880 (h : IntegerParameterNotCommon ⟨-1846627211199, 0, 1000000100⟩) : (⟨(-15121 / 8192), (-945 / 512), (1 / 4096), (3 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.notCommon (by decide +kernel) h

theorem globalBox0881 (h : IntegerParameterRepelling ⟨-1845764160156, 427246094, 88043084⟩) : (⟨(-15121 / 8192), (-945 / 512), (3 / 8192), (1 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0882 (h : IntegerParameterNotCommon ⟨-1846627211199, 0, 1000000100⟩) : (⟨(-3781 / 2048), (-7561 / 4096), (1 / 2048), (3 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.notCommon (by decide +kernel) h

theorem globalBox0883 (h : ∀ c : ℂ, ‖c - (⟨(-15123 / 8192), (7 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-3781 / 2048), (-7561 / 4096), (3 / 4096), (1 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-15123 / 8192), (7 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0884 (h : ∀ c : ℂ, ‖c - (⟨(-30243 / 16384), (9 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-7561 / 4096), (-15121 / 8192), (1 / 2048), (5 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-30243 / 16384), (9 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0885 (h : ∀ c : ℂ, ‖c - (⟨(-30243 / 16384), (11 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-7561 / 4096), (-15121 / 8192), (5 / 8192), (3 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-30243 / 16384), (11 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0886 (h : ∀ c : ℂ, ‖c - (⟨(-30241 / 16384), (9 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-15121 / 8192), (-945 / 512), (1 / 2048), (5 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-30241 / 16384), (9 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0887 (h : ∀ c : ℂ, ‖c - (⟨(-30241 / 16384), (11 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-15121 / 8192), (-945 / 512), (5 / 8192), (3 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-30241 / 16384), (11 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0888 (h : ∀ c : ℂ, ‖c - (⟨(-15121 / 8192), (7 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-7561 / 4096), (-945 / 512), (3 / 4096), (1 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-15121 / 8192), (7 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0889 (h : ∀ c : ℂ, ‖c - (⟨(-15127 / 8192), (5 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-1891 / 1024), (-7563 / 4096), (1 / 1024), (3 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-15127 / 8192), (5 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0890 (h : ∀ c : ℂ, ‖c - (⟨(-15125 / 8192), (5 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-7563 / 4096), (-3781 / 2048), (1 / 1024), (3 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-15125 / 8192), (5 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0891 (h : ∀ c : ℂ, ‖c - (⟨(-15127 / 8192), (7 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-1891 / 1024), (-7563 / 4096), (3 / 2048), (1 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-15127 / 8192), (7 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0892 (h : ∀ c : ℂ, ‖c - (⟨(-15125 / 8192), (7 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-7563 / 4096), (-3781 / 2048), (3 / 2048), (1 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-15125 / 8192), (7 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0893 (h : ∀ c : ℂ, ‖c - (⟨(-15123 / 8192), (5 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-3781 / 2048), (-7561 / 4096), (1 / 1024), (3 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-15123 / 8192), (5 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0894 (h : ∀ c : ℂ, ‖c - (⟨(-15121 / 8192), (9 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-7561 / 4096), (-945 / 512), (1 / 1024), (5 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-15121 / 8192), (9 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0895 (h : ∀ c : ℂ, ‖c - (⟨(-15121 / 8192), (11 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-7561 / 4096), (-945 / 512), (5 / 4096), (3 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-15121 / 8192), (11 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

end Submission.Obl.characteristic_ray_cover_second_quadrant.GlobalParameterCover
