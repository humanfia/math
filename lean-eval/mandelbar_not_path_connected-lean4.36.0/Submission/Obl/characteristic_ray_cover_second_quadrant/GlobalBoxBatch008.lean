import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_second_quadrant.GlobalBoxBatch007

open Complex Set Filter Topology Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar
open Submission.Obl.relative_characteristic_wake
open Submission.Obl.localized_attachment_neutral_data

namespace Submission.Obl.characteristic_ray_cover_second_quadrant.GlobalParameterCover

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalBox1024 (h : IntegerParameterRepelling ⟨-1830078125000, 5859375000, 2817378585⟩) : (⟨(-469 / 256), (-117 / 64), (1 / 256), (1 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1025 (h : IntegerParameterRepelling ⟨-1833984375000, 9765625000, 2817378585⟩) : (⟨(-235 / 128), (-469 / 256), (1 / 128), (3 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1026 (h : IntegerParameterRepelling ⟨-1833984375000, 13671875000, 2817378585⟩) : (⟨(-235 / 128), (-469 / 256), (3 / 256), (1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1027 (h : IntegerParameterRepelling ⟨-1830078125000, 9765625000, 2817378585⟩) : (⟨(-469 / 256), (-117 / 64), (1 / 128), (3 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1028 (h : IntegerParameterRepelling ⟨-1830078125000, 13671875000, 2817378585⟩) : (⟨(-469 / 256), (-117 / 64), (3 / 256), (1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1029 (h : ∀ c : ℂ, ‖c - (⟨(-943 / 512), (9 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-59 / 32), (-471 / 256), (1 / 64), (5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-943 / 512), (9 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1030 (h : ∀ c : ℂ, ‖c - (⟨(-943 / 512), (11 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-59 / 32), (-471 / 256), (5 / 256), (3 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-943 / 512), (11 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1031 (h : ∀ c : ℂ, ‖c - (⟨(-941 / 512), (9 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-471 / 256), (-235 / 128), (1 / 64), (5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-941 / 512), (9 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1032 (h : ∀ c : ℂ, ‖c - (⟨(-941 / 512), (11 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-471 / 256), (-235 / 128), (5 / 256), (3 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-941 / 512), (11 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1033 (h : ∀ c : ℂ, ‖c - (⟨(-471 / 256), (7 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-59 / 32), (-235 / 128), (3 / 128), (1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-471 / 256), (7 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1034 (h : ∀ c : ℂ, ‖c - (⟨(-939 / 512), (9 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-235 / 128), (-469 / 256), (1 / 64), (5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-939 / 512), (9 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1035 (h : ∀ c : ℂ, ‖c - (⟨(-939 / 512), (11 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-235 / 128), (-469 / 256), (5 / 256), (3 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-939 / 512), (11 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1036 (h : ∀ c : ℂ, ‖c - (⟨(-937 / 512), (9 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-469 / 256), (-117 / 64), (1 / 64), (5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-937 / 512), (9 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1037 (h : ∀ c : ℂ, ‖c - (⟨(-937 / 512), (11 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-469 / 256), (-117 / 64), (5 / 256), (3 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-937 / 512), (11 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1038 (h : ∀ c : ℂ, ‖c - (⟨(-469 / 256), (7 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-235 / 128), (-117 / 64), (3 / 128), (1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-469 / 256), (7 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1039 (h : IntegerParameterRepelling ⟨-1824218750000, 3906250000, 5634757166⟩) : (⟨(-117 / 64), (-233 / 128), 0, (1 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1040 (h : IntegerParameterRepelling ⟨-1824218750000, 11718750000, 5634757166⟩) : (⟨(-117 / 64), (-233 / 128), (1 / 128), (1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1041 (h : IntegerParameterRepelling ⟨-1816406250000, 3906250000, 5634757166⟩) : (⟨(-233 / 128), (-29 / 16), 0, (1 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1042 (h : IntegerParameterRepelling ⟨-1816406250000, 11718750000, 5634757166⟩) : (⟨(-233 / 128), (-29 / 16), (1 / 128), (1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1043 (h : IntegerParameterRepelling ⟨-1824218750000, 19531250000, 5634757166⟩) : (⟨(-117 / 64), (-233 / 128), (1 / 64), (3 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1044 (h : IntegerParameterRepelling ⟨-1824218750000, 27343750000, 5634757166⟩) : (⟨(-117 / 64), (-233 / 128), (3 / 128), (1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1045 (h : IntegerParameterRepelling ⟨-1816406250000, 19531250000, 5634757166⟩) : (⟨(-233 / 128), (-29 / 16), (1 / 64), (3 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1046 (h : IntegerParameterRepelling ⟨-1816406250000, 27343750000, 5634757166⟩) : (⟨(-233 / 128), (-29 / 16), (3 / 128), (1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1047 (h : ∀ c : ℂ, ‖c - (⟨(-471 / 256), (9 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-59 / 32), (-235 / 128), (1 / 32), (5 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-471 / 256), (9 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1048 (h : ∀ c : ℂ, ‖c - (⟨(-471 / 256), (11 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-59 / 32), (-235 / 128), (5 / 128), (3 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-471 / 256), (11 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1049 (h : ∀ c : ℂ, ‖c - (⟨(-469 / 256), (9 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-235 / 128), (-117 / 64), (1 / 32), (5 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-469 / 256), (9 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1050 (h : ∀ c : ℂ, ‖c - (⟨(-469 / 256), (11 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-235 / 128), (-117 / 64), (5 / 128), (3 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-469 / 256), (11 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1051 (h : ∀ c : ℂ, ‖c - (⟨(-235 / 128), (7 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-59 / 32), (-117 / 64), (3 / 64), (1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-235 / 128), (7 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1052 (h : IntegerParameterRepelling ⟨-1820312500000, 39062500000, 11269514329⟩) : (⟨(-117 / 64), (-29 / 16), (1 / 32), (3 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1053 (h : ∀ c : ℂ, ‖c - (⟨(-233 / 128), (7 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-117 / 64), (-29 / 16), (3 / 64), (1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-233 / 128), (7 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1054 (h : ∀ c : ℂ, ‖c - (⟨(-239 / 128), (5 / 64), (1319941558795390354813 / 75557863725914323419136)⟩ : RationalRayDisk).center‖ ≤ ((1319941558795390354813 / 75557863725914323419136) : ℝ) → c ∉ Mandelbar) : (⟨(-15 / 8), (-119 / 64), (1 / 16), (3 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-239 / 128), (5 / 64), (1319941558795390354813 / 75557863725914323419136)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1055 (h : ∀ c : ℂ, ‖c - (⟨(-237 / 128), (5 / 64), (1319941558795390354813 / 75557863725914323419136)⟩ : RationalRayDisk).center‖ ≤ ((1319941558795390354813 / 75557863725914323419136) : ℝ) → c ∉ Mandelbar) : (⟨(-119 / 64), (-59 / 32), (1 / 16), (3 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-237 / 128), (5 / 64), (1319941558795390354813 / 75557863725914323419136)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1056 (h : ∀ c : ℂ, ‖c - (⟨(-119 / 64), (7 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-15 / 8), (-59 / 32), (3 / 32), (1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-119 / 64), (7 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1057 (h : ∀ c : ℂ, ‖c - (⟨(-235 / 128), (5 / 64), (1319941558795390354813 / 75557863725914323419136)⟩ : RationalRayDisk).center‖ ≤ ((1319941558795390354813 / 75557863725914323419136) : ℝ) → c ∉ Mandelbar) : (⟨(-59 / 32), (-117 / 64), (1 / 16), (3 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-235 / 128), (5 / 64), (1319941558795390354813 / 75557863725914323419136)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1058 (h : ∀ c : ℂ, ‖c - (⟨(-233 / 128), (5 / 64), (1319941558795390354813 / 75557863725914323419136)⟩ : RationalRayDisk).center‖ ≤ ((1319941558795390354813 / 75557863725914323419136) : ℝ) → c ∉ Mandelbar) : (⟨(-117 / 64), (-29 / 16), (1 / 16), (3 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-233 / 128), (5 / 64), (1319941558795390354813 / 75557863725914323419136)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1059 (h : ∀ c : ℂ, ‖c - (⟨(-117 / 64), (7 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-59 / 32), (-29 / 16), (3 / 32), (1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-117 / 64), (7 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1060 (h : IntegerParameterRepelling ⟨-1804687500000, 7812500000, 11269514329⟩) : (⟨(-29 / 16), (-115 / 64), 0, (1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1061 (h : IntegerParameterRepelling ⟨-1804687500000, 23437500000, 11269514329⟩) : (⟨(-29 / 16), (-115 / 64), (1 / 64), (1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1062 (h : IntegerParameterRepelling ⟨-1789062500000, 7812500000, 11269514329⟩) : (⟨(-115 / 64), (-57 / 32), 0, (1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1063 (h : IntegerParameterRepelling ⟨-1789062500000, 23437500000, 11269514329⟩) : (⟨(-115 / 64), (-57 / 32), (1 / 64), (1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1064 (h : IntegerParameterRepelling ⟨-1796875000000, 46875000000, 22539028654⟩) : (⟨(-29 / 16), (-57 / 32), (1 / 32), (1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1065 (h : IntegerParameterRepelling ⟨-1765625000000, 15625000000, 22539028654⟩) : (⟨(-57 / 32), (-7 / 4), 0, (1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1066 (h : IntegerParameterRepelling ⟨-1765625000000, 46875000000, 22539028654⟩) : (⟨(-57 / 32), (-7 / 4), (1 / 32), (1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1067 (h : IntegerParameterRepelling ⟨-1796875000000, 78125000000, 22539028654⟩) : (⟨(-29 / 16), (-57 / 32), (1 / 16), (3 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1068 (h : ∀ c : ℂ, ‖c - (⟨(-115 / 64), (7 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-29 / 16), (-57 / 32), (3 / 32), (1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-115 / 64), (7 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1069 (h : IntegerParameterRepelling ⟨-1765625000000, 78125000000, 22539028654⟩) : (⟨(-57 / 32), (-7 / 4), (1 / 16), (3 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1070 (h : ∀ c : ℂ, ‖c - (⟨(-113 / 64), (7 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-57 / 32), (-7 / 4), (3 / 32), (1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-113 / 64), (7 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1071 (h : ∀ c : ℂ, ‖c - (⟨(-59 / 32), (5 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((53427477812563075941785 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-15 / 8), (-29 / 16), (1 / 8), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-59 / 32), (5 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1072 (h : ∀ c : ℂ, ‖c - (⟨(-59 / 32), (7 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((53427477812563075941785 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-15 / 8), (-29 / 16), (3 / 16), (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-59 / 32), (7 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1073 (h : IntegerParameterRepelling ⟨-1781250000000, 156250000000, 45078057304⟩) : (⟨(-29 / 16), (-7 / 4), (1 / 8), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1074 (h : ∀ c : ℂ, ‖c - (⟨(-57 / 32), (7 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((53427477812563075941785 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-29 / 16), (-7 / 4), (3 / 16), (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-57 / 32), (7 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1075 (h : ∀ c : ℂ, ‖c - (⟨(-31 / 16), (3 / 8), (168952519525809965416053 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((168952519525809965416053 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨-2, (-15 / 8), (1 / 4), (1 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-31 / 16), (3 / 8), (168952519525809965416053 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1076 (h : ∀ c : ℂ, ‖c - (⟨(-29 / 16), (5 / 16), (106854955625126151883569 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((106854955625126151883569 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-15 / 8), (-7 / 4), (1 / 4), (3 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-29 / 16), (5 / 16), (106854955625126151883569 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1077 (h : ∀ c : ℂ, ‖c - (⟨(-29 / 16), (7 / 16), (106854955625126151883569 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((106854955625126151883569 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-15 / 8), (-7 / 4), (3 / 8), (1 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-29 / 16), (7 / 16), (106854955625126151883569 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1078 (h : IntegerParameterRepelling ⟨-1734375000000, 15625000000, 22539028654⟩) : (⟨(-7 / 4), (-55 / 32), 0, (1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1079 (h : IntegerParameterRepelling ⟨-1734375000000, 46875000000, 22539028654⟩) : (⟨(-7 / 4), (-55 / 32), (1 / 32), (1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1080 (h : IntegerParameterRepelling ⟨-1703125000000, 15625000000, 22539028654⟩) : (⟨(-55 / 32), (-27 / 16), 0, (1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1081 (h : IntegerParameterRepelling ⟨-1703125000000, 46875000000, 22539028654⟩) : (⟨(-55 / 32), (-27 / 16), (1 / 32), (1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1082 (h : IntegerParameterRepelling ⟨-1718750000000, 93750000000, 45078057304⟩) : (⟨(-7 / 4), (-27 / 16), (1 / 16), (1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1083 (h : IntegerParameterRepelling ⟨-1671875000000, 15625000000, 22539028654⟩) : (⟨(-27 / 16), (-53 / 32), 0, (1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1084 (h : IntegerParameterRepelling ⟨-1671875000000, 46875000000, 22539028654⟩) : (⟨(-27 / 16), (-53 / 32), (1 / 32), (1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1085 (h : IntegerParameterRepelling ⟨-1648437500000, 7812500000, 11269514329⟩) : (⟨(-53 / 32), (-105 / 64), 0, (1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1086 (h : IntegerParameterRepelling ⟨-1648437500000, 23437500000, 11269514329⟩) : (⟨(-53 / 32), (-105 / 64), (1 / 64), (1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1087 (h : IntegerParameterRepelling ⟨-1632812500000, 7812500000, 11269514329⟩) : (⟨(-105 / 64), (-13 / 8), 0, (1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1088 (h : IntegerParameterRepelling ⟨-1632812500000, 23437500000, 11269514329⟩) : (⟨(-105 / 64), (-13 / 8), (1 / 64), (1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1089 (h : IntegerParameterRepelling ⟨-1640625000000, 46875000000, 22539028654⟩) : (⟨(-53 / 32), (-13 / 8), (1 / 32), (1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1090 (h : IntegerParameterRepelling ⟨-1656250000000, 93750000000, 45078057304⟩) : (⟨(-27 / 16), (-13 / 8), (1 / 16), (1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1091 (h : IntegerParameterRepelling ⟨-1687500000000, 187500000000, 90156114605⟩) : (⟨(-7 / 4), (-13 / 8), (1 / 8), (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1092 (h : IntegerParameterRepelling ⟨-1617187500000, 7812500000, 11269514329⟩) : (⟨(-13 / 8), (-103 / 64), 0, (1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1093 (h : IntegerParameterRepelling ⟨-1617187500000, 23437500000, 11269514329⟩) : (⟨(-13 / 8), (-103 / 64), (1 / 64), (1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1094 (h : IntegerParameterRepelling ⟨-1601562500000, 7812500000, 11269514329⟩) : (⟨(-103 / 64), (-51 / 32), 0, (1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1095 (h : IntegerParameterRepelling ⟨-1601562500000, 23437500000, 11269514329⟩) : (⟨(-103 / 64), (-51 / 32), (1 / 64), (1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1096 (h : IntegerParameterRepelling ⟨-1609375000000, 46875000000, 22539028654⟩) : (⟨(-13 / 8), (-51 / 32), (1 / 32), (1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1097 (h : IntegerParameterRepelling ⟨-1578125000000, 15625000000, 22539028654⟩) : (⟨(-51 / 32), (-25 / 16), 0, (1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1098 (h : IntegerParameterRepelling ⟨-1578125000000, 46875000000, 22539028654⟩) : (⟨(-51 / 32), (-25 / 16), (1 / 32), (1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1099 (h : IntegerParameterRepelling ⟨-1593750000000, 93750000000, 45078057304⟩) : (⟨(-13 / 8), (-25 / 16), (1 / 16), (1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1100 (h : IntegerParameterRepelling ⟨-1546875000000, 15625000000, 22539028654⟩) : (⟨(-25 / 16), (-49 / 32), 0, (1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1101 (h : IntegerParameterRepelling ⟨-1546875000000, 46875000000, 22539028654⟩) : (⟨(-25 / 16), (-49 / 32), (1 / 32), (1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1102 (h : IntegerParameterRepelling ⟨-1515625000000, 15625000000, 22539028654⟩) : (⟨(-49 / 32), (-3 / 2), 0, (1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1103 (h : IntegerParameterRepelling ⟨-1515625000000, 46875000000, 22539028654⟩) : (⟨(-49 / 32), (-3 / 2), (1 / 32), (1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1104 (h : IntegerParameterRepelling ⟨-1531250000000, 93750000000, 45078057304⟩) : (⟨(-25 / 16), (-3 / 2), (1 / 16), (1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1105 (h : IntegerParameterRepelling ⟨-1593750000000, 156250000000, 45078057304⟩) : (⟨(-13 / 8), (-25 / 16), (1 / 8), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1106 (h : IntegerParameterRepelling ⟨-1593750000000, 218750000000, 45078057304⟩) : (⟨(-13 / 8), (-25 / 16), (3 / 16), (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1107 (h : IntegerParameterRepelling ⟨-1531250000000, 156250000000, 45078057304⟩) : (⟨(-25 / 16), (-3 / 2), (1 / 8), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1108 (h : ∀ c : ℂ, ‖c - (⟨(-99 / 64), (7 / 32), (21119064940726245677007 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((21119064940726245677007 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-25 / 16), (-49 / 32), (3 / 16), (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-99 / 64), (7 / 32), (21119064940726245677007 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1109 (h : ∀ c : ℂ, ‖c - (⟨(-97 / 64), (13 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-49 / 32), (-3 / 2), (3 / 16), (7 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-97 / 64), (13 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1110 (h : ∀ c : ℂ, ‖c - (⟨(-97 / 64), (15 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-49 / 32), (-3 / 2), (7 / 32), (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-97 / 64), (15 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1111 (h : ∀ c : ℂ, ‖c - (⟨(-55 / 32), (5 / 16), (84476259762904982708027 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((84476259762904982708027 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-7 / 4), (-27 / 16), (1 / 4), (3 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-55 / 32), (5 / 16), (84476259762904982708027 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1112 (h : ∀ c : ℂ, ‖c - (⟨(-53 / 32), (5 / 16), (84476259762904982708027 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((84476259762904982708027 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-27 / 16), (-13 / 8), (1 / 4), (3 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-53 / 32), (5 / 16), (84476259762904982708027 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1113 (h : ∀ c : ℂ, ‖c - (⟨(-27 / 16), (7 / 16), (106854955625126151883569 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((106854955625126151883569 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-7 / 4), (-13 / 8), (3 / 8), (1 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-27 / 16), (7 / 16), (106854955625126151883569 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1114 (h : ∀ c : ℂ, ‖c - (⟨(-51 / 32), (5 / 16), (84476259762904982708027 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((84476259762904982708027 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-13 / 8), (-25 / 16), (1 / 4), (3 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-51 / 32), (5 / 16), (84476259762904982708027 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1115 (h : ∀ c : ℂ, ‖c - (⟨(-49 / 32), (5 / 16), (84476259762904982708027 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((84476259762904982708027 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-25 / 16), (-3 / 2), (1 / 4), (3 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-49 / 32), (5 / 16), (84476259762904982708027 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1116 (h : ∀ c : ℂ, ‖c - (⟨(-25 / 16), (7 / 16), (106854955625126151883569 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((106854955625126151883569 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-13 / 8), (-3 / 2), (3 / 8), (1 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-25 / 16), (7 / 16), (106854955625126151883569 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1117 (h : ∀ c : ℂ, ‖c - (⟨(-15 / 8), (3 / 4), (337905039051619930832105 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((337905039051619930832105 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨-2, (-7 / 4), (1 / 2), 1⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-15 / 8), (3 / 4), (337905039051619930832105 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1118 (h : ∀ c : ℂ, ‖c - (⟨(-13 / 8), (5 / 8), (213709911250252303767137 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((213709911250252303767137 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-7 / 4), (-3 / 2), (1 / 2), (3 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-13 / 8), (5 / 8), (213709911250252303767137 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1119 (h : ∀ c : ℂ, ‖c - (⟨(-13 / 8), (7 / 8), (213709911250252303767137 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((213709911250252303767137 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-7 / 4), (-3 / 2), (3 / 4), 1⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-13 / 8), (7 / 8), (213709911250252303767137 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1120 (h : IntegerParameterRepelling ⟨-1468750000000, 31250000000, 45078057304⟩) : (⟨(-3 / 2), (-23 / 16), 0, (1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1121 (h : IntegerParameterRepelling ⟨-1468750000000, 93750000000, 45078057304⟩) : (⟨(-3 / 2), (-23 / 16), (1 / 16), (1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1122 (h : IntegerParameterRepelling ⟨-1406250000000, 31250000000, 45078057304⟩) : (⟨(-23 / 16), (-11 / 8), 0, (1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1123 (h : IntegerParameterRepelling ⟨-1406250000000, 93750000000, 45078057304⟩) : (⟨(-23 / 16), (-11 / 8), (1 / 16), (1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1124 (h : IntegerParameterRepelling ⟨-1484375000000, 140625000000, 22539028654⟩) : (⟨(-3 / 2), (-47 / 32), (1 / 8), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1125 (h : ∀ c : ℂ, ‖c - (⟨(-95 / 64), (11 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-3 / 2), (-47 / 32), (5 / 32), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-95 / 64), (11 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1126 (h : IntegerParameterRepelling ⟨-1453125000000, 140625000000, 22539028654⟩) : (⟨(-47 / 32), (-23 / 16), (1 / 8), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1127 (h : IntegerParameterRepelling ⟨-1453125000000, 171875000000, 22539028654⟩) : (⟨(-47 / 32), (-23 / 16), (5 / 32), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1128 (h : ∀ c : ℂ, ‖c - (⟨(-95 / 64), (13 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-3 / 2), (-47 / 32), (3 / 16), (7 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-95 / 64), (13 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1129 (h : ∀ c : ℂ, ‖c - (⟨(-95 / 64), (15 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-3 / 2), (-47 / 32), (7 / 32), (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-95 / 64), (15 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1130 (h : ∀ c : ℂ, ‖c - (⟨(-93 / 64), (13 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-47 / 32), (-23 / 16), (3 / 16), (7 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-93 / 64), (13 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1131 (h : ∀ c : ℂ, ‖c - (⟨(-93 / 64), (15 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-47 / 32), (-23 / 16), (7 / 32), (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-93 / 64), (15 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1132 (h : IntegerParameterRepelling ⟨-1421875000000, 140625000000, 22539028654⟩) : (⟨(-23 / 16), (-45 / 32), (1 / 8), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1133 (h : IntegerParameterRepelling ⟨-1421875000000, 171875000000, 22539028654⟩) : (⟨(-23 / 16), (-45 / 32), (5 / 32), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1134 (h : IntegerParameterRepelling ⟨-1390625000000, 140625000000, 22539028654⟩) : (⟨(-45 / 32), (-11 / 8), (1 / 8), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1135 (h : ∀ c : ℂ, ‖c - (⟨(-179 / 128), (21 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-45 / 32), (-89 / 64), (5 / 32), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-179 / 128), (21 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1136 (h : ∀ c : ℂ, ‖c - (⟨(-179 / 128), (23 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-45 / 32), (-89 / 64), (11 / 64), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-179 / 128), (23 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1137 (h : ∀ c : ℂ, ‖c - (⟨(-177 / 128), (21 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-89 / 64), (-11 / 8), (5 / 32), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-177 / 128), (21 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1138 (h : ∀ c : ℂ, ‖c - (⟨(-177 / 128), (23 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-89 / 64), (-11 / 8), (11 / 64), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-177 / 128), (23 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1139 (h : ∀ c : ℂ, ‖c - (⟨(-91 / 64), (13 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-23 / 16), (-45 / 32), (3 / 16), (7 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-91 / 64), (13 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1140 (h : ∀ c : ℂ, ‖c - (⟨(-91 / 64), (15 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-23 / 16), (-45 / 32), (7 / 32), (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-91 / 64), (15 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1141 (h : ∀ c : ℂ, ‖c - (⟨(-179 / 128), (13 / 64), (1319941558795390354813 / 75557863725914323419136)⟩ : RationalRayDisk).center‖ ≤ ((1319941558795390354813 / 75557863725914323419136) : ℝ) → c ∉ Mandelbar) : (⟨(-45 / 32), (-89 / 64), (3 / 16), (7 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-179 / 128), (13 / 64), (1319941558795390354813 / 75557863725914323419136)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1142 (h : ∀ c : ℂ, ‖c - (⟨(-177 / 128), (13 / 64), (1319941558795390354813 / 75557863725914323419136)⟩ : RationalRayDisk).center‖ ≤ ((1319941558795390354813 / 75557863725914323419136) : ℝ) → c ∉ Mandelbar) : (⟨(-89 / 64), (-11 / 8), (3 / 16), (7 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-177 / 128), (13 / 64), (1319941558795390354813 / 75557863725914323419136)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1143 (h : ∀ c : ℂ, ‖c - (⟨(-89 / 64), (15 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-45 / 32), (-11 / 8), (7 / 32), (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-89 / 64), (15 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1144 (h : IntegerParameterRepelling ⟨-1343750000000, 31250000000, 45078057304⟩) : (⟨(-11 / 8), (-21 / 16), 0, (1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1145 (h : IntegerParameterRepelling ⟨-1359375000000, 78125000000, 22539028654⟩) : (⟨(-11 / 8), (-43 / 32), (1 / 16), (3 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1146 (h : IntegerParameterRepelling ⟨-1359375000000, 109375000000, 22539028654⟩) : (⟨(-11 / 8), (-43 / 32), (3 / 32), (1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1147 (h : IntegerParameterRepelling ⟨-1328125000000, 78125000000, 22539028654⟩) : (⟨(-43 / 32), (-21 / 16), (1 / 16), (3 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1148 (h : IntegerParameterRepelling ⟨-1328125000000, 109375000000, 22539028654⟩) : (⟨(-43 / 32), (-21 / 16), (3 / 32), (1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1149 (h : IntegerParameterRepelling ⟨-1281250000000, 31250000000, 45078057304⟩) : (⟨(-21 / 16), (-5 / 4), 0, (1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1150 (h : IntegerParameterRepelling ⟨-1296875000000, 78125000000, 22539028654⟩) : (⟨(-21 / 16), (-41 / 32), (1 / 16), (3 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1151 (h : IntegerParameterRepelling ⟨-1296875000000, 109375000000, 22539028654⟩) : (⟨(-21 / 16), (-41 / 32), (3 / 32), (1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

end Submission.Obl.characteristic_ray_cover_second_quadrant.GlobalParameterCover
