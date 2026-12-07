import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_second_quadrant.GlobalBoxBatch008

open Complex Set Filter Topology Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar
open Submission.Obl.relative_characteristic_wake
open Submission.Obl.localized_attachment_neutral_data

namespace Submission.Obl.characteristic_ray_cover_second_quadrant.GlobalParameterCover

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalBox1152 (h : IntegerParameterRepelling ⟨-1265625000000, 78125000000, 22539028654⟩) : (⟨(-41 / 32), (-5 / 4), (1 / 16), (3 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1153 (h : IntegerParameterRepelling ⟨-1265625000000, 109375000000, 22539028654⟩) : (⟨(-41 / 32), (-5 / 4), (3 / 32), (1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1154 (h : IntegerParameterRepelling ⟨-1367187500000, 132812500000, 11269514329⟩) : (⟨(-11 / 8), (-87 / 64), (1 / 8), (9 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1155 (h : IntegerParameterRepelling ⟨-1367187500000, 148437500000, 11269514329⟩) : (⟨(-11 / 8), (-87 / 64), (9 / 64), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1156 (h : IntegerParameterRepelling ⟨-1351562500000, 132812500000, 11269514329⟩) : (⟨(-87 / 64), (-43 / 32), (1 / 8), (9 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1157 (h : IntegerParameterRepelling ⟨-1351562500000, 148437500000, 11269514329⟩) : (⟨(-87 / 64), (-43 / 32), (9 / 64), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1158 (h : ∀ c : ℂ, ‖c - (⟨(-175 / 128), (21 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-11 / 8), (-87 / 64), (5 / 32), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-175 / 128), (21 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1159 (h : ∀ c : ℂ, ‖c - (⟨(-175 / 128), (23 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-11 / 8), (-87 / 64), (11 / 64), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-175 / 128), (23 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1160 (h : ∀ c : ℂ, ‖c - (⟨(-173 / 128), (21 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-87 / 64), (-43 / 32), (5 / 32), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-173 / 128), (21 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1161 (h : ∀ c : ℂ, ‖c - (⟨(-173 / 128), (23 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-87 / 64), (-43 / 32), (11 / 64), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-173 / 128), (23 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1162 (h : IntegerParameterRepelling ⟨-1335937500000, 132812500000, 11269514329⟩) : (⟨(-43 / 32), (-85 / 64), (1 / 8), (9 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1163 (h : IntegerParameterRepelling ⟨-1335937500000, 148437500000, 11269514329⟩) : (⟨(-43 / 32), (-85 / 64), (9 / 64), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1164 (h : IntegerParameterRepelling ⟨-1320312500000, 132812500000, 11269514329⟩) : (⟨(-85 / 64), (-21 / 16), (1 / 8), (9 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1165 (h : ∀ c : ℂ, ‖c - (⟨(-339 / 256), (37 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-85 / 64), (-169 / 128), (9 / 64), (19 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-339 / 256), (37 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1166 (h : ∀ c : ℂ, ‖c - (⟨(-339 / 256), (39 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-85 / 64), (-169 / 128), (19 / 128), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-339 / 256), (39 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1167 (h : ∀ c : ℂ, ‖c - (⟨(-337 / 256), (37 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-169 / 128), (-21 / 16), (9 / 64), (19 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-337 / 256), (37 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1168 (h : ∀ c : ℂ, ‖c - (⟨(-337 / 256), (39 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-169 / 128), (-21 / 16), (19 / 128), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-337 / 256), (39 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1169 (h : ∀ c : ℂ, ‖c - (⟨(-343 / 256), (21 / 128), (10559532470363122838505 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((10559532470363122838505 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-43 / 32), (-171 / 128), (5 / 32), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-343 / 256), (21 / 128), (10559532470363122838505 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1170 (h : ∀ c : ℂ, ‖c - (⟨(-341 / 256), (21 / 128), (10559532470363122838505 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((10559532470363122838505 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-171 / 128), (-85 / 64), (5 / 32), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-341 / 256), (21 / 128), (10559532470363122838505 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1171 (h : ∀ c : ℂ, ‖c - (⟨(-171 / 128), (23 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-43 / 32), (-85 / 64), (11 / 64), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-171 / 128), (23 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1172 (h : ∀ c : ℂ, ‖c - (⟨(-339 / 256), (21 / 128), (10559532470363122838505 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((10559532470363122838505 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-85 / 64), (-169 / 128), (5 / 32), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-339 / 256), (21 / 128), (10559532470363122838505 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1173 (h : ∀ c : ℂ, ‖c - (⟨(-337 / 256), (21 / 128), (10559532470363122838505 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((10559532470363122838505 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-169 / 128), (-21 / 16), (5 / 32), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-337 / 256), (21 / 128), (10559532470363122838505 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1174 (h : ∀ c : ℂ, ‖c - (⟨(-339 / 256), (23 / 128), (10559532470363122838505 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((10559532470363122838505 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-85 / 64), (-169 / 128), (11 / 64), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-339 / 256), (23 / 128), (10559532470363122838505 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1175 (h : ∀ c : ℂ, ‖c - (⟨(-337 / 256), (23 / 128), (10559532470363122838505 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((10559532470363122838505 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-169 / 128), (-21 / 16), (11 / 64), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-337 / 256), (23 / 128), (10559532470363122838505 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1176 (h : ∀ c : ℂ, ‖c - (⟨(-175 / 128), (13 / 64), (1319941558795390354813 / 75557863725914323419136)⟩ : RationalRayDisk).center‖ ≤ ((1319941558795390354813 / 75557863725914323419136) : ℝ) → c ∉ Mandelbar) : (⟨(-11 / 8), (-87 / 64), (3 / 16), (7 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-175 / 128), (13 / 64), (1319941558795390354813 / 75557863725914323419136)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1177 (h : ∀ c : ℂ, ‖c - (⟨(-173 / 128), (25 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-87 / 64), (-43 / 32), (3 / 16), (13 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-173 / 128), (25 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1178 (h : ∀ c : ℂ, ‖c - (⟨(-173 / 128), (27 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-87 / 64), (-43 / 32), (13 / 64), (7 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-173 / 128), (27 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1179 (h : ∀ c : ℂ, ‖c - (⟨(-87 / 64), (15 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-11 / 8), (-43 / 32), (7 / 32), (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-87 / 64), (15 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1180 (h : ∀ c : ℂ, ‖c - (⟨(-171 / 128), (25 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-43 / 32), (-85 / 64), (3 / 16), (13 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-171 / 128), (25 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1181 (h : ∀ c : ℂ, ‖c - (⟨(-171 / 128), (27 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-43 / 32), (-85 / 64), (13 / 64), (7 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-171 / 128), (27 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1182 (h : ∀ c : ℂ, ‖c - (⟨(-169 / 128), (25 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-85 / 64), (-21 / 16), (3 / 16), (13 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-169 / 128), (25 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1183 (h : ∀ c : ℂ, ‖c - (⟨(-169 / 128), (27 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-85 / 64), (-21 / 16), (13 / 64), (7 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-169 / 128), (27 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1184 (h : IntegerParameterRepelling ⟨-1328125000000, 234375000000, 22539028654⟩) : (⟨(-43 / 32), (-21 / 16), (7 / 32), (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1185 (h : IntegerParameterRepelling ⟨-1304687500000, 132812500000, 11269514329⟩) : (⟨(-21 / 16), (-83 / 64), (1 / 8), (9 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1186 (h : ∀ c : ℂ, ‖c - (⟨(-335 / 256), (37 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-21 / 16), (-167 / 128), (9 / 64), (19 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-335 / 256), (37 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1187 (h : ∀ c : ℂ, ‖c - (⟨(-335 / 256), (39 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-21 / 16), (-167 / 128), (19 / 128), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-335 / 256), (39 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1188 (h : ∀ c : ℂ, ‖c - (⟨(-333 / 256), (37 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-167 / 128), (-83 / 64), (9 / 64), (19 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-333 / 256), (37 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1189 (h : ∀ c : ℂ, ‖c - (⟨(-333 / 256), (39 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-167 / 128), (-83 / 64), (19 / 128), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-333 / 256), (39 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1190 (h : IntegerParameterRepelling ⟨-1289062500000, 132812500000, 11269514329⟩) : (⟨(-83 / 64), (-41 / 32), (1 / 8), (9 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1191 (h : ∀ c : ℂ, ‖c - (⟨(-331 / 256), (37 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-83 / 64), (-165 / 128), (9 / 64), (19 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-331 / 256), (37 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1192 (h : ∀ c : ℂ, ‖c - (⟨(-331 / 256), (39 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-83 / 64), (-165 / 128), (19 / 128), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-331 / 256), (39 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1193 (h : ∀ c : ℂ, ‖c - (⟨(-329 / 256), (37 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-165 / 128), (-41 / 32), (9 / 64), (19 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-329 / 256), (37 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1194 (h : ∀ c : ℂ, ‖c - (⟨(-329 / 256), (39 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-165 / 128), (-41 / 32), (19 / 128), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-329 / 256), (39 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1195 (h : ∀ c : ℂ, ‖c - (⟨(-335 / 256), (21 / 128), (10559532470363122838505 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((10559532470363122838505 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-21 / 16), (-167 / 128), (5 / 32), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-335 / 256), (21 / 128), (10559532470363122838505 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1196 (h : ∀ c : ℂ, ‖c - (⟨(-333 / 256), (41 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-167 / 128), (-83 / 64), (5 / 32), (21 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-333 / 256), (41 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1197 (h : ∀ c : ℂ, ‖c - (⟨(-333 / 256), (43 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-167 / 128), (-83 / 64), (21 / 128), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-333 / 256), (43 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1198 (h : ∀ c : ℂ, ‖c - (⟨(-335 / 256), (23 / 128), (10559532470363122838505 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((10559532470363122838505 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-21 / 16), (-167 / 128), (11 / 64), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-335 / 256), (23 / 128), (10559532470363122838505 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1199 (h : ∀ c : ℂ, ‖c - (⟨(-333 / 256), (23 / 128), (10559532470363122838505 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((10559532470363122838505 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-167 / 128), (-83 / 64), (11 / 64), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-333 / 256), (23 / 128), (10559532470363122838505 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1200 (h : ∀ c : ℂ, ‖c - (⟨(-331 / 256), (41 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-83 / 64), (-165 / 128), (5 / 32), (21 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-331 / 256), (41 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1201 (h : ∀ c : ℂ, ‖c - (⟨(-331 / 256), (43 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-83 / 64), (-165 / 128), (21 / 128), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-331 / 256), (43 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1202 (h : ∀ c : ℂ, ‖c - (⟨(-329 / 256), (41 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-165 / 128), (-41 / 32), (5 / 32), (21 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-329 / 256), (41 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1203 (h : ∀ c : ℂ, ‖c - (⟨(-329 / 256), (43 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-165 / 128), (-41 / 32), (21 / 128), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-329 / 256), (43 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1204 (h : ∀ c : ℂ, ‖c - (⟨(-331 / 256), (23 / 128), (10559532470363122838505 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((10559532470363122838505 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-83 / 64), (-165 / 128), (11 / 64), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-331 / 256), (23 / 128), (10559532470363122838505 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1205 (h : ∀ c : ℂ, ‖c - (⟨(-329 / 256), (45 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-165 / 128), (-41 / 32), (11 / 64), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-329 / 256), (45 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1206 (h : ∀ c : ℂ, ‖c - (⟨(-329 / 256), (47 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-165 / 128), (-41 / 32), (23 / 128), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-329 / 256), (47 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1207 (h : IntegerParameterRepelling ⟨-1273437500000, 132812500000, 11269514329⟩) : (⟨(-41 / 32), (-81 / 64), (1 / 8), (9 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1208 (h : ∀ c : ℂ, ‖c - (⟨(-327 / 256), (37 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-41 / 32), (-163 / 128), (9 / 64), (19 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-327 / 256), (37 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1209 (h : ∀ c : ℂ, ‖c - (⟨(-327 / 256), (39 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-41 / 32), (-163 / 128), (19 / 128), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-327 / 256), (39 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1210 (h : ∀ c : ℂ, ‖c - (⟨(-325 / 256), (37 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-163 / 128), (-81 / 64), (9 / 64), (19 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-325 / 256), (37 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1211 (h : ∀ c : ℂ, ‖c - (⟨(-325 / 256), (39 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-163 / 128), (-81 / 64), (19 / 128), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-325 / 256), (39 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1212 (h : IntegerParameterRepelling ⟨-1257812500000, 132812500000, 11269514329⟩) : (⟨(-81 / 64), (-5 / 4), (1 / 8), (9 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1213 (h : IntegerParameterRepelling ⟨-1261718750000, 144531250000, 5634757166⟩) : (⟨(-81 / 64), (-161 / 128), (9 / 64), (19 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1214 (h : ∀ c : ℂ, ‖c - (⟨(-647 / 512), (39 / 256), (5279766235181561419253 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((5279766235181561419253 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-81 / 64), (-323 / 256), (19 / 128), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-647 / 512), (39 / 256), (5279766235181561419253 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1215 (h : ∀ c : ℂ, ‖c - (⟨(-645 / 512), (39 / 256), (5279766235181561419253 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((5279766235181561419253 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-323 / 256), (-161 / 128), (19 / 128), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-645 / 512), (39 / 256), (5279766235181561419253 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1216 (h : IntegerParameterRepelling ⟨-1253906250000, 144531250000, 5634757166⟩) : (⟨(-161 / 128), (-5 / 4), (9 / 64), (19 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1217 (h : ∀ c : ℂ, ‖c - (⟨(-643 / 512), (39 / 256), (5279766235181561419253 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((5279766235181561419253 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-161 / 128), (-321 / 256), (19 / 128), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-643 / 512), (39 / 256), (5279766235181561419253 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1218 (h : ∀ c : ℂ, ‖c - (⟨(-641 / 512), (39 / 256), (5279766235181561419253 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((5279766235181561419253 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-321 / 256), (-5 / 4), (19 / 128), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-641 / 512), (39 / 256), (5279766235181561419253 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1219 (h : ∀ c : ℂ, ‖c - (⟨(-327 / 256), (41 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-41 / 32), (-163 / 128), (5 / 32), (21 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-327 / 256), (41 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1220 (h : ∀ c : ℂ, ‖c - (⟨(-327 / 256), (43 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-41 / 32), (-163 / 128), (21 / 128), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-327 / 256), (43 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1221 (h : ∀ c : ℂ, ‖c - (⟨(-325 / 256), (41 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-163 / 128), (-81 / 64), (5 / 32), (21 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-325 / 256), (41 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1222 (h : ∀ c : ℂ, ‖c - (⟨(-325 / 256), (43 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-163 / 128), (-81 / 64), (21 / 128), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-325 / 256), (43 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1223 (h : IntegerParameterRepelling ⟨-1273437500000, 179687500000, 11269514329⟩) : (⟨(-41 / 32), (-81 / 64), (11 / 64), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1224 (h : ∀ c : ℂ, ‖c - (⟨(-647 / 512), (41 / 256), (5279766235181561419253 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((5279766235181561419253 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-81 / 64), (-323 / 256), (5 / 32), (21 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-647 / 512), (41 / 256), (5279766235181561419253 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1225 (h : ∀ c : ℂ, ‖c - (⟨(-645 / 512), (41 / 256), (5279766235181561419253 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((5279766235181561419253 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-323 / 256), (-161 / 128), (5 / 32), (21 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-645 / 512), (41 / 256), (5279766235181561419253 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1226 (h : IntegerParameterRepelling ⟨-1261718750000, 167968750000, 5634757166⟩) : (⟨(-81 / 64), (-161 / 128), (21 / 128), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1227 (h : ∀ c : ℂ, ‖c - (⟨(-643 / 512), (41 / 256), (5279766235181561419253 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((5279766235181561419253 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-161 / 128), (-321 / 256), (5 / 32), (21 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-643 / 512), (41 / 256), (5279766235181561419253 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1228 (h : ∀ c : ℂ, ‖c - (⟨(-641 / 512), (81 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-321 / 256), (-5 / 4), (5 / 32), (41 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-641 / 512), (81 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1229 (h : ∀ c : ℂ, ‖c - (⟨(-641 / 512), (83 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-321 / 256), (-5 / 4), (41 / 256), (21 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-641 / 512), (83 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1230 (h : IntegerParameterRepelling ⟨-1253906250000, 167968750000, 5634757166⟩) : (⟨(-161 / 128), (-5 / 4), (21 / 128), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1231 (h : IntegerParameterRepelling ⟨-1257812500000, 179687500000, 11269514329⟩) : (⟨(-81 / 64), (-5 / 4), (11 / 64), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1232 (h : IntegerParameterRepelling ⟨-1304687500000, 195312500000, 11269514329⟩) : (⟨(-21 / 16), (-83 / 64), (3 / 16), (13 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1233 (h : ∀ c : ℂ, ‖c - (⟨(-167 / 128), (27 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-21 / 16), (-83 / 64), (13 / 64), (7 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-167 / 128), (27 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1234 (h : IntegerParameterRepelling ⟨-1289062500000, 195312500000, 11269514329⟩) : (⟨(-83 / 64), (-41 / 32), (3 / 16), (13 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1235 (h : IntegerParameterRepelling ⟨-1289062500000, 210937500000, 11269514329⟩) : (⟨(-83 / 64), (-41 / 32), (13 / 64), (7 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1236 (h : IntegerParameterRepelling ⟨-1296875000000, 234375000000, 22539028654⟩) : (⟨(-21 / 16), (-41 / 32), (7 / 32), (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1237 (h : IntegerParameterRepelling ⟨-1265625000000, 203125000000, 22539028654⟩) : (⟨(-41 / 32), (-5 / 4), (3 / 16), (7 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1238 (h : IntegerParameterRepelling ⟨-1265625000000, 234375000000, 22539028654⟩) : (⟨(-41 / 32), (-5 / 4), (7 / 32), (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1239 (h : ∀ c : ℂ, ‖c - (⟨(-47 / 32), (9 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((53427477812563075941785 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-3 / 2), (-23 / 16), (1 / 4), (5 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-47 / 32), (9 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1240 (h : ∀ c : ℂ, ‖c - (⟨(-47 / 32), (11 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((53427477812563075941785 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-3 / 2), (-23 / 16), (5 / 16), (3 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-47 / 32), (11 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1241 (h : ∀ c : ℂ, ‖c - (⟨(-45 / 32), (9 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((53427477812563075941785 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-23 / 16), (-11 / 8), (1 / 4), (5 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-45 / 32), (9 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1242 (h : ∀ c : ℂ, ‖c - (⟨(-45 / 32), (11 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((53427477812563075941785 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-23 / 16), (-11 / 8), (5 / 16), (3 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-45 / 32), (11 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1243 (h : ∀ c : ℂ, ‖c - (⟨(-23 / 16), (7 / 16), (106854955625126151883569 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((106854955625126151883569 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-3 / 2), (-11 / 8), (3 / 8), (1 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-23 / 16), (7 / 16), (106854955625126151883569 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1244 (h : ∀ c : ℂ, ‖c - (⟨(-87 / 64), (9 / 32), (21119064940726245677007 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((21119064940726245677007 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-11 / 8), (-43 / 32), (1 / 4), (5 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-87 / 64), (9 / 32), (21119064940726245677007 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1245 (h : ∀ c : ℂ, ‖c - (⟨(-85 / 64), (9 / 32), (21119064940726245677007 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((21119064940726245677007 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-43 / 32), (-21 / 16), (1 / 4), (5 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-85 / 64), (9 / 32), (21119064940726245677007 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1246 (h : ∀ c : ℂ, ‖c - (⟨(-43 / 32), (11 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((53427477812563075941785 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-11 / 8), (-21 / 16), (5 / 16), (3 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-43 / 32), (11 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1247 (h : IntegerParameterRepelling ⟨-1281250000000, 281250000000, 45078057304⟩) : (⟨(-21 / 16), (-5 / 4), (1 / 4), (5 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1248 (h : ∀ c : ℂ, ‖c - (⟨(-41 / 32), (11 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((53427477812563075941785 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-21 / 16), (-5 / 4), (5 / 16), (3 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-41 / 32), (11 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1249 (h : ∀ c : ℂ, ‖c - (⟨(-21 / 16), (7 / 16), (106854955625126151883569 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((106854955625126151883569 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-11 / 8), (-5 / 4), (3 / 8), (1 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-21 / 16), (7 / 16), (106854955625126151883569 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1250 (h : IntegerParameterRepelling ⟨-1218750000000, 31250000000, 45078057304⟩) : (⟨(-5 / 4), (-19 / 16), 0, (1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1251 (h : IntegerParameterRepelling ⟨-1234375000000, 78125000000, 22539028654⟩) : (⟨(-5 / 4), (-39 / 32), (1 / 16), (3 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1252 (h : IntegerParameterRepelling ⟨-1234375000000, 109375000000, 22539028654⟩) : (⟨(-5 / 4), (-39 / 32), (3 / 32), (1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1253 (h : IntegerParameterRepelling ⟨-1203125000000, 78125000000, 22539028654⟩) : (⟨(-39 / 32), (-19 / 16), (1 / 16), (3 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1254 (h : IntegerParameterRepelling ⟨-1203125000000, 109375000000, 22539028654⟩) : (⟨(-39 / 32), (-19 / 16), (3 / 32), (1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1255 (h : IntegerParameterRepelling ⟨-1156250000000, 31250000000, 45078057304⟩) : (⟨(-19 / 16), (-9 / 8), 0, (1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1256 (h : IntegerParameterRepelling ⟨-1171875000000, 78125000000, 22539028654⟩) : (⟨(-19 / 16), (-37 / 32), (1 / 16), (3 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1257 (h : IntegerParameterRepelling ⟨-1171875000000, 109375000000, 22539028654⟩) : (⟨(-19 / 16), (-37 / 32), (3 / 32), (1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1258 (h : IntegerParameterRepelling ⟨-1140625000000, 78125000000, 22539028654⟩) : (⟨(-37 / 32), (-9 / 8), (1 / 16), (3 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1259 (h : IntegerParameterRepelling ⟨-1140625000000, 109375000000, 22539028654⟩) : (⟨(-37 / 32), (-9 / 8), (3 / 32), (1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1260 (h : IntegerParameterRepelling ⟨-1242187500000, 132812500000, 11269514329⟩) : (⟨(-5 / 4), (-79 / 64), (1 / 8), (9 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1261 (h : IntegerParameterRepelling ⟨-1246093750000, 144531250000, 5634757166⟩) : (⟨(-5 / 4), (-159 / 128), (9 / 64), (19 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1262 (h : ∀ c : ℂ, ‖c - (⟨(-639 / 512), (39 / 256), (5279766235181561419253 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((5279766235181561419253 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-5 / 4), (-319 / 256), (19 / 128), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-639 / 512), (39 / 256), (5279766235181561419253 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1263 (h : ∀ c : ℂ, ‖c - (⟨(-637 / 512), (39 / 256), (5279766235181561419253 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((5279766235181561419253 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-319 / 256), (-159 / 128), (19 / 128), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-637 / 512), (39 / 256), (5279766235181561419253 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1264 (h : IntegerParameterRepelling ⟨-1238281250000, 144531250000, 5634757166⟩) : (⟨(-159 / 128), (-79 / 64), (9 / 64), (19 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1265 (h : ∀ c : ℂ, ‖c - (⟨(-635 / 512), (39 / 256), (5279766235181561419253 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((5279766235181561419253 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-159 / 128), (-317 / 256), (19 / 128), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-635 / 512), (39 / 256), (5279766235181561419253 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1266 (h : ∀ c : ℂ, ‖c - (⟨(-633 / 512), (77 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-317 / 256), (-79 / 64), (19 / 128), (39 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-633 / 512), (77 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1267 (h : ∀ c : ℂ, ‖c - (⟨(-633 / 512), (79 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-317 / 256), (-79 / 64), (39 / 256), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-633 / 512), (79 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1268 (h : IntegerParameterRepelling ⟨-1226562500000, 132812500000, 11269514329⟩) : (⟨(-79 / 64), (-39 / 32), (1 / 8), (9 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1269 (h : IntegerParameterRepelling ⟨-1230468750000, 144531250000, 5634757166⟩) : (⟨(-79 / 64), (-157 / 128), (9 / 64), (19 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1270 (h : ∀ c : ℂ, ‖c - (⟨(-631 / 512), (77 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-79 / 64), (-315 / 256), (19 / 128), (39 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-631 / 512), (77 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1271 (h : ∀ c : ℂ, ‖c - (⟨(-631 / 512), (79 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-79 / 64), (-315 / 256), (39 / 256), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-631 / 512), (79 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1272 (h : ∀ c : ℂ, ‖c - (⟨(-629 / 512), (77 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-315 / 256), (-157 / 128), (19 / 128), (39 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-629 / 512), (77 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1273 (h : ∀ c : ℂ, ‖c - (⟨(-629 / 512), (79 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-315 / 256), (-157 / 128), (39 / 256), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-629 / 512), (79 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1274 (h : IntegerParameterRepelling ⟨-1222656250000, 144531250000, 5634757166⟩) : (⟨(-157 / 128), (-39 / 32), (9 / 64), (19 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1275 (h : ∀ c : ℂ, ‖c - (⟨(-627 / 512), (77 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-157 / 128), (-313 / 256), (19 / 128), (39 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-627 / 512), (77 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1276 (h : ∀ c : ℂ, ‖c - (⟨(-627 / 512), (79 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-157 / 128), (-313 / 256), (39 / 256), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-627 / 512), (79 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1277 (h : ∀ c : ℂ, ‖c - (⟨(-625 / 512), (77 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-313 / 256), (-39 / 32), (19 / 128), (39 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-625 / 512), (77 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1278 (h : ∀ c : ℂ, ‖c - (⟨(-625 / 512), (79 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-313 / 256), (-39 / 32), (39 / 256), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-625 / 512), (79 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1279 (h : ∀ c : ℂ, ‖c - (⟨(-639 / 512), (81 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-5 / 4), (-319 / 256), (5 / 32), (41 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-639 / 512), (81 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

end Submission.Obl.characteristic_ray_cover_second_quadrant.GlobalParameterCover
