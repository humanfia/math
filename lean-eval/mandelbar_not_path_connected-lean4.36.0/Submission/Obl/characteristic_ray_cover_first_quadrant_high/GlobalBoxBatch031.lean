import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalParameterCover

open Submission.Obl.relative_characteristic_wake Submission.Obl.localized_attachment_neutral_data
open Complex Set Filter Topology Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalParameterCover

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalBox3974 (h : ∀ c : ℂ, ‖c - (⟨(1 / 16), (17 / 16), (106854955625126151883569 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((106854955625126151883569 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨0, (1 / 8), 1, (9 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1 / 16), (17 / 16), (106854955625126151883569 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3975 (h : ∀ c : ℂ, ‖c - (⟨(1 / 16), (19 / 16), (106854955625126151883569 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((106854955625126151883569 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨0, (1 / 8), (9 / 8), (5 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1 / 16), (19 / 16), (106854955625126151883569 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3976 (h : ∀ c : ℂ, ‖c - (⟨(5 / 32), (33 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((53427477812563075941785 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1 / 8), (3 / 16), 1, (17 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(5 / 32), (33 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3977 (h : ∀ c : ℂ, ‖c - (⟨(5 / 32), (35 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((53427477812563075941785 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1 / 8), (3 / 16), (17 / 16), (9 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(5 / 32), (35 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3978 (h : IntegerParameterRepelling ⟨218750000000, 1031250000000, 45078057304⟩) : (⟨(3 / 16), (1 / 4), 1, (17 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3979 (h : ∀ c : ℂ, ‖c - (⟨(7 / 32), (35 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((53427477812563075941785 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(3 / 16), (1 / 4), (17 / 16), (9 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7 / 32), (35 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3980 (h : ∀ c : ℂ, ‖c - (⟨(3 / 16), (19 / 16), (106854955625126151883569 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((106854955625126151883569 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1 / 8), (1 / 4), (9 / 8), (5 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(3 / 16), (19 / 16), (106854955625126151883569 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3981 (h : ∀ c : ℂ, ‖c - (⟨(1 / 16), (11 / 8), (168952519525809965416053 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((168952519525809965416053 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨0, (1 / 8), (5 / 4), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1 / 16), (11 / 8), (168952519525809965416053 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3982 (h : ∀ c : ℂ, ‖c - (⟨(3 / 16), (11 / 8), (168952519525809965416053 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((168952519525809965416053 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1 / 8), (1 / 4), (5 / 4), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(3 / 16), (11 / 8), (168952519525809965416053 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3983 (h : IntegerParameterRepelling ⟨281250000000, 1031250000000, 45078057304⟩) : (⟨(1 / 4), (5 / 16), 1, (17 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3984 (h : IntegerParameterRepelling ⟨281250000000, 1093750000000, 45078057304⟩) : (⟨(1 / 4), (5 / 16), (17 / 16), (9 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3985 (h : IntegerParameterRepelling ⟨328125000000, 1015625000000, 22539028654⟩) : (⟨(5 / 16), (11 / 32), 1, (33 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3986 (h : IntegerParameterRepelling ⟨328125000000, 1046875000000, 22539028654⟩) : (⟨(5 / 16), (11 / 32), (33 / 32), (17 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3987 (h : IntegerParameterRepelling ⟨359375000000, 1015625000000, 22539028654⟩) : (⟨(11 / 32), (3 / 8), 1, (33 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3988 (h : IntegerParameterRepelling ⟨359375000000, 1046875000000, 22539028654⟩) : (⟨(11 / 32), (3 / 8), (33 / 32), (17 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3989 (h : IntegerParameterRepelling ⟨343750000000, 1093750000000, 45078057304⟩) : (⟨(5 / 16), (3 / 8), (17 / 16), (9 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3990 (h : ∀ c : ℂ, ‖c - (⟨(9 / 32), (37 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((53427477812563075941785 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1 / 4), (5 / 16), (9 / 8), (19 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(9 / 32), (37 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3991 (h : ∀ c : ℂ, ‖c - (⟨(9 / 32), (39 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((53427477812563075941785 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1 / 4), (5 / 16), (19 / 16), (5 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(9 / 32), (39 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3992 (h : IntegerParameterRepelling ⟨343750000000, 1156250000000, 45078057304⟩) : (⟨(5 / 16), (3 / 8), (9 / 8), (19 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3993 (h : ∀ c : ℂ, ‖c - (⟨(11 / 32), (39 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((53427477812563075941785 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(5 / 16), (3 / 8), (19 / 16), (5 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(11 / 32), (39 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3994 (h : IntegerParameterRepelling ⟨390625000000, 1015625000000, 22539028654⟩) : (⟨(3 / 8), (13 / 32), 1, (33 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3995 (h : IntegerParameterRepelling ⟨390625000000, 1046875000000, 22539028654⟩) : (⟨(3 / 8), (13 / 32), (33 / 32), (17 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3996 (h : IntegerParameterRepelling ⟨421875000000, 1015625000000, 22539028654⟩) : (⟨(13 / 32), (7 / 16), 1, (33 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3997 (h : IntegerParameterRepelling ⟨421875000000, 1046875000000, 22539028654⟩) : (⟨(13 / 32), (7 / 16), (33 / 32), (17 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3998 (h : IntegerParameterRepelling ⟨390625000000, 1078125000000, 22539028654⟩) : (⟨(3 / 8), (13 / 32), (17 / 16), (35 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3999 (h : IntegerParameterRepelling ⟨390625000000, 1109375000000, 22539028654⟩) : (⟨(3 / 8), (13 / 32), (35 / 32), (9 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4000 (h : IntegerParameterRepelling ⟨421875000000, 1078125000000, 22539028654⟩) : (⟨(13 / 32), (7 / 16), (17 / 16), (35 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4001 (h : IntegerParameterRepelling ⟨414062500000, 1101562500000, 11269514329⟩) : (⟨(13 / 32), (27 / 64), (35 / 32), (71 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4002 (h : IntegerParameterRepelling ⟨414062500000, 1117187500000, 11269514329⟩) : (⟨(13 / 32), (27 / 64), (71 / 64), (9 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4003 (h : IntegerParameterRepelling ⟨429687500000, 1101562500000, 11269514329⟩) : (⟨(27 / 64), (7 / 16), (35 / 32), (71 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4004 (h : IntegerParameterRepelling ⟨429687500000, 1117187500000, 11269514329⟩) : (⟨(27 / 64), (7 / 16), (71 / 64), (9 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4005 (h : IntegerParameterRepelling ⟨453125000000, 1015625000000, 22539028654⟩) : (⟨(7 / 16), (15 / 32), 1, (33 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4006 (h : IntegerParameterRepelling ⟨453125000000, 1046875000000, 22539028654⟩) : (⟨(7 / 16), (15 / 32), (33 / 32), (17 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4007 (h : IntegerParameterRepelling ⟨484375000000, 1015625000000, 22539028654⟩) : (⟨(15 / 32), (1 / 2), 1, (33 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4008 (h : IntegerParameterRepelling ⟨484375000000, 1046875000000, 22539028654⟩) : (⟨(15 / 32), (1 / 2), (33 / 32), (17 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4009 (h : IntegerParameterRepelling ⟨453125000000, 1078125000000, 22539028654⟩) : (⟨(7 / 16), (15 / 32), (17 / 16), (35 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4010 (h : IntegerParameterRepelling ⟨445312500000, 1101562500000, 11269514329⟩) : (⟨(7 / 16), (29 / 64), (35 / 32), (71 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4011 (h : IntegerParameterRepelling ⟨445312500000, 1117187500000, 11269514329⟩) : (⟨(7 / 16), (29 / 64), (71 / 64), (9 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4012 (h : IntegerParameterRepelling ⟨460937500000, 1101562500000, 11269514329⟩) : (⟨(29 / 64), (15 / 32), (35 / 32), (71 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4013 (h : IntegerParameterRepelling ⟨460937500000, 1117187500000, 11269514329⟩) : (⟨(29 / 64), (15 / 32), (71 / 64), (9 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4014 (h : IntegerParameterRepelling ⟨484375000000, 1078125000000, 22539028654⟩) : (⟨(15 / 32), (1 / 2), (17 / 16), (35 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4015 (h : IntegerParameterRepelling ⟨484375000000, 1109375000000, 22539028654⟩) : (⟨(15 / 32), (1 / 2), (35 / 32), (9 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4016 (h : IntegerParameterRepelling ⟨390625000000, 1140625000000, 22539028654⟩) : (⟨(3 / 8), (13 / 32), (9 / 8), (37 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4017 (h : IntegerParameterRepelling ⟨390625000000, 1171875000000, 22539028654⟩) : (⟨(3 / 8), (13 / 32), (37 / 32), (19 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4018 (h : IntegerParameterRepelling ⟨414062500000, 1132812500000, 11269514329⟩) : (⟨(13 / 32), (27 / 64), (9 / 8), (73 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4019 (h : IntegerParameterRepelling ⟨414062500000, 1148437500000, 11269514329⟩) : (⟨(13 / 32), (27 / 64), (73 / 64), (37 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4020 (h : IntegerParameterRepelling ⟨425781250000, 1128906250000, 5634757166⟩) : (⟨(27 / 64), (55 / 128), (9 / 8), (145 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4021 (h : IntegerParameterRepelling ⟨425781250000, 1136718750000, 5634757166⟩) : (⟨(27 / 64), (55 / 128), (145 / 128), (73 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4022 (h : IntegerParameterRepelling ⟨433593750000, 1128906250000, 5634757166⟩) : (⟨(55 / 128), (7 / 16), (9 / 8), (145 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4023 (h : IntegerParameterRepelling ⟨433593750000, 1136718750000, 5634757166⟩) : (⟨(55 / 128), (7 / 16), (145 / 128), (73 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4024 (h : IntegerParameterRepelling ⟨429687500000, 1148437500000, 11269514329⟩) : (⟨(27 / 64), (7 / 16), (73 / 64), (37 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4025 (h : IntegerParameterRepelling ⟨421875000000, 1171875000000, 22539028654⟩) : (⟨(13 / 32), (7 / 16), (37 / 32), (19 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4026 (h : ∀ c : ℂ, ‖c - (⟨(25 / 64), (77 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(3 / 8), (13 / 32), (19 / 16), (39 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(25 / 64), (77 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4027 (h : ∀ c : ℂ, ‖c - (⟨(25 / 64), (79 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(3 / 8), (13 / 32), (39 / 32), (5 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(25 / 64), (79 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4028 (h : IntegerParameterRepelling ⟨421875000000, 1203125000000, 22539028654⟩) : (⟨(13 / 32), (7 / 16), (19 / 16), (39 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4029 (h : IntegerParameterRepelling ⟨421875000000, 1234375000000, 22539028654⟩) : (⟨(13 / 32), (7 / 16), (39 / 32), (5 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4030 (h : IntegerParameterRepelling ⟨441406250000, 1128906250000, 5634757166⟩) : (⟨(7 / 16), (57 / 128), (9 / 8), (145 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4031 (h : IntegerParameterRepelling ⟨441406250000, 1136718750000, 5634757166⟩) : (⟨(7 / 16), (57 / 128), (145 / 128), (73 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4032 (h : IntegerParameterRepelling ⟨449218750000, 1128906250000, 5634757166⟩) : (⟨(57 / 128), (29 / 64), (9 / 8), (145 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4033 (h : IntegerParameterRepelling ⟨447265625000, 1134765625000, 2817378585⟩) : (⟨(57 / 128), (115 / 256), (145 / 128), (291 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4034 (h : IntegerParameterRepelling ⟨447265625000, 1138671875000, 2817378585⟩) : (⟨(57 / 128), (115 / 256), (291 / 256), (73 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4035 (h : IntegerParameterRepelling ⟨451171875000, 1134765625000, 2817378585⟩) : (⟨(115 / 256), (29 / 64), (145 / 128), (291 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4036 (h : IntegerParameterRepelling ⟨451171875000, 1138671875000, 2817378585⟩) : (⟨(115 / 256), (29 / 64), (291 / 256), (73 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4037 (h : IntegerParameterRepelling ⟨439453125000, 1142578125000, 2817378585⟩) : (⟨(7 / 16), (113 / 256), (73 / 64), (293 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4038 (h : IntegerParameterRepelling ⟨439453125000, 1146484375000, 2817378585⟩) : (⟨(7 / 16), (113 / 256), (293 / 256), (147 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4039 (h : IntegerParameterRepelling ⟨443359375000, 1142578125000, 2817378585⟩) : (⟨(113 / 256), (57 / 128), (73 / 64), (293 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4040 (h : IntegerParameterRepelling ⟨443359375000, 1146484375000, 2817378585⟩) : (⟨(113 / 256), (57 / 128), (293 / 256), (147 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4041 (h : IntegerParameterRepelling ⟨441406250000, 1152343750000, 5634757166⟩) : (⟨(7 / 16), (57 / 128), (147 / 128), (37 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4042 (h : IntegerParameterRepelling ⟨447265625000, 1142578125000, 2817378585⟩) : (⟨(57 / 128), (115 / 256), (73 / 64), (293 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4043 (h : IntegerParameterRepelling ⟨446289062500, 1145507812500, 1408689294⟩) : (⟨(57 / 128), (229 / 512), (293 / 256), (587 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4044 (h : IntegerParameterRepelling ⟨446289062500, 1147460937500, 1408689294⟩) : (⟨(57 / 128), (229 / 512), (587 / 512), (147 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4045 (h : IntegerParameterRepelling ⟨448242187500, 1145507812500, 1408689294⟩) : (⟨(229 / 512), (115 / 256), (293 / 256), (587 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4046 (h : IntegerParameterRepelling ⟨448242187500, 1147460937500, 1408689294⟩) : (⟨(229 / 512), (115 / 256), (587 / 512), (147 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4047 (h : IntegerParameterRepelling ⟨451171875000, 1142578125000, 2817378585⟩) : (⟨(115 / 256), (29 / 64), (73 / 64), (293 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4048 (h : IntegerParameterRepelling ⟨450195312500, 1145507812500, 1408689294⟩) : (⟨(115 / 256), (231 / 512), (293 / 256), (587 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4049 (h : IntegerParameterRepelling ⟨449707031250, 1146972656250, 704344649⟩) : (⟨(115 / 256), (461 / 1024), (587 / 512), (1175 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4050 (h : IntegerParameterRepelling ⟨449707031250, 1147949218750, 704344649⟩) : (⟨(115 / 256), (461 / 1024), (1175 / 1024), (147 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4051 (h : IntegerParameterRepelling ⟨450683593750, 1146972656250, 704344649⟩) : (⟨(461 / 1024), (231 / 512), (587 / 512), (1175 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4052 (h : IntegerParameterRepelling ⟨450683593750, 1147949218750, 704344649⟩) : (⟨(461 / 1024), (231 / 512), (1175 / 1024), (147 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4053 (h : IntegerParameterRepelling ⟨452148437500, 1145507812500, 1408689294⟩) : (⟨(231 / 512), (29 / 64), (293 / 256), (587 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4054 (h : IntegerParameterRepelling ⟨451660156250, 1146972656250, 704344649⟩) : (⟨(231 / 512), (463 / 1024), (587 / 512), (1175 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4055 (h : IntegerParameterRepelling ⟨451660156250, 1147949218750, 704344649⟩) : (⟨(231 / 512), (463 / 1024), (1175 / 1024), (147 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4056 (h : IntegerParameterRepelling ⟨452636718750, 1146972656250, 704344649⟩) : (⟨(463 / 1024), (29 / 64), (587 / 512), (1175 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4057 (h : IntegerParameterRepelling ⟨452636718750, 1147949218750, 704344649⟩) : (⟨(463 / 1024), (29 / 64), (1175 / 1024), (147 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4058 (h : IntegerParameterRepelling ⟨447265625000, 1150390625000, 2817378585⟩) : (⟨(57 / 128), (115 / 256), (147 / 128), (295 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4059 (h : IntegerParameterRepelling ⟨447265625000, 1154296875000, 2817378585⟩) : (⟨(57 / 128), (115 / 256), (295 / 256), (37 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4060 (h : IntegerParameterRepelling ⟨449707031250, 1148925781250, 704344649⟩) : (⟨(115 / 256), (461 / 1024), (147 / 128), (1177 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4061 (h : IntegerParameterRepelling ⟨449707031250, 1149902343750, 704344649⟩) : (⟨(115 / 256), (461 / 1024), (1177 / 1024), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4062 (h : IntegerParameterRepelling ⟨450683593750, 1148925781250, 704344649⟩) : (⟨(461 / 1024), (231 / 512), (147 / 128), (1177 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4063 (h : IntegerParameterRepelling ⟨450683593750, 1149902343750, 704344649⟩) : (⟨(461 / 1024), (231 / 512), (1177 / 1024), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4064 (h : IntegerParameterRepelling ⟨450195312500, 1151367187500, 1408689294⟩) : (⟨(115 / 256), (231 / 512), (589 / 512), (295 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4065 (h : IntegerParameterRepelling ⟨451416015625, 1148681640625, 352172326⟩) : (⟨(231 / 512), (925 / 2048), (147 / 128), (2353 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4066 (h : IntegerParameterRepelling ⟨451416015625, 1149169921875, 352172326⟩) : (⟨(231 / 512), (925 / 2048), (2353 / 2048), (1177 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4067 (h : IntegerParameterRepelling ⟨451904296875, 1148681640625, 352172326⟩) : (⟨(925 / 2048), (463 / 1024), (147 / 128), (2353 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4068 (h : IntegerParameterRepelling ⟨451904296875, 1149169921875, 352172326⟩) : (⟨(925 / 2048), (463 / 1024), (2353 / 2048), (1177 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4069 (h : IntegerParameterRepelling ⟨451416015625, 1149658203125, 352172326⟩) : (⟨(231 / 512), (925 / 2048), (1177 / 1024), (2355 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4070 (h : IntegerParameterRepelling ⟨451416015625, 1150146484375, 352172326⟩) : (⟨(231 / 512), (925 / 2048), (2355 / 2048), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4071 (h : IntegerParameterRepelling ⟨451904296875, 1149658203125, 352172326⟩) : (⟨(925 / 2048), (463 / 1024), (1177 / 1024), (2355 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4072 (h : IntegerParameterRepelling ⟨451904296875, 1150146484375, 352172326⟩) : (⟨(925 / 2048), (463 / 1024), (2355 / 2048), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4073 (h : IntegerParameterRepelling ⟨452392578125, 1148681640625, 352172326⟩) : (⟨(463 / 1024), (927 / 2048), (147 / 128), (2353 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4074 (h : IntegerParameterRepelling ⟨452392578125, 1149169921875, 352172326⟩) : (⟨(463 / 1024), (927 / 2048), (2353 / 2048), (1177 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4075 (h : IntegerParameterRepelling ⟨452880859375, 1148681640625, 352172326⟩) : (⟨(927 / 2048), (29 / 64), (147 / 128), (2353 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4076 (h : IntegerParameterRepelling ⟨452880859375, 1149169921875, 352172326⟩) : (⟨(927 / 2048), (29 / 64), (2353 / 2048), (1177 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4077 (h : IntegerParameterRepelling ⟨452270507812, 1149536132812, 176086165⟩) : (⟨(463 / 1024), (1853 / 4096), (1177 / 1024), (4709 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4078 (h : IntegerParameterRepelling ⟨452270507812, 1149780273438, 176086165⟩) : (⟨(463 / 1024), (1853 / 4096), (4709 / 4096), (2355 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4079 (h : IntegerParameterRepelling ⟨452514648438, 1149536132812, 176086165⟩) : (⟨(1853 / 4096), (927 / 2048), (1177 / 1024), (4709 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4080 (h : IntegerParameterRepelling ⟨452514648438, 1149780273438, 176086165⟩) : (⟨(1853 / 4096), (927 / 2048), (4709 / 4096), (2355 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4081 (h : IntegerParameterRepelling ⟨452270507812, 1150024414062, 176086165⟩) : (⟨(463 / 1024), (1853 / 4096), (2355 / 2048), (4711 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4082 (h : IntegerParameterRepelling ⟨452270507812, 1150268554688, 176086165⟩) : (⟨(463 / 1024), (1853 / 4096), (4711 / 4096), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4083 (h : IntegerParameterRepelling ⟨452514648438, 1150024414062, 176086165⟩) : (⟨(1853 / 4096), (927 / 2048), (2355 / 2048), (4711 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4084 (h : IntegerParameterRepelling ⟨452514648438, 1150268554688, 176086165⟩) : (⟨(1853 / 4096), (927 / 2048), (4711 / 4096), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4085 (h : IntegerParameterRepelling ⟨452758789062, 1149536132812, 176086165⟩) : (⟨(927 / 2048), (1855 / 4096), (1177 / 1024), (4709 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4086 (h : IntegerParameterRepelling ⟨452758789062, 1149780273438, 176086165⟩) : (⟨(927 / 2048), (1855 / 4096), (4709 / 4096), (2355 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4087 (h : IntegerParameterRepelling ⟨453002929688, 1149536132812, 176086165⟩) : (⟨(1855 / 4096), (29 / 64), (1177 / 1024), (4709 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4088 (h : IntegerParameterRepelling ⟨452941894531, 1149719238281, 88043084⟩) : (⟨(1855 / 4096), (3711 / 8192), (4709 / 4096), (9419 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4089 (h : IntegerParameterRepelling ⟨452941894531, 1149841308594, 88043084⟩) : (⟨(1855 / 4096), (3711 / 8192), (9419 / 8192), (2355 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4090 (h : IntegerParameterRepelling ⟨453063964844, 1149719238281, 88043084⟩) : (⟨(3711 / 8192), (29 / 64), (4709 / 4096), (9419 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4091 (h : IntegerParameterRepelling ⟨453063964844, 1149841308594, 88043084⟩) : (⟨(3711 / 8192), (29 / 64), (9419 / 8192), (2355 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4092 (h : IntegerParameterRepelling ⟨452697753906, 1149963378906, 88043084⟩) : (⟨(927 / 2048), (3709 / 8192), (2355 / 2048), (9421 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4093 (h : IntegerParameterRepelling ⟨452697753906, 1150085449219, 88043084⟩) : (⟨(927 / 2048), (3709 / 8192), (9421 / 8192), (4711 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4094 (h : IntegerParameterRepelling ⟨452819824219, 1149963378906, 88043084⟩) : (⟨(3709 / 8192), (1855 / 4096), (2355 / 2048), (9421 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4095 (h : IntegerParameterRepelling ⟨452789306641, 1150054931641, 44021544⟩) : (⟨(3709 / 8192), (7419 / 16384), (9421 / 8192), (18843 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

end Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalParameterCover
