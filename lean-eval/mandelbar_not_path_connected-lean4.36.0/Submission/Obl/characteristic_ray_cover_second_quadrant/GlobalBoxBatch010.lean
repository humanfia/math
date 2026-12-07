import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_second_quadrant.GlobalBoxBatch009

open Complex Set Filter Topology Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar
open Submission.Obl.relative_characteristic_wake
open Submission.Obl.localized_attachment_neutral_data

namespace Submission.Obl.characteristic_ray_cover_second_quadrant.GlobalParameterCover

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalBox1280 (h : ∀ c : ℂ, ‖c - (⟨(-639 / 512), (83 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-5 / 4), (-319 / 256), (41 / 256), (21 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-639 / 512), (83 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1281 (h : ∀ c : ℂ, ‖c - (⟨(-637 / 512), (81 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-319 / 256), (-159 / 128), (5 / 32), (41 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-637 / 512), (81 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1282 (h : ∀ c : ℂ, ‖c - (⟨(-637 / 512), (83 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-319 / 256), (-159 / 128), (41 / 256), (21 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-637 / 512), (83 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1283 (h : IntegerParameterRepelling ⟨-1246093750000, 167968750000, 5634757166⟩) : (⟨(-5 / 4), (-159 / 128), (21 / 128), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1284 (h : ∀ c : ℂ, ‖c - (⟨(-635 / 512), (81 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-159 / 128), (-317 / 256), (5 / 32), (41 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-635 / 512), (81 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1285 (h : ∀ c : ℂ, ‖c - (⟨(-635 / 512), (83 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-159 / 128), (-317 / 256), (41 / 256), (21 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-635 / 512), (83 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1286 (h : ∀ c : ℂ, ‖c - (⟨(-633 / 512), (81 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-317 / 256), (-79 / 64), (5 / 32), (41 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-633 / 512), (81 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1287 (h : ∀ c : ℂ, ‖c - (⟨(-633 / 512), (83 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-317 / 256), (-79 / 64), (41 / 256), (21 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-633 / 512), (83 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1288 (h : IntegerParameterRepelling ⟨-1238281250000, 167968750000, 5634757166⟩) : (⟨(-159 / 128), (-79 / 64), (21 / 128), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1289 (h : IntegerParameterRepelling ⟨-1242187500000, 179687500000, 11269514329⟩) : (⟨(-5 / 4), (-79 / 64), (11 / 64), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1290 (h : ∀ c : ℂ, ‖c - (⟨(-631 / 512), (81 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-79 / 64), (-315 / 256), (5 / 32), (41 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-631 / 512), (81 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1291 (h : ∀ c : ℂ, ‖c - (⟨(-631 / 512), (83 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-79 / 64), (-315 / 256), (41 / 256), (21 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-631 / 512), (83 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1292 (h : ∀ c : ℂ, ‖c - (⟨(-629 / 512), (81 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-315 / 256), (-157 / 128), (5 / 32), (41 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-629 / 512), (81 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1293 (h : ∀ c : ℂ, ‖c - (⟨(-629 / 512), (83 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-315 / 256), (-157 / 128), (41 / 256), (21 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-629 / 512), (83 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1294 (h : IntegerParameterRepelling ⟨-1230468750000, 167968750000, 5634757166⟩) : (⟨(-79 / 64), (-157 / 128), (21 / 128), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1295 (h : ∀ c : ℂ, ‖c - (⟨(-627 / 512), (81 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-157 / 128), (-313 / 256), (5 / 32), (41 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-627 / 512), (81 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1296 (h : ∀ c : ℂ, ‖c - (⟨(-627 / 512), (83 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-157 / 128), (-313 / 256), (41 / 256), (21 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-627 / 512), (83 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1297 (h : ∀ c : ℂ, ‖c - (⟨(-625 / 512), (81 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-313 / 256), (-39 / 32), (5 / 32), (41 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-625 / 512), (81 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1298 (h : ∀ c : ℂ, ‖c - (⟨(-625 / 512), (83 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-313 / 256), (-39 / 32), (41 / 256), (21 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-625 / 512), (83 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1299 (h : IntegerParameterRepelling ⟨-1222656250000, 167968750000, 5634757166⟩) : (⟨(-157 / 128), (-39 / 32), (21 / 128), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1300 (h : IntegerParameterRepelling ⟨-1226562500000, 179687500000, 11269514329⟩) : (⟨(-79 / 64), (-39 / 32), (11 / 64), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1301 (h : IntegerParameterRepelling ⟨-1210937500000, 132812500000, 11269514329⟩) : (⟨(-39 / 32), (-77 / 64), (1 / 8), (9 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1302 (h : IntegerParameterRepelling ⟨-1214843750000, 144531250000, 5634757166⟩) : (⟨(-39 / 32), (-155 / 128), (9 / 64), (19 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1303 (h : ∀ c : ℂ, ‖c - (⟨(-623 / 512), (77 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-39 / 32), (-311 / 256), (19 / 128), (39 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-623 / 512), (77 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1304 (h : ∀ c : ℂ, ‖c - (⟨(-623 / 512), (79 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-39 / 32), (-311 / 256), (39 / 256), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-623 / 512), (79 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1305 (h : ∀ c : ℂ, ‖c - (⟨(-621 / 512), (77 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-311 / 256), (-155 / 128), (19 / 128), (39 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-621 / 512), (77 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1306 (h : ∀ c : ℂ, ‖c - (⟨(-621 / 512), (79 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-311 / 256), (-155 / 128), (39 / 256), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-621 / 512), (79 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1307 (h : IntegerParameterRepelling ⟨-1207031250000, 144531250000, 5634757166⟩) : (⟨(-155 / 128), (-77 / 64), (9 / 64), (19 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1308 (h : ∀ c : ℂ, ‖c - (⟨(-619 / 512), (77 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-155 / 128), (-309 / 256), (19 / 128), (39 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-619 / 512), (77 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1309 (h : ∀ c : ℂ, ‖c - (⟨(-619 / 512), (79 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-155 / 128), (-309 / 256), (39 / 256), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-619 / 512), (79 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1310 (h : ∀ c : ℂ, ‖c - (⟨(-617 / 512), (77 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-309 / 256), (-77 / 64), (19 / 128), (39 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-617 / 512), (77 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1311 (h : ∀ c : ℂ, ‖c - (⟨(-617 / 512), (79 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-309 / 256), (-77 / 64), (39 / 256), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-617 / 512), (79 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1312 (h : IntegerParameterRepelling ⟨-1195312500000, 132812500000, 11269514329⟩) : (⟨(-77 / 64), (-19 / 16), (1 / 8), (9 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1313 (h : IntegerParameterRepelling ⟨-1199218750000, 144531250000, 5634757166⟩) : (⟨(-77 / 64), (-153 / 128), (9 / 64), (19 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1314 (h : ∀ c : ℂ, ‖c - (⟨(-615 / 512), (77 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-77 / 64), (-307 / 256), (19 / 128), (39 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-615 / 512), (77 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1315 (h : ∀ c : ℂ, ‖c - (⟨(-1231 / 1024), (79 / 512), (2639883117590780709627 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((2639883117590780709627 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-77 / 64), (-615 / 512), (39 / 256), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1231 / 1024), (79 / 512), (2639883117590780709627 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1316 (h : ∀ c : ℂ, ‖c - (⟨(-1229 / 1024), (79 / 512), (2639883117590780709627 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((2639883117590780709627 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-615 / 512), (-307 / 256), (39 / 256), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1229 / 1024), (79 / 512), (2639883117590780709627 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1317 (h : IntegerParameterRepelling ⟨-1197265625000, 150390625000, 2817378585⟩) : (⟨(-307 / 256), (-153 / 128), (19 / 128), (39 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1318 (h : IntegerParameterRepelling ⟨-1197265625000, 154296875000, 2817378585⟩) : (⟨(-307 / 256), (-153 / 128), (39 / 256), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1319 (h : IntegerParameterRepelling ⟨-1191406250000, 144531250000, 5634757166⟩) : (⟨(-153 / 128), (-19 / 16), (9 / 64), (19 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1320 (h : IntegerParameterRepelling ⟨-1193359375000, 150390625000, 2817378585⟩) : (⟨(-153 / 128), (-305 / 256), (19 / 128), (39 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1321 (h : IntegerParameterRepelling ⟨-1193359375000, 154296875000, 2817378585⟩) : (⟨(-153 / 128), (-305 / 256), (39 / 256), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1322 (h : IntegerParameterRepelling ⟨-1189453125000, 150390625000, 2817378585⟩) : (⟨(-305 / 256), (-19 / 16), (19 / 128), (39 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1323 (h : IntegerParameterRepelling ⟨-1189453125000, 154296875000, 2817378585⟩) : (⟨(-305 / 256), (-19 / 16), (39 / 256), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1324 (h : ∀ c : ℂ, ‖c - (⟨(-623 / 512), (81 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-39 / 32), (-311 / 256), (5 / 32), (41 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-623 / 512), (81 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1325 (h : ∀ c : ℂ, ‖c - (⟨(-623 / 512), (83 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-39 / 32), (-311 / 256), (41 / 256), (21 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-623 / 512), (83 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1326 (h : ∀ c : ℂ, ‖c - (⟨(-621 / 512), (81 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-311 / 256), (-155 / 128), (5 / 32), (41 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-621 / 512), (81 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1327 (h : IntegerParameterRepelling ⟨-1212890625000, 162109375000, 2817378585⟩) : (⟨(-311 / 256), (-155 / 128), (41 / 256), (21 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1328 (h : IntegerParameterRepelling ⟨-1214843750000, 167968750000, 5634757166⟩) : (⟨(-39 / 32), (-155 / 128), (21 / 128), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1329 (h : ∀ c : ℂ, ‖c - (⟨(-1239 / 1024), (81 / 512), (2639883117590780709627 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((2639883117590780709627 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-155 / 128), (-619 / 512), (5 / 32), (41 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1239 / 1024), (81 / 512), (2639883117590780709627 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1330 (h : ∀ c : ℂ, ‖c - (⟨(-1237 / 1024), (81 / 512), (2639883117590780709627 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((2639883117590780709627 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-619 / 512), (-309 / 256), (5 / 32), (41 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1237 / 1024), (81 / 512), (2639883117590780709627 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1331 (h : IntegerParameterRepelling ⟨-1208984375000, 162109375000, 2817378585⟩) : (⟨(-155 / 128), (-309 / 256), (41 / 256), (21 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1332 (h : ∀ c : ℂ, ‖c - (⟨(-1235 / 1024), (81 / 512), (2639883117590780709627 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((2639883117590780709627 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-309 / 256), (-617 / 512), (5 / 32), (41 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1235 / 1024), (81 / 512), (2639883117590780709627 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1333 (h : ∀ c : ℂ, ‖c - (⟨(-1233 / 1024), (81 / 512), (2639883117590780709627 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((2639883117590780709627 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-617 / 512), (-77 / 64), (5 / 32), (41 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1233 / 1024), (81 / 512), (2639883117590780709627 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1334 (h : ∀ c : ℂ, ‖c - (⟨(-1235 / 1024), (83 / 512), (2639883117590780709627 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((2639883117590780709627 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-309 / 256), (-617 / 512), (41 / 256), (21 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1235 / 1024), (83 / 512), (2639883117590780709627 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1335 (h : ∀ c : ℂ, ‖c - (⟨(-1233 / 1024), (83 / 512), (2639883117590780709627 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((2639883117590780709627 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-617 / 512), (-77 / 64), (41 / 256), (21 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1233 / 1024), (83 / 512), (2639883117590780709627 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1336 (h : IntegerParameterRepelling ⟨-1207031250000, 167968750000, 5634757166⟩) : (⟨(-155 / 128), (-77 / 64), (21 / 128), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1337 (h : IntegerParameterRepelling ⟨-1214843750000, 175781250000, 5634757166⟩) : (⟨(-39 / 32), (-155 / 128), (11 / 64), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1338 (h : IntegerParameterRepelling ⟨-1214843750000, 183593750000, 5634757166⟩) : (⟨(-39 / 32), (-155 / 128), (23 / 128), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1339 (h : IntegerParameterRepelling ⟨-1207031250000, 175781250000, 5634757166⟩) : (⟨(-155 / 128), (-77 / 64), (11 / 64), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1340 (h : IntegerParameterRepelling ⟨-1207031250000, 183593750000, 5634757166⟩) : (⟨(-155 / 128), (-77 / 64), (23 / 128), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1341 (h : ∀ c : ℂ, ‖c - (⟨(-1231 / 1024), (81 / 512), (2639883117590780709627 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((2639883117590780709627 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-77 / 64), (-615 / 512), (5 / 32), (41 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1231 / 1024), (81 / 512), (2639883117590780709627 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1342 (h : ∀ c : ℂ, ‖c - (⟨(-1229 / 1024), (81 / 512), (2639883117590780709627 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((2639883117590780709627 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-615 / 512), (-307 / 256), (5 / 32), (41 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1229 / 1024), (81 / 512), (2639883117590780709627 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1343 (h : ∀ c : ℂ, ‖c - (⟨(-1231 / 1024), (165 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-77 / 64), (-615 / 512), (41 / 256), (83 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1231 / 1024), (165 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1344 (h : ∀ c : ℂ, ‖c - (⟨(-1231 / 1024), (167 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-77 / 64), (-615 / 512), (83 / 512), (21 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1231 / 1024), (167 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1345 (h : ∀ c : ℂ, ‖c - (⟨(-1229 / 1024), (165 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-615 / 512), (-307 / 256), (41 / 256), (83 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1229 / 1024), (165 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1346 (h : ∀ c : ℂ, ‖c - (⟨(-1229 / 1024), (167 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-615 / 512), (-307 / 256), (83 / 512), (21 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1229 / 1024), (167 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1347 (h : ∀ c : ℂ, ‖c - (⟨(-1227 / 1024), (161 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-307 / 256), (-613 / 512), (5 / 32), (81 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1227 / 1024), (161 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1348 (h : ∀ c : ℂ, ‖c - (⟨(-1227 / 1024), (163 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-307 / 256), (-613 / 512), (81 / 512), (41 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1227 / 1024), (163 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1349 (h : ∀ c : ℂ, ‖c - (⟨(-1225 / 1024), (161 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-613 / 512), (-153 / 128), (5 / 32), (81 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1225 / 1024), (161 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1350 (h : ∀ c : ℂ, ‖c - (⟨(-1225 / 1024), (163 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-613 / 512), (-153 / 128), (81 / 512), (41 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1225 / 1024), (163 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1351 (h : ∀ c : ℂ, ‖c - (⟨(-1227 / 1024), (165 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-307 / 256), (-613 / 512), (41 / 256), (83 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1227 / 1024), (165 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1352 (h : ∀ c : ℂ, ‖c - (⟨(-1227 / 1024), (167 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-307 / 256), (-613 / 512), (83 / 512), (21 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1227 / 1024), (167 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1353 (h : ∀ c : ℂ, ‖c - (⟨(-1225 / 1024), (165 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-613 / 512), (-153 / 128), (41 / 256), (83 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1225 / 1024), (165 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1354 (h : ∀ c : ℂ, ‖c - (⟨(-1225 / 1024), (167 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-613 / 512), (-153 / 128), (83 / 512), (21 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1225 / 1024), (167 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1355 (h : IntegerParameterRepelling ⟨-1201171875000, 166015625000, 2817378585⟩) : (⟨(-77 / 64), (-307 / 256), (21 / 128), (43 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1356 (h : IntegerParameterRepelling ⟨-1201171875000, 169921875000, 2817378585⟩) : (⟨(-77 / 64), (-307 / 256), (43 / 256), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1357 (h : IntegerParameterRepelling ⟨-1197265625000, 166015625000, 2817378585⟩) : (⟨(-307 / 256), (-153 / 128), (21 / 128), (43 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1358 (h : IntegerParameterRepelling ⟨-1197265625000, 169921875000, 2817378585⟩) : (⟨(-307 / 256), (-153 / 128), (43 / 256), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1359 (h : ∀ c : ℂ, ‖c - (⟨(-1223 / 1024), (161 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-153 / 128), (-611 / 512), (5 / 32), (81 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1223 / 1024), (161 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1360 (h : ∀ c : ℂ, ‖c - (⟨(-1223 / 1024), (163 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-153 / 128), (-611 / 512), (81 / 512), (41 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1223 / 1024), (163 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1361 (h : ∀ c : ℂ, ‖c - (⟨(-1221 / 1024), (161 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-611 / 512), (-305 / 256), (5 / 32), (81 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1221 / 1024), (161 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1362 (h : ∀ c : ℂ, ‖c - (⟨(-1221 / 1024), (163 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-611 / 512), (-305 / 256), (81 / 512), (41 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1221 / 1024), (163 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1363 (h : ∀ c : ℂ, ‖c - (⟨(-1223 / 1024), (165 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-153 / 128), (-611 / 512), (41 / 256), (83 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1223 / 1024), (165 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1364 (h : ∀ c : ℂ, ‖c - (⟨(-1223 / 1024), (167 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-153 / 128), (-611 / 512), (83 / 512), (21 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1223 / 1024), (167 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1365 (h : ∀ c : ℂ, ‖c - (⟨(-1221 / 1024), (165 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-611 / 512), (-305 / 256), (41 / 256), (83 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1221 / 1024), (165 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1366 (h : ∀ c : ℂ, ‖c - (⟨(-2443 / 2048), (167 / 1024), (659970779397695177407 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((659970779397695177407 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-611 / 512), (-1221 / 1024), (83 / 512), (21 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-2443 / 2048), (167 / 1024), (659970779397695177407 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1367 (h : ∀ c : ℂ, ‖c - (⟨(-2441 / 2048), (167 / 1024), (659970779397695177407 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((659970779397695177407 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-1221 / 1024), (-305 / 256), (83 / 512), (21 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-2441 / 2048), (167 / 1024), (659970779397695177407 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1368 (h : ∀ c : ℂ, ‖c - (⟨(-1219 / 1024), (161 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-305 / 256), (-609 / 512), (5 / 32), (81 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1219 / 1024), (161 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1369 (h : ∀ c : ℂ, ‖c - (⟨(-1219 / 1024), (163 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-305 / 256), (-609 / 512), (81 / 512), (41 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1219 / 1024), (163 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1370 (h : ∀ c : ℂ, ‖c - (⟨(-1217 / 1024), (161 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-609 / 512), (-19 / 16), (5 / 32), (81 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1217 / 1024), (161 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1371 (h : ∀ c : ℂ, ‖c - (⟨(-1217 / 1024), (163 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-609 / 512), (-19 / 16), (81 / 512), (41 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1217 / 1024), (163 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1372 (h : ∀ c : ℂ, ‖c - (⟨(-1219 / 1024), (165 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-305 / 256), (-609 / 512), (41 / 256), (83 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1219 / 1024), (165 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1373 (h : ∀ c : ℂ, ‖c - (⟨(-2439 / 2048), (167 / 1024), (659970779397695177407 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((659970779397695177407 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-305 / 256), (-1219 / 1024), (83 / 512), (21 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-2439 / 2048), (167 / 1024), (659970779397695177407 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1374 (h : ∀ c : ℂ, ‖c - (⟨(-2437 / 2048), (167 / 1024), (659970779397695177407 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((659970779397695177407 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-1219 / 1024), (-609 / 512), (83 / 512), (21 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-2437 / 2048), (167 / 1024), (659970779397695177407 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1375 (h : ∀ c : ℂ, ‖c - (⟨(-1217 / 1024), (165 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-609 / 512), (-19 / 16), (41 / 256), (83 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1217 / 1024), (165 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1376 (h : ∀ c : ℂ, ‖c - (⟨(-2435 / 2048), (167 / 1024), (659970779397695177407 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((659970779397695177407 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-609 / 512), (-1217 / 1024), (83 / 512), (21 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-2435 / 2048), (167 / 1024), (659970779397695177407 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1377 (h : ∀ c : ℂ, ‖c - (⟨(-2433 / 2048), (167 / 1024), (659970779397695177407 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((659970779397695177407 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-1217 / 1024), (-19 / 16), (83 / 512), (21 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-2433 / 2048), (167 / 1024), (659970779397695177407 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1378 (h : IntegerParameterRepelling ⟨-1194335937500, 165039062500, 1408689294⟩) : (⟨(-153 / 128), (-611 / 512), (21 / 128), (85 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1379 (h : IntegerParameterRepelling ⟨-1194335937500, 166992187500, 1408689294⟩) : (⟨(-153 / 128), (-611 / 512), (85 / 512), (43 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1380 (h : IntegerParameterRepelling ⟨-1192382812500, 165039062500, 1408689294⟩) : (⟨(-611 / 512), (-305 / 256), (21 / 128), (85 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1381 (h : IntegerParameterRepelling ⟨-1192382812500, 166992187500, 1408689294⟩) : (⟨(-611 / 512), (-305 / 256), (85 / 512), (43 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1382 (h : IntegerParameterRepelling ⟨-1193359375000, 169921875000, 2817378585⟩) : (⟨(-153 / 128), (-305 / 256), (43 / 256), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1383 (h : ∀ c : ℂ, ‖c - (⟨(-2439 / 2048), (337 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(-305 / 256), (-1219 / 1024), (21 / 128), (169 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-2439 / 2048), (337 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1384 (h : ∀ c : ℂ, ‖c - (⟨(-2439 / 2048), (339 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(-305 / 256), (-1219 / 1024), (169 / 1024), (85 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-2439 / 2048), (339 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1385 (h : ∀ c : ℂ, ‖c - (⟨(-2437 / 2048), (337 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(-1219 / 1024), (-609 / 512), (21 / 128), (169 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-2437 / 2048), (337 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1386 (h : ∀ c : ℂ, ‖c - (⟨(-2437 / 2048), (339 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(-1219 / 1024), (-609 / 512), (169 / 1024), (85 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-2437 / 2048), (339 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1387 (h : IntegerParameterRepelling ⟨-1190429687500, 166992187500, 1408689294⟩) : (⟨(-305 / 256), (-609 / 512), (85 / 512), (43 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1388 (h : ∀ c : ℂ, ‖c - (⟨(-2435 / 2048), (337 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(-609 / 512), (-1217 / 1024), (21 / 128), (169 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-2435 / 2048), (337 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1389 (h : ∀ c : ℂ, ‖c - (⟨(-2435 / 2048), (339 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(-609 / 512), (-1217 / 1024), (169 / 1024), (85 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-2435 / 2048), (339 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1390 (h : ∀ c : ℂ, ‖c - (⟨(-2433 / 2048), (337 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(-1217 / 1024), (-19 / 16), (21 / 128), (169 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-2433 / 2048), (337 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1391 (h : ∀ c : ℂ, ‖c - (⟨(-2433 / 2048), (339 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(-1217 / 1024), (-19 / 16), (169 / 1024), (85 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-2433 / 2048), (339 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1392 (h : IntegerParameterRepelling ⟨-1188964843750, 166503906250, 704344649⟩) : (⟨(-609 / 512), (-1217 / 1024), (85 / 512), (171 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1393 (h : IntegerParameterRepelling ⟨-1188964843750, 167480468750, 704344649⟩) : (⟨(-609 / 512), (-1217 / 1024), (171 / 1024), (43 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1394 (h : IntegerParameterRepelling ⟨-1187988281250, 166503906250, 704344649⟩) : (⟨(-1217 / 1024), (-19 / 16), (85 / 512), (171 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1395 (h : IntegerParameterRepelling ⟨-1187988281250, 167480468750, 704344649⟩) : (⟨(-1217 / 1024), (-19 / 16), (171 / 1024), (43 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1396 (h : IntegerParameterRepelling ⟨-1190429687500, 168945312500, 1408689294⟩) : (⟨(-305 / 256), (-609 / 512), (43 / 256), (87 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1397 (h : IntegerParameterRepelling ⟨-1190429687500, 170898437500, 1408689294⟩) : (⟨(-305 / 256), (-609 / 512), (87 / 512), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1398 (h : IntegerParameterRepelling ⟨-1188476562500, 168945312500, 1408689294⟩) : (⟨(-609 / 512), (-19 / 16), (43 / 256), (87 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1399 (h : IntegerParameterRepelling ⟨-1188476562500, 170898437500, 1408689294⟩) : (⟨(-609 / 512), (-19 / 16), (87 / 512), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1400 (h : IntegerParameterRepelling ⟨-1201171875000, 173828125000, 2817378585⟩) : (⟨(-77 / 64), (-307 / 256), (11 / 64), (45 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1401 (h : IntegerParameterRepelling ⟨-1201171875000, 177734375000, 2817378585⟩) : (⟨(-77 / 64), (-307 / 256), (45 / 256), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1402 (h : IntegerParameterRepelling ⟨-1197265625000, 173828125000, 2817378585⟩) : (⟨(-307 / 256), (-153 / 128), (11 / 64), (45 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1403 (h : IntegerParameterRepelling ⟨-1197265625000, 177734375000, 2817378585⟩) : (⟨(-307 / 256), (-153 / 128), (45 / 256), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1404 (h : IntegerParameterRepelling ⟨-1199218750000, 183593750000, 5634757166⟩) : (⟨(-77 / 64), (-153 / 128), (23 / 128), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1405 (h : IntegerParameterRepelling ⟨-1193359375000, 173828125000, 2817378585⟩) : (⟨(-153 / 128), (-305 / 256), (11 / 64), (45 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1406 (h : IntegerParameterRepelling ⟨-1193359375000, 177734375000, 2817378585⟩) : (⟨(-153 / 128), (-305 / 256), (45 / 256), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1407 (h : IntegerParameterRepelling ⟨-1190429687500, 172851562500, 1408689294⟩) : (⟨(-305 / 256), (-609 / 512), (11 / 64), (89 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

end Submission.Obl.characteristic_ray_cover_second_quadrant.GlobalParameterCover
