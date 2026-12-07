import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_second_quadrant.GlobalBoxBatch011

open Complex Set Filter Topology Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar
open Submission.Obl.relative_characteristic_wake
open Submission.Obl.localized_attachment_neutral_data

namespace Submission.Obl.characteristic_ray_cover_second_quadrant.GlobalParameterCover

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalBox1536 : (⟨(-1211 / 1024), (-2421 / 2048), (351 / 2048), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.target (by decide +kernel)

theorem globalBox1537 : (⟨(-2421 / 2048), (-605 / 512), (175 / 1024), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.target (by decide +kernel)

theorem globalBox1538 (h : ∀ c : ℂ, ‖c - (⟨(-4839 / 4096), (689 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-605 / 512), (-2419 / 2048), (43 / 256), (345 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4839 / 4096), (689 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1539 (h : ∀ c : ℂ, ‖c - (⟨(-4839 / 4096), (691 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-605 / 512), (-2419 / 2048), (345 / 2048), (173 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4839 / 4096), (691 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1540 (h : ∀ c : ℂ, ‖c - (⟨(-4837 / 4096), (689 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-2419 / 2048), (-1209 / 1024), (43 / 256), (345 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4837 / 4096), (689 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1541 (h : ∀ c : ℂ, ‖c - (⟨(-4837 / 4096), (691 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-2419 / 2048), (-1209 / 1024), (345 / 2048), (173 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4837 / 4096), (691 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1542 (h : ∀ c : ℂ, ‖c - (⟨(-4839 / 4096), (693 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-605 / 512), (-2419 / 2048), (173 / 1024), (347 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4839 / 4096), (693 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1543 (h : ∀ c : ℂ, ‖c - (⟨(-9679 / 8192), (695 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-605 / 512), (-4839 / 4096), (347 / 2048), (87 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-9679 / 8192), (695 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1544 (h : ∀ c : ℂ, ‖c - (⟨(-9677 / 8192), (695 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-4839 / 4096), (-2419 / 2048), (347 / 2048), (87 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-9677 / 8192), (695 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1545 (h : ∀ c : ℂ, ‖c - (⟨(-4837 / 4096), (693 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-2419 / 2048), (-1209 / 1024), (173 / 1024), (347 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4837 / 4096), (693 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1546 (h : ∀ c : ℂ, ‖c - (⟨(-9675 / 8192), (695 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-2419 / 2048), (-4837 / 4096), (347 / 2048), (87 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-9675 / 8192), (695 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1547 (h : ∀ c : ℂ, ‖c - (⟨(-9673 / 8192), (695 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-4837 / 4096), (-1209 / 1024), (347 / 2048), (87 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-9673 / 8192), (695 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1548 (h : IntegerParameterRepelling ⟨-1180175781250, 168457031250, 704344649⟩) : (⟨(-1209 / 1024), (-151 / 128), (43 / 256), (173 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1549 (h : ∀ c : ℂ, ‖c - (⟨(-4835 / 4096), (693 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-1209 / 1024), (-2417 / 2048), (173 / 1024), (347 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4835 / 4096), (693 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1550 (h : IntegerParameterRepelling ⟨-1180419921875, 169677734375, 352172326⟩) : (⟨(-1209 / 1024), (-2417 / 2048), (347 / 2048), (87 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1551 (h : ∀ c : ℂ, ‖c - (⟨(-4833 / 4096), (693 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-2417 / 2048), (-151 / 128), (173 / 1024), (347 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4833 / 4096), (693 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1552 (h : IntegerParameterRepelling ⟨-1179931640625, 169677734375, 352172326⟩) : (⟨(-2417 / 2048), (-151 / 128), (347 / 2048), (87 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1553 (h : ∀ c : ℂ, ‖c - (⟨(-9679 / 8192), (697 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-605 / 512), (-4839 / 4096), (87 / 512), (349 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-9679 / 8192), (697 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1554 (h : ∀ c : ℂ, ‖c - (⟨(-9677 / 8192), (697 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-4839 / 4096), (-2419 / 2048), (87 / 512), (349 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-9677 / 8192), (697 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1555 : (⟨(-605 / 512), (-2419 / 2048), (349 / 2048), (175 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.target (by decide +kernel)

theorem globalBox1556 (h : ∀ c : ℂ, ‖c - (⟨(-9675 / 8192), (697 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-2419 / 2048), (-4837 / 4096), (87 / 512), (349 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-9675 / 8192), (697 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1557 : (⟨(-4837 / 4096), (-1209 / 1024), (87 / 512), (349 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.target (by decide +kernel)

theorem globalBox1558 : (⟨(-2419 / 2048), (-1209 / 1024), (349 / 2048), (175 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.target (by decide +kernel)

theorem globalBox1559 : (⟨(-605 / 512), (-1209 / 1024), (175 / 1024), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.target (by decide +kernel)

theorem globalBox1560 : (⟨(-1209 / 1024), (-151 / 128), (87 / 512), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.target (by decide +kernel)

theorem globalBox1561 (h : IntegerParameterRepelling ⟨-1177734375000, 158203125000, 2817378585⟩) : (⟨(-151 / 128), (-301 / 256), (5 / 32), (41 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1562 (h : IntegerParameterRepelling ⟨-1177734375000, 162109375000, 2817378585⟩) : (⟨(-151 / 128), (-301 / 256), (41 / 256), (21 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1563 (h : IntegerParameterRepelling ⟨-1173828125000, 158203125000, 2817378585⟩) : (⟨(-301 / 256), (-75 / 64), (5 / 32), (41 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1564 (h : IntegerParameterRepelling ⟨-1173828125000, 162109375000, 2817378585⟩) : (⟨(-301 / 256), (-75 / 64), (41 / 256), (21 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1565 (h : IntegerParameterRepelling ⟨-1178710937500, 165039062500, 1408689294⟩) : (⟨(-151 / 128), (-603 / 512), (21 / 128), (85 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1566 (h : IntegerParameterRepelling ⟨-1178710937500, 166992187500, 1408689294⟩) : (⟨(-151 / 128), (-603 / 512), (85 / 512), (43 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1567 (h : IntegerParameterRepelling ⟨-1176757812500, 165039062500, 1408689294⟩) : (⟨(-603 / 512), (-301 / 256), (21 / 128), (85 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1568 (h : IntegerParameterRepelling ⟨-1176757812500, 166992187500, 1408689294⟩) : (⟨(-603 / 512), (-301 / 256), (85 / 512), (43 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1569 (h : IntegerParameterRepelling ⟨-1179199218750, 168457031250, 704344649⟩) : (⟨(-151 / 128), (-1207 / 1024), (43 / 256), (173 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1570 (h : IntegerParameterRepelling ⟨-1179199218750, 169433593750, 704344649⟩) : (⟨(-151 / 128), (-1207 / 1024), (173 / 1024), (87 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1571 (h : IntegerParameterRepelling ⟨-1178222656250, 168457031250, 704344649⟩) : (⟨(-1207 / 1024), (-603 / 512), (43 / 256), (173 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1572 (h : IntegerParameterRepelling ⟨-1178222656250, 169433593750, 704344649⟩) : (⟨(-1207 / 1024), (-603 / 512), (173 / 1024), (87 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1573 : (⟨(-151 / 128), (-603 / 512), (87 / 512), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.target (by decide +kernel)

theorem globalBox1574 (h : IntegerParameterRepelling ⟨-1176757812500, 168945312500, 1408689294⟩) : (⟨(-603 / 512), (-301 / 256), (43 / 256), (87 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1575 : (⟨(-603 / 512), (-301 / 256), (87 / 512), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.target (by decide +kernel)

theorem globalBox1576 (h : IntegerParameterRepelling ⟨-1173828125000, 166015625000, 2817378585⟩) : (⟨(-301 / 256), (-75 / 64), (21 / 128), (43 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1577 (h : IntegerParameterRepelling ⟨-1174804687500, 168945312500, 1408689294⟩) : (⟨(-301 / 256), (-601 / 512), (43 / 256), (87 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1578 : (⟨(-301 / 256), (-601 / 512), (87 / 512), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.target (by decide +kernel)

theorem globalBox1579 (h : IntegerParameterRepelling ⟨-1172851562500, 168945312500, 1408689294⟩) : (⟨(-601 / 512), (-75 / 64), (43 / 256), (87 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1580 (h : IntegerParameterRepelling ⟨-1172851562500, 170898437500, 1408689294⟩) : (⟨(-601 / 512), (-75 / 64), (87 / 512), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1581 (h : IntegerParameterRepelling ⟨-1186523437500, 172851562500, 1408689294⟩) : (⟨(-19 / 16), (-607 / 512), (11 / 64), (89 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1582 (h : IntegerParameterRepelling ⟨-1186523437500, 174804687500, 1408689294⟩) : (⟨(-19 / 16), (-607 / 512), (89 / 512), (45 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1583 (h : IntegerParameterRepelling ⟨-1185058593750, 172363281250, 704344649⟩) : (⟨(-607 / 512), (-1213 / 1024), (11 / 64), (177 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1584 (h : IntegerParameterRepelling ⟨-1185058593750, 173339843750, 704344649⟩) : (⟨(-607 / 512), (-1213 / 1024), (177 / 1024), (89 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1585 (h : IntegerParameterRepelling ⟨-1184082031250, 172363281250, 704344649⟩) : (⟨(-1213 / 1024), (-303 / 256), (11 / 64), (177 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1586 (h : IntegerParameterRepelling ⟨-1184082031250, 173339843750, 704344649⟩) : (⟨(-1213 / 1024), (-303 / 256), (177 / 1024), (89 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1587 (h : IntegerParameterRepelling ⟨-1185058593750, 174316406250, 704344649⟩) : (⟨(-607 / 512), (-1213 / 1024), (89 / 512), (179 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1588 : (⟨(-607 / 512), (-1213 / 1024), (179 / 1024), (45 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.target (by decide +kernel)

theorem globalBox1589 : (⟨(-1213 / 1024), (-303 / 256), (89 / 512), (45 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.target (by decide +kernel)

theorem globalBox1590 (h : IntegerParameterRepelling ⟨-1186523437500, 176757812500, 1408689294⟩) : (⟨(-19 / 16), (-607 / 512), (45 / 256), (91 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1591 (h : IntegerParameterRepelling ⟨-1186523437500, 178710937500, 1408689294⟩) : (⟨(-19 / 16), (-607 / 512), (91 / 512), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1592 : (⟨(-607 / 512), (-303 / 256), (45 / 256), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.target (by decide +kernel)

theorem globalBox1593 : (⟨(-303 / 256), (-151 / 128), (11 / 64), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.target (by decide +kernel)

theorem globalBox1594 (h : IntegerParameterRepelling ⟨-1185546875000, 181640625000, 2817378585⟩) : (⟨(-19 / 16), (-303 / 256), (23 / 128), (47 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1595 (h : IntegerParameterRepelling ⟨-1185546875000, 185546875000, 2817378585⟩) : (⟨(-19 / 16), (-303 / 256), (47 / 256), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1596 : (⟨(-303 / 256), (-151 / 128), (23 / 128), (47 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.target (by decide +kernel)

theorem globalBox1597 (h : IntegerParameterRepelling ⟨-1181640625000, 185546875000, 2817378585⟩) : (⟨(-303 / 256), (-151 / 128), (47 / 256), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1598 : (⟨(-151 / 128), (-75 / 64), (11 / 64), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.target (by decide +kernel)

theorem globalBox1599 : (⟨(-151 / 128), (-301 / 256), (23 / 128), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.target (by decide +kernel)

theorem globalBox1600 : (⟨(-301 / 256), (-75 / 64), (23 / 128), (47 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.target (by decide +kernel)

theorem globalBox1601 (h : IntegerParameterRepelling ⟨-1173828125000, 185546875000, 2817378585⟩) : (⟨(-301 / 256), (-75 / 64), (47 / 256), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1602 (h : IntegerParameterRepelling ⟨-1167968750000, 160156250000, 5634757166⟩) : (⟨(-75 / 64), (-149 / 128), (5 / 32), (21 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1603 (h : IntegerParameterRepelling ⟨-1169921875000, 166015625000, 2817378585⟩) : (⟨(-75 / 64), (-299 / 256), (21 / 128), (43 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1604 (h : IntegerParameterRepelling ⟨-1169921875000, 169921875000, 2817378585⟩) : (⟨(-75 / 64), (-299 / 256), (43 / 256), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1605 (h : IntegerParameterRepelling ⟨-1166015625000, 166015625000, 2817378585⟩) : (⟨(-299 / 256), (-149 / 128), (21 / 128), (43 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1606 (h : IntegerParameterRepelling ⟨-1166015625000, 169921875000, 2817378585⟩) : (⟨(-299 / 256), (-149 / 128), (43 / 256), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1607 (h : IntegerParameterRepelling ⟨-1160156250000, 160156250000, 5634757166⟩) : (⟨(-149 / 128), (-37 / 32), (5 / 32), (21 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1608 (h : IntegerParameterRepelling ⟨-1160156250000, 167968750000, 5634757166⟩) : (⟨(-149 / 128), (-37 / 32), (21 / 128), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1609 : (⟨(-75 / 64), (-599 / 512), (11 / 64), (45 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.target (by decide +kernel)

theorem globalBox1610 (h : IntegerParameterRepelling ⟨-1168945312500, 172851562500, 1408689294⟩) : (⟨(-599 / 512), (-299 / 256), (11 / 64), (89 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1611 (h : IntegerParameterRepelling ⟨-1168945312500, 174804687500, 1408689294⟩) : (⟨(-599 / 512), (-299 / 256), (89 / 512), (45 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1612 : (⟨(-75 / 64), (-299 / 256), (45 / 256), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.target (by decide +kernel)

theorem globalBox1613 (h : IntegerParameterRepelling ⟨-1166015625000, 173828125000, 2817378585⟩) : (⟨(-299 / 256), (-149 / 128), (11 / 64), (45 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1614 (h : IntegerParameterRepelling ⟨-1167480468750, 176269531250, 704344649⟩) : (⟨(-299 / 256), (-1195 / 1024), (45 / 256), (181 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1615 : (⟨(-299 / 256), (-1195 / 1024), (181 / 1024), (91 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.target (by decide +kernel)

theorem globalBox1616 (h : IntegerParameterRepelling ⟨-1166503906250, 176269531250, 704344649⟩) : (⟨(-1195 / 1024), (-597 / 512), (45 / 256), (181 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1617 (h : IntegerParameterRepelling ⟨-1166503906250, 177246093750, 704344649⟩) : (⟨(-1195 / 1024), (-597 / 512), (181 / 1024), (91 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1618 : (⟨(-299 / 256), (-1195 / 1024), (91 / 512), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.target (by decide +kernel)

theorem globalBox1619 (h : IntegerParameterRepelling ⟨-1166748046875, 177978515625, 352172326⟩) : (⟨(-1195 / 1024), (-2389 / 2048), (91 / 512), (365 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1620 : (⟨(-1195 / 1024), (-4779 / 4096), (365 / 2048), (183 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.target (by decide +kernel)

theorem globalBox1621 (h : IntegerParameterRepelling ⟨-1166625976562, 178344726562, 176086165⟩) : (⟨(-4779 / 4096), (-2389 / 2048), (365 / 2048), (731 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1622 (h : IntegerParameterRepelling ⟨-1166625976562, 178588867188, 176086165⟩) : (⟨(-4779 / 4096), (-2389 / 2048), (731 / 4096), (183 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1623 (h : IntegerParameterRepelling ⟨-1166259765625, 177978515625, 352172326⟩) : (⟨(-2389 / 2048), (-597 / 512), (91 / 512), (365 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1624 (h : IntegerParameterRepelling ⟨-1166381835938, 178344726562, 176086165⟩) : (⟨(-2389 / 2048), (-4777 / 4096), (365 / 2048), (731 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1625 (h : IntegerParameterRepelling ⟨-1166381835938, 178588867188, 176086165⟩) : (⟨(-2389 / 2048), (-4777 / 4096), (731 / 4096), (183 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1626 (h : IntegerParameterRepelling ⟨-1166137695312, 178344726562, 176086165⟩) : (⟨(-4777 / 4096), (-597 / 512), (365 / 2048), (731 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1627 (h : IntegerParameterRepelling ⟨-1166137695312, 178588867188, 176086165⟩) : (⟨(-4777 / 4096), (-597 / 512), (731 / 4096), (183 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1628 : (⟨(-1195 / 1024), (-4779 / 4096), (183 / 1024), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.target (by decide +kernel)

theorem globalBox1629 (h : ∀ c : ℂ, ‖c - (⟨(-19115 / 16384), (2929 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-4779 / 4096), (-9557 / 8192), (183 / 1024), (1465 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-19115 / 16384), (2929 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1630 (h : ∀ c : ℂ, ‖c - (⟨(-19115 / 16384), (2931 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-4779 / 4096), (-9557 / 8192), (1465 / 8192), (733 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-19115 / 16384), (2931 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1631 (h : ∀ c : ℂ, ‖c - (⟨(-19113 / 16384), (2929 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-9557 / 8192), (-2389 / 2048), (183 / 1024), (1465 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-19113 / 16384), (2929 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1632 (h : ∀ c : ℂ, ‖c - (⟨(-19113 / 16384), (2931 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-9557 / 8192), (-2389 / 2048), (1465 / 8192), (733 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-19113 / 16384), (2931 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1633 (h : ∀ c : ℂ, ‖c - (⟨(-38231 / 32768), (2933 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-4779 / 4096), (-19115 / 16384), (733 / 4096), (1467 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-38231 / 32768), (2933 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1634 (h : ∀ c : ℂ, ‖c - (⟨(-38229 / 32768), (2933 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-19115 / 16384), (-9557 / 8192), (733 / 4096), (1467 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-38229 / 32768), (2933 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1635 (h : ∀ c : ℂ, ‖c - (⟨(-38231 / 32768), (2935 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-4779 / 4096), (-19115 / 16384), (1467 / 8192), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-38231 / 32768), (2935 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1636 (h : ∀ c : ℂ, ‖c - (⟨(-38229 / 32768), (2935 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-19115 / 16384), (-9557 / 8192), (1467 / 8192), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-38229 / 32768), (2935 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1637 (h : ∀ c : ℂ, ‖c - (⟨(-19113 / 16384), (2933 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-9557 / 8192), (-2389 / 2048), (733 / 4096), (1467 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-19113 / 16384), (2933 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1638 (h : ∀ c : ℂ, ‖c - (⟨(-38227 / 32768), (2935 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-9557 / 8192), (-19113 / 16384), (1467 / 8192), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-38227 / 32768), (2935 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1639 (h : ∀ c : ℂ, ‖c - (⟨(-38225 / 32768), (2935 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-19113 / 16384), (-2389 / 2048), (1467 / 8192), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-38225 / 32768), (2935 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1640 : (⟨(-1195 / 1024), (-4779 / 4096), (367 / 2048), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.target (by decide +kernel)

theorem globalBox1641 (h : IntegerParameterRepelling ⟨-1166687011719, 179260253906, 88043084⟩) : (⟨(-4779 / 4096), (-9557 / 8192), (367 / 2048), (1469 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1642 (h : IntegerParameterRepelling ⟨-1166687011719, 179382324219, 88043084⟩) : (⟨(-4779 / 4096), (-9557 / 8192), (1469 / 8192), (735 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1643 (h : IntegerParameterRepelling ⟨-1166564941406, 179260253906, 88043084⟩) : (⟨(-9557 / 8192), (-2389 / 2048), (367 / 2048), (1469 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1644 (h : IntegerParameterRepelling ⟨-1166564941406, 179382324219, 88043084⟩) : (⟨(-9557 / 8192), (-2389 / 2048), (1469 / 8192), (735 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1645 (h : IntegerParameterRepelling ⟨-1166625976562, 179565429688, 176086165⟩) : (⟨(-4779 / 4096), (-2389 / 2048), (735 / 4096), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1646 (h : ∀ c : ℂ, ‖c - (⟨(-19111 / 16384), (2929 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-2389 / 2048), (-9555 / 8192), (183 / 1024), (1465 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-19111 / 16384), (2929 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1647 (h : ∀ c : ℂ, ‖c - (⟨(-19111 / 16384), (2931 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-2389 / 2048), (-9555 / 8192), (1465 / 8192), (733 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-19111 / 16384), (2931 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1648 (h : ∀ c : ℂ, ‖c - (⟨(-19109 / 16384), (2929 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-9555 / 8192), (-4777 / 4096), (183 / 1024), (1465 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-19109 / 16384), (2929 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1649 (h : ∀ c : ℂ, ‖c - (⟨(-19109 / 16384), (2931 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-9555 / 8192), (-4777 / 4096), (1465 / 8192), (733 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-19109 / 16384), (2931 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1650 (h : ∀ c : ℂ, ‖c - (⟨(-19111 / 16384), (2933 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-2389 / 2048), (-9555 / 8192), (733 / 4096), (1467 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-19111 / 16384), (2933 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1651 (h : ∀ c : ℂ, ‖c - (⟨(-38223 / 32768), (2935 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-2389 / 2048), (-19111 / 16384), (1467 / 8192), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-38223 / 32768), (2935 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1652 (h : ∀ c : ℂ, ‖c - (⟨(-38221 / 32768), (2935 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-19111 / 16384), (-9555 / 8192), (1467 / 8192), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-38221 / 32768), (2935 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1653 (h : ∀ c : ℂ, ‖c - (⟨(-19109 / 16384), (2933 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-9555 / 8192), (-4777 / 4096), (733 / 4096), (1467 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-19109 / 16384), (2933 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1654 (h : ∀ c : ℂ, ‖c - (⟨(-38219 / 32768), (2935 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-9555 / 8192), (-19109 / 16384), (1467 / 8192), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-38219 / 32768), (2935 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1655 (h : ∀ c : ℂ, ‖c - (⟨(-38217 / 32768), (2935 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-19109 / 16384), (-4777 / 4096), (1467 / 8192), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-38217 / 32768), (2935 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1656 (h : ∀ c : ℂ, ‖c - (⟨(-19107 / 16384), (2929 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-4777 / 4096), (-9553 / 8192), (183 / 1024), (1465 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-19107 / 16384), (2929 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1657 (h : ∀ c : ℂ, ‖c - (⟨(-19107 / 16384), (2931 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-4777 / 4096), (-9553 / 8192), (1465 / 8192), (733 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-19107 / 16384), (2931 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1658 (h : ∀ c : ℂ, ‖c - (⟨(-19105 / 16384), (2929 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-9553 / 8192), (-597 / 512), (183 / 1024), (1465 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-19105 / 16384), (2929 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1659 (h : ∀ c : ℂ, ‖c - (⟨(-19105 / 16384), (2931 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-9553 / 8192), (-597 / 512), (1465 / 8192), (733 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-19105 / 16384), (2931 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1660 (h : ∀ c : ℂ, ‖c - (⟨(-19107 / 16384), (2933 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-4777 / 4096), (-9553 / 8192), (733 / 4096), (1467 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-19107 / 16384), (2933 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1661 (h : ∀ c : ℂ, ‖c - (⟨(-19107 / 16384), (2935 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-4777 / 4096), (-9553 / 8192), (1467 / 8192), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-19107 / 16384), (2935 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1662 (h : ∀ c : ℂ, ‖c - (⟨(-19105 / 16384), (2933 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-9553 / 8192), (-597 / 512), (733 / 4096), (1467 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-19105 / 16384), (2933 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1663 (h : ∀ c : ℂ, ‖c - (⟨(-19105 / 16384), (2935 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-9553 / 8192), (-597 / 512), (1467 / 8192), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-19105 / 16384), (2935 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

end Submission.Obl.characteristic_ray_cover_second_quadrant.GlobalParameterCover
