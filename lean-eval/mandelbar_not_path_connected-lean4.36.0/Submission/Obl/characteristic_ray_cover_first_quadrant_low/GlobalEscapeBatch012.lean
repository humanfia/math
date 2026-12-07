import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.CriticalBallCertificate
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalEscapeData012

open Complex Set Filter Topology Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.characteristic_ray_cover_first_quadrant_low

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalEscape1536 : ∀ c : ℂ, ‖c - (⟨((69 / 256) : ℚ), ((221 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1536
  apply criticalBallCertificate_not_mem (P := ⟨325843287318005519745024, 1043642992714191592226816, 6678434726570384492724⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1537 : ∀ c : ℂ, ‖c - (⟨((69 / 256) : ℚ), ((223 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1537
  apply criticalBallCertificate_not_mem (P := ⟨325843287318005519745024, 1053087725679930882654208, 6678434726570384492724⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1538 : ∀ c : ℂ, ‖c - (⟨((71 / 256) : ℚ), ((221 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1538
  apply criticalBallCertificate_not_mem (P := ⟨335288020283744810172416, 1043642992714191592226816, 6678434726570384492724⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1539 : ∀ c : ℂ, ‖c - (⟨((71 / 256) : ℚ), ((223 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1539
  apply criticalBallCertificate_not_mem (P := ⟨335288020283744810172416, 1053087725679930882654208, 6678434726570384492724⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1540 : ∀ c : ℂ, ‖c - (⟨((145 / 512) : ℚ), ((221 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((5279766235181561419253 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1540
  apply criticalBallCertificate_not_mem (P := ⟨342371570008049277992960, 1043642992714191592226816, 5279766235181561419253⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1541 : ∀ c : ℂ, ‖c - (⟨((147 / 512) : ℚ), ((441 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1541
  apply criticalBallCertificate_not_mem (P := ⟨347093936490918923206656, 1041281809472756769619968, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1542 : ∀ c : ℂ, ‖c - (⟨((147 / 512) : ℚ), ((443 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1542
  apply criticalBallCertificate_not_mem (P := ⟨347093936490918923206656, 1046004175955626414833664, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1543 : ∀ c : ℂ, ‖c - (⟨((73 / 256) : ℚ), ((223 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1543
  apply criticalBallCertificate_not_mem (P := ⟨344732753249484100599808, 1053087725679930882654208, 6678434726570384492724⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1544 : ∀ c : ℂ, ‖c - (⟨((149 / 512) : ℚ), ((441 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1544
  apply criticalBallCertificate_not_mem (P := ⟨351816302973788568420352, 1041281809472756769619968, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1545 : ∀ c : ℂ, ‖c - (⟨((149 / 512) : ℚ), ((443 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1545
  apply criticalBallCertificate_not_mem (P := ⟨351816302973788568420352, 1046004175955626414833664, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1546 : ∀ c : ℂ, ‖c - (⟨((151 / 512) : ℚ), ((441 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1546
  apply criticalBallCertificate_not_mem (P := ⟨356538669456658213634048, 1041281809472756769619968, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1547 : ∀ c : ℂ, ‖c - (⟨((151 / 512) : ℚ), ((443 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1547
  apply criticalBallCertificate_not_mem (P := ⟨356538669456658213634048, 1046004175955626414833664, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1548 : ∀ c : ℂ, ‖c - (⟨((149 / 512) : ℚ), ((223 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((5279766235181561419253 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1548
  apply criticalBallCertificate_not_mem (P := ⟨351816302973788568420352, 1053087725679930882654208, 5279766235181561419253⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1549 : ∀ c : ℂ, ‖c - (⟨((151 / 512) : ℚ), ((445 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1549
  apply criticalBallCertificate_not_mem (P := ⟨356538669456658213634048, 1050726542438496060047360, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1550 : ∀ c : ℂ, ‖c - (⟨((151 / 512) : ℚ), ((447 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1550
  apply criticalBallCertificate_not_mem (P := ⟨356538669456658213634048, 1055448908921365705261056, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1551 : ∀ c : ℂ, ‖c - (⟨((20287 / 65536) : ℚ), ((56227 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1551
  apply criticalBallCertificate_not_mem (P := ⟨374229097023345673633792, 1037205079032466958712832, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1552 : ∀ c : ℂ, ‖c - (⟨((20293 / 65536) : ℚ), ((56223 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1552
  apply criticalBallCertificate_not_mem (P := ⟨374339777487787930943488, 1037131292056172120506368, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1553 : ∀ c : ℂ, ‖c - (⟨((20295 / 65536) : ℚ), ((56221 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1553
  apply criticalBallCertificate_not_mem (P := ⟨374376670975935350046720, 1037094398568024701403136, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1554 : ∀ c : ℂ, ‖c - (⟨((20295 / 65536) : ℚ), ((56223 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1554
  apply criticalBallCertificate_not_mem (P := ⟨374376670975935350046720, 1037131292056172120506368, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1555 : ∀ c : ℂ, ‖c - (⟨((20289 / 65536) : ℚ), ((56227 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1555
  apply criticalBallCertificate_not_mem (P := ⟨374265990511493092737024, 1037205079032466958712832, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1556 : ∀ c : ℂ, ‖c - (⟨((20291 / 65536) : ℚ), ((56225 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1556
  apply criticalBallCertificate_not_mem (P := ⟨374302883999640511840256, 1037168185544319539609600, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1557 : ∀ c : ℂ, ‖c - (⟨((20291 / 65536) : ℚ), ((56227 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1557
  apply criticalBallCertificate_not_mem (P := ⟨374302883999640511840256, 1037205079032466958712832, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1558 : ∀ c : ℂ, ‖c - (⟨((20289 / 65536) : ℚ), ((56229 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1558
  apply criticalBallCertificate_not_mem (P := ⟨374265990511493092737024, 1037241972520614377816064, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1559 : ∀ c : ℂ, ‖c - (⟨((20289 / 65536) : ℚ), ((56231 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1559
  apply criticalBallCertificate_not_mem (P := ⟨374265990511493092737024, 1037278866008761796919296, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1560 : ∀ c : ℂ, ‖c - (⟨((20291 / 65536) : ℚ), ((56229 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1560
  apply criticalBallCertificate_not_mem (P := ⟨374302883999640511840256, 1037241972520614377816064, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1561 : ∀ c : ℂ, ‖c - (⟨((20291 / 65536) : ℚ), ((56231 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1561
  apply criticalBallCertificate_not_mem (P := ⟨374302883999640511840256, 1037278866008761796919296, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1562 : ∀ c : ℂ, ‖c - (⟨((20293 / 65536) : ℚ), ((56225 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1562
  apply criticalBallCertificate_not_mem (P := ⟨374339777487787930943488, 1037168185544319539609600, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1563 : ∀ c : ℂ, ‖c - (⟨((20293 / 65536) : ℚ), ((56227 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1563
  apply criticalBallCertificate_not_mem (P := ⟨374339777487787930943488, 1037205079032466958712832, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1564 : ∀ c : ℂ, ‖c - (⟨((20295 / 65536) : ℚ), ((56225 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1564
  apply criticalBallCertificate_not_mem (P := ⟨374376670975935350046720, 1037168185544319539609600, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1565 : ∀ c : ℂ, ‖c - (⟨((20295 / 65536) : ℚ), ((56227 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1565
  apply criticalBallCertificate_not_mem (P := ⟨374376670975935350046720, 1037205079032466958712832, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1566 : ∀ c : ℂ, ‖c - (⟨((20293 / 65536) : ℚ), ((56229 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1566
  apply criticalBallCertificate_not_mem (P := ⟨374339777487787930943488, 1037241972520614377816064, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1567 : ∀ c : ℂ, ‖c - (⟨((20293 / 65536) : ℚ), ((56231 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1567
  apply criticalBallCertificate_not_mem (P := ⟨374339777487787930943488, 1037278866008761796919296, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1568 : ∀ c : ℂ, ‖c - (⟨((20295 / 65536) : ℚ), ((56229 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1568
  apply criticalBallCertificate_not_mem (P := ⟨374376670975935350046720, 1037241972520614377816064, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1569 : ∀ c : ℂ, ‖c - (⟨((20295 / 65536) : ℚ), ((56231 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1569
  apply criticalBallCertificate_not_mem (P := ⟨374376670975935350046720, 1037278866008761796919296, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1570 : ∀ c : ℂ, ‖c - (⟨((20289 / 65536) : ℚ), ((56233 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1570
  apply criticalBallCertificate_not_mem (P := ⟨374265990511493092737024, 1037315759496909216022528, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1571 : ∀ c : ℂ, ‖c - (⟨((20289 / 65536) : ℚ), ((56235 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1571
  apply criticalBallCertificate_not_mem (P := ⟨374265990511493092737024, 1037352652985056635125760, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1572 : ∀ c : ℂ, ‖c - (⟨((20291 / 65536) : ℚ), ((56233 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1572
  apply criticalBallCertificate_not_mem (P := ⟨374302883999640511840256, 1037315759496909216022528, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1573 : ∀ c : ℂ, ‖c - (⟨((20291 / 65536) : ℚ), ((56235 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1573
  apply criticalBallCertificate_not_mem (P := ⟨374302883999640511840256, 1037352652985056635125760, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1574 : ∀ c : ℂ, ‖c - (⟨((20289 / 65536) : ℚ), ((28119 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((41248173712355948589 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1574
  apply criticalBallCertificate_not_mem (P := ⟨374265990511493092737024, 1037407993217277763780608, 41248173712355948589⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1575 : ∀ c : ℂ, ‖c - (⟨((20291 / 65536) : ℚ), ((28119 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((41248173712355948589 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1575
  apply criticalBallCertificate_not_mem (P := ⟨374302883999640511840256, 1037407993217277763780608, 41248173712355948589⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1576 : ∀ c : ℂ, ‖c - (⟨((20293 / 65536) : ℚ), ((56233 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1576
  apply criticalBallCertificate_not_mem (P := ⟨374339777487787930943488, 1037315759496909216022528, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1577 : ∀ c : ℂ, ‖c - (⟨((20293 / 65536) : ℚ), ((56235 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1577
  apply criticalBallCertificate_not_mem (P := ⟨374339777487787930943488, 1037352652985056635125760, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1578 : ∀ c : ℂ, ‖c - (⟨((20295 / 65536) : ℚ), ((56233 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1578
  apply criticalBallCertificate_not_mem (P := ⟨374376670975935350046720, 1037315759496909216022528, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1579 : ∀ c : ℂ, ‖c - (⟨((20295 / 65536) : ℚ), ((56235 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1579
  apply criticalBallCertificate_not_mem (P := ⟨374376670975935350046720, 1037352652985056635125760, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1580 : ∀ c : ℂ, ‖c - (⟨((20293 / 65536) : ℚ), ((28119 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((41248173712355948589 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1580
  apply criticalBallCertificate_not_mem (P := ⟨374339777487787930943488, 1037407993217277763780608, 41248173712355948589⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1581 : ∀ c : ℂ, ‖c - (⟨((20295 / 65536) : ℚ), ((28119 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((41248173712355948589 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1581
  apply criticalBallCertificate_not_mem (P := ⟨374376670975935350046720, 1037407993217277763780608, 41248173712355948589⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1582 : ∀ c : ℂ, ‖c - (⟨((20297 / 65536) : ℚ), ((56229 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1582
  apply criticalBallCertificate_not_mem (P := ⟨374413564464082769149952, 1037241972520614377816064, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1583 : ∀ c : ℂ, ‖c - (⟨((20297 / 65536) : ℚ), ((56231 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1583
  apply criticalBallCertificate_not_mem (P := ⟨374413564464082769149952, 1037278866008761796919296, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1584 : ∀ c : ℂ, ‖c - (⟨((20299 / 65536) : ℚ), ((56229 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1584
  apply criticalBallCertificate_not_mem (P := ⟨374450457952230188253184, 1037241972520614377816064, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1585 : ∀ c : ℂ, ‖c - (⟨((20299 / 65536) : ℚ), ((56231 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1585
  apply criticalBallCertificate_not_mem (P := ⟨374450457952230188253184, 1037278866008761796919296, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1586 : ∀ c : ℂ, ‖c - (⟨((20297 / 65536) : ℚ), ((56233 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1586
  apply criticalBallCertificate_not_mem (P := ⟨374413564464082769149952, 1037315759496909216022528, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1587 : ∀ c : ℂ, ‖c - (⟨((20297 / 65536) : ℚ), ((56235 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1587
  apply criticalBallCertificate_not_mem (P := ⟨374413564464082769149952, 1037352652985056635125760, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1588 : ∀ c : ℂ, ‖c - (⟨((20299 / 65536) : ℚ), ((56233 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1588
  apply criticalBallCertificate_not_mem (P := ⟨374450457952230188253184, 1037315759496909216022528, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1589 : ∀ c : ℂ, ‖c - (⟨((20299 / 65536) : ℚ), ((56235 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1589
  apply criticalBallCertificate_not_mem (P := ⟨374450457952230188253184, 1037352652985056635125760, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1590 : ∀ c : ℂ, ‖c - (⟨((20297 / 65536) : ℚ), ((56237 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1590
  apply criticalBallCertificate_not_mem (P := ⟨374413564464082769149952, 1037389546473204054228992, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1591 : ∀ c : ℂ, ‖c - (⟨((20297 / 65536) : ℚ), ((56239 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1591
  apply criticalBallCertificate_not_mem (P := ⟨374413564464082769149952, 1037426439961351473332224, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1592 : ∀ c : ℂ, ‖c - (⟨((20299 / 65536) : ℚ), ((56237 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1592
  apply criticalBallCertificate_not_mem (P := ⟨374450457952230188253184, 1037389546473204054228992, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1593 : ∀ c : ℂ, ‖c - (⟨((20299 / 65536) : ℚ), ((56239 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1593
  apply criticalBallCertificate_not_mem (P := ⟨374450457952230188253184, 1037426439961351473332224, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1594 : ∀ c : ℂ, ‖c - (⟨((10145 / 32768) : ℚ), ((28123 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1594
  apply criticalBallCertificate_not_mem (P := ⟨374284437255566802288640, 1037555567169867440193536, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1595 : ∀ c : ℂ, ‖c - (⟨((20293 / 65536) : ℚ), ((28121 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((41248173712355948589 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1595
  apply criticalBallCertificate_not_mem (P := ⟨374339777487787930943488, 1037481780193572601987072, 41248173712355948589⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1596 : ∀ c : ℂ, ‖c - (⟨((20295 / 65536) : ℚ), ((28121 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((41248173712355948589 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1596
  apply criticalBallCertificate_not_mem (P := ⟨374376670975935350046720, 1037481780193572601987072, 41248173712355948589⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1597 : ∀ c : ℂ, ‖c - (⟨((20293 / 65536) : ℚ), ((28123 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((41248173712355948589 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1597
  apply criticalBallCertificate_not_mem (P := ⟨374339777487787930943488, 1037555567169867440193536, 41248173712355948589⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1598 : ∀ c : ℂ, ‖c - (⟨((20295 / 65536) : ℚ), ((28123 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((41248173712355948589 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1598
  apply criticalBallCertificate_not_mem (P := ⟨374376670975935350046720, 1037555567169867440193536, 41248173712355948589⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1599 : ∀ c : ℂ, ‖c - (⟨((10145 / 32768) : ℚ), ((28125 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1599
  apply criticalBallCertificate_not_mem (P := ⟨374284437255566802288640, 1037629354146162278400000, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1600 : ∀ c : ℂ, ‖c - (⟨((10145 / 32768) : ℚ), ((28127 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1600
  apply criticalBallCertificate_not_mem (P := ⟨374284437255566802288640, 1037703141122457116606464, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1601 : ∀ c : ℂ, ‖c - (⟨((10147 / 32768) : ℚ), ((28125 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1601
  apply criticalBallCertificate_not_mem (P := ⟨374358224231861640495104, 1037629354146162278400000, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1602 : ∀ c : ℂ, ‖c - (⟨((10147 / 32768) : ℚ), ((28127 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1602
  apply criticalBallCertificate_not_mem (P := ⟨374358224231861640495104, 1037703141122457116606464, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1603 : ∀ c : ℂ, ‖c - (⟨((20297 / 65536) : ℚ), ((28121 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((41248173712355948589 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1603
  apply criticalBallCertificate_not_mem (P := ⟨374413564464082769149952, 1037481780193572601987072, 41248173712355948589⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1604 : ∀ c : ℂ, ‖c - (⟨((20299 / 65536) : ℚ), ((28121 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((41248173712355948589 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1604
  apply criticalBallCertificate_not_mem (P := ⟨374450457952230188253184, 1037481780193572601987072, 41248173712355948589⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1605 : ∀ c : ℂ, ‖c - (⟨((20297 / 65536) : ℚ), ((28123 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((41248173712355948589 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1605
  apply criticalBallCertificate_not_mem (P := ⟨374413564464082769149952, 1037555567169867440193536, 41248173712355948589⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1606 : ∀ c : ℂ, ‖c - (⟨((20299 / 65536) : ℚ), ((28123 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((41248173712355948589 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1606
  apply criticalBallCertificate_not_mem (P := ⟨374450457952230188253184, 1037555567169867440193536, 41248173712355948589⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1607 : ∀ c : ℂ, ‖c - (⟨((20301 / 65536) : ℚ), ((56241 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1607
  apply criticalBallCertificate_not_mem (P := ⟨374487351440377607356416, 1037463333449498892435456, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1608 : ∀ c : ℂ, ‖c - (⟨((20301 / 65536) : ℚ), ((56243 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1608
  apply criticalBallCertificate_not_mem (P := ⟨374487351440377607356416, 1037500226937646311538688, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1609 : ∀ c : ℂ, ‖c - (⟨((20303 / 65536) : ℚ), ((56241 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1609
  apply criticalBallCertificate_not_mem (P := ⟨374524244928525026459648, 1037463333449498892435456, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1610 : ∀ c : ℂ, ‖c - (⟨((20303 / 65536) : ℚ), ((56243 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1610
  apply criticalBallCertificate_not_mem (P := ⟨374524244928525026459648, 1037500226937646311538688, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1611 : ∀ c : ℂ, ‖c - (⟨((20301 / 65536) : ℚ), ((28123 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((41248173712355948589 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1611
  apply criticalBallCertificate_not_mem (P := ⟨374487351440377607356416, 1037555567169867440193536, 41248173712355948589⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1612 : ∀ c : ℂ, ‖c - (⟨((20303 / 65536) : ℚ), ((28123 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((41248173712355948589 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1612
  apply criticalBallCertificate_not_mem (P := ⟨374524244928525026459648, 1037555567169867440193536, 41248173712355948589⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1613 : ∀ c : ℂ, ‖c - (⟨((20297 / 65536) : ℚ), ((28125 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((41248173712355948589 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1613
  apply criticalBallCertificate_not_mem (P := ⟨374413564464082769149952, 1037629354146162278400000, 41248173712355948589⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1614 : ∀ c : ℂ, ‖c - (⟨((20299 / 65536) : ℚ), ((28125 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((41248173712355948589 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1614
  apply criticalBallCertificate_not_mem (P := ⟨374450457952230188253184, 1037629354146162278400000, 41248173712355948589⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1615 : ∀ c : ℂ, ‖c - (⟨((10149 / 32768) : ℚ), ((28127 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1615
  apply criticalBallCertificate_not_mem (P := ⟨374432011208156478701568, 1037703141122457116606464, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1616 : ∀ c : ℂ, ‖c - (⟨((20301 / 65536) : ℚ), ((28125 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((41248173712355948589 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1616
  apply criticalBallCertificate_not_mem (P := ⟨374487351440377607356416, 1037629354146162278400000, 41248173712355948589⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1617 : ∀ c : ℂ, ‖c - (⟨((20303 / 65536) : ℚ), ((28125 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((41248173712355948589 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1617
  apply criticalBallCertificate_not_mem (P := ⟨374524244928525026459648, 1037629354146162278400000, 41248173712355948589⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1618 : ∀ c : ℂ, ‖c - (⟨((20301 / 65536) : ℚ), ((28127 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((41248173712355948589 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1618
  apply criticalBallCertificate_not_mem (P := ⟨374487351440377607356416, 1037703141122457116606464, 41248173712355948589⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1619 : ∀ c : ℂ, ‖c - (⟨((20303 / 65536) : ℚ), ((28127 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((41248173712355948589 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1619
  apply criticalBallCertificate_not_mem (P := ⟨374524244928525026459648, 1037703141122457116606464, 41248173712355948589⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1620 : ∀ c : ℂ, ‖c - (⟨((20305 / 65536) : ℚ), ((28125 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((41248173712355948589 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1620
  apply criticalBallCertificate_not_mem (P := ⟨374561138416672445562880, 1037629354146162278400000, 41248173712355948589⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1621 : ∀ c : ℂ, ‖c - (⟨((20307 / 65536) : ℚ), ((28125 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((41248173712355948589 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1621
  apply criticalBallCertificate_not_mem (P := ⟨374598031904819864666112, 1037629354146162278400000, 41248173712355948589⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1622 : ∀ c : ℂ, ‖c - (⟨((20305 / 65536) : ℚ), ((28127 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((41248173712355948589 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1622
  apply criticalBallCertificate_not_mem (P := ⟨374561138416672445562880, 1037703141122457116606464, 41248173712355948589⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1623 : ∀ c : ℂ, ‖c - (⟨((20307 / 65536) : ℚ), ((28127 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((41248173712355948589 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1623
  apply criticalBallCertificate_not_mem (P := ⟨374598031904819864666112, 1037703141122457116606464, 41248173712355948589⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1624 : ∀ c : ℂ, ‖c - (⟨((10149 / 32768) : ℚ), ((28129 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1624
  apply criticalBallCertificate_not_mem (P := ⟨374432011208156478701568, 1037776928098751954812928, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1625 : ∀ c : ℂ, ‖c - (⟨((10149 / 32768) : ℚ), ((28131 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1625
  apply criticalBallCertificate_not_mem (P := ⟨374432011208156478701568, 1037850715075046793019392, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1626 : ∀ c : ℂ, ‖c - (⟨((10151 / 32768) : ℚ), ((28129 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1626
  apply criticalBallCertificate_not_mem (P := ⟨374505798184451316908032, 1037776928098751954812928, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1627 : ∀ c : ℂ, ‖c - (⟨((10151 / 32768) : ℚ), ((28131 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1627
  apply criticalBallCertificate_not_mem (P := ⟨374505798184451316908032, 1037850715075046793019392, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1628 : ∀ c : ℂ, ‖c - (⟨((10149 / 32768) : ℚ), ((28133 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1628
  apply criticalBallCertificate_not_mem (P := ⟨374432011208156478701568, 1037924502051341631225856, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1629 : ∀ c : ℂ, ‖c - (⟨((10149 / 32768) : ℚ), ((28135 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1629
  apply criticalBallCertificate_not_mem (P := ⟨374432011208156478701568, 1037998289027636469432320, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1630 : ∀ c : ℂ, ‖c - (⟨((10151 / 32768) : ℚ), ((28133 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1630
  apply criticalBallCertificate_not_mem (P := ⟨374505798184451316908032, 1037924502051341631225856, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1631 : ∀ c : ℂ, ‖c - (⟨((10151 / 32768) : ℚ), ((28135 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1631
  apply criticalBallCertificate_not_mem (P := ⟨374505798184451316908032, 1037998289027636469432320, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1632 : ∀ c : ℂ, ‖c - (⟨((20305 / 65536) : ℚ), ((28129 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((41248173712355948589 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1632
  apply criticalBallCertificate_not_mem (P := ⟨374561138416672445562880, 1037776928098751954812928, 41248173712355948589⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1633 : ∀ c : ℂ, ‖c - (⟨((20307 / 65536) : ℚ), ((28129 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((41248173712355948589 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1633
  apply criticalBallCertificate_not_mem (P := ⟨374598031904819864666112, 1037776928098751954812928, 41248173712355948589⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1634 : ∀ c : ℂ, ‖c - (⟨((10153 / 32768) : ℚ), ((28131 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1634
  apply criticalBallCertificate_not_mem (P := ⟨374579585160746155114496, 1037850715075046793019392, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1635 : ∀ c : ℂ, ‖c - (⟨((20309 / 65536) : ℚ), ((28129 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((41248173712355948589 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1635
  apply criticalBallCertificate_not_mem (P := ⟨374634925392967283769344, 1037776928098751954812928, 41248173712355948589⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1636 : ∀ c : ℂ, ‖c - (⟨((20311 / 65536) : ℚ), ((28129 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((41248173712355948589 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1636
  apply criticalBallCertificate_not_mem (P := ⟨374671818881114702872576, 1037776928098751954812928, 41248173712355948589⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1637 : ∀ c : ℂ, ‖c - (⟨((20309 / 65536) : ℚ), ((28131 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((41248173712355948589 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1637
  apply criticalBallCertificate_not_mem (P := ⟨374634925392967283769344, 1037850715075046793019392, 41248173712355948589⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1638 : ∀ c : ℂ, ‖c - (⟨((20311 / 65536) : ℚ), ((28131 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((41248173712355948589 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1638
  apply criticalBallCertificate_not_mem (P := ⟨374671818881114702872576, 1037850715075046793019392, 41248173712355948589⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1639 : ∀ c : ℂ, ‖c - (⟨((10153 / 32768) : ℚ), ((28133 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1639
  apply criticalBallCertificate_not_mem (P := ⟨374579585160746155114496, 1037924502051341631225856, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1640 : ∀ c : ℂ, ‖c - (⟨((10153 / 32768) : ℚ), ((28135 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1640
  apply criticalBallCertificate_not_mem (P := ⟨374579585160746155114496, 1037998289027636469432320, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1641 : ∀ c : ℂ, ‖c - (⟨((10155 / 32768) : ℚ), ((28133 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1641
  apply criticalBallCertificate_not_mem (P := ⟨374653372137040993320960, 1037924502051341631225856, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1642 : ∀ c : ℂ, ‖c - (⟨((10155 / 32768) : ℚ), ((28135 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1642
  apply criticalBallCertificate_not_mem (P := ⟨374653372137040993320960, 1037998289027636469432320, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1643 : ∀ c : ℂ, ‖c - (⟨((10157 / 32768) : ℚ), ((28135 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1643
  apply criticalBallCertificate_not_mem (P := ⟨374727159113335831527424, 1037998289027636469432320, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1644 : ∀ c : ℂ, ‖c - (⟨((10153 / 32768) : ℚ), ((28137 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1644
  apply criticalBallCertificate_not_mem (P := ⟨374579585160746155114496, 1038072076003931307638784, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1645 : ∀ c : ℂ, ‖c - (⟨((10153 / 32768) : ℚ), ((28139 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1645
  apply criticalBallCertificate_not_mem (P := ⟨374579585160746155114496, 1038145862980226145845248, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1646 : ∀ c : ℂ, ‖c - (⟨((10155 / 32768) : ℚ), ((28137 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1646
  apply criticalBallCertificate_not_mem (P := ⟨374653372137040993320960, 1038072076003931307638784, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1647 : ∀ c : ℂ, ‖c - (⟨((10155 / 32768) : ℚ), ((28139 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1647
  apply criticalBallCertificate_not_mem (P := ⟨374653372137040993320960, 1038145862980226145845248, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1648 : ∀ c : ℂ, ‖c - (⟨((10153 / 32768) : ℚ), ((28141 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1648
  apply criticalBallCertificate_not_mem (P := ⟨374579585160746155114496, 1038219649956520984051712, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1649 : ∀ c : ℂ, ‖c - (⟨((10153 / 32768) : ℚ), ((28143 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1649
  apply criticalBallCertificate_not_mem (P := ⟨374579585160746155114496, 1038293436932815822258176, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1650 : ∀ c : ℂ, ‖c - (⟨((10155 / 32768) : ℚ), ((28141 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1650
  apply criticalBallCertificate_not_mem (P := ⟨374653372137040993320960, 1038219649956520984051712, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1651 : ∀ c : ℂ, ‖c - (⟨((10155 / 32768) : ℚ), ((28143 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1651
  apply criticalBallCertificate_not_mem (P := ⟨374653372137040993320960, 1038293436932815822258176, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1652 : ∀ c : ℂ, ‖c - (⟨((10157 / 32768) : ℚ), ((28137 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1652
  apply criticalBallCertificate_not_mem (P := ⟨374727159113335831527424, 1038072076003931307638784, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1653 : ∀ c : ℂ, ‖c - (⟨((10157 / 32768) : ℚ), ((28139 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1653
  apply criticalBallCertificate_not_mem (P := ⟨374727159113335831527424, 1038145862980226145845248, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1654 : ∀ c : ℂ, ‖c - (⟨((10159 / 32768) : ℚ), ((28137 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1654
  apply criticalBallCertificate_not_mem (P := ⟨374800946089630669733888, 1038072076003931307638784, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1655 : ∀ c : ℂ, ‖c - (⟨((10159 / 32768) : ℚ), ((28139 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1655
  apply criticalBallCertificate_not_mem (P := ⟨374800946089630669733888, 1038145862980226145845248, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1656 : ∀ c : ℂ, ‖c - (⟨((10157 / 32768) : ℚ), ((28141 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1656
  apply criticalBallCertificate_not_mem (P := ⟨374727159113335831527424, 1038219649956520984051712, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1657 : ∀ c : ℂ, ‖c - (⟨((10157 / 32768) : ℚ), ((28143 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1657
  apply criticalBallCertificate_not_mem (P := ⟨374727159113335831527424, 1038293436932815822258176, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1658 : ∀ c : ℂ, ‖c - (⟨((10159 / 32768) : ℚ), ((28141 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1658
  apply criticalBallCertificate_not_mem (P := ⟨374800946089630669733888, 1038219649956520984051712, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1659 : ∀ c : ℂ, ‖c - (⟨((10159 / 32768) : ℚ), ((28143 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1659
  apply criticalBallCertificate_not_mem (P := ⟨374800946089630669733888, 1038293436932815822258176, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1660 : ∀ c : ℂ, ‖c - (⟨((10157 / 32768) : ℚ), ((28145 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1660
  apply criticalBallCertificate_not_mem (P := ⟨374727159113335831527424, 1038367223909110660464640, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1661 : ∀ c : ℂ, ‖c - (⟨((10157 / 32768) : ℚ), ((28147 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1661
  apply criticalBallCertificate_not_mem (P := ⟨374727159113335831527424, 1038441010885405498671104, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1662 : ∀ c : ℂ, ‖c - (⟨((10159 / 32768) : ℚ), ((28145 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1662
  apply criticalBallCertificate_not_mem (P := ⟨374800946089630669733888, 1038367223909110660464640, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1663 : ∀ c : ℂ, ‖c - (⟨((10159 / 32768) : ℚ), ((28147 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1663
  apply criticalBallCertificate_not_mem (P := ⟨374800946089630669733888, 1038441010885405498671104, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

end Submission.Obl.characteristic_ray_cover_first_quadrant_low
