import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.CriticalBallCertificate
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalEscapeData011

open Complex Set Filter Topology Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.characteristic_ray_cover_first_quadrant_low

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalEscape1477 : ∀ c : ℂ, ‖c - (⟨((1 / 64) : ℚ), ((23 / 32) : ℚ)⟩ : ℂ)‖ ≤ ((21119064940726245677007 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1477
  apply criticalBallCertificate_not_mem (P := ⟨18889465931478580854784, 868915432848014719320064, 42238129881452491354014⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1478 : ∀ c : ℂ, ‖c - (⟨((3 / 64) : ℚ), ((23 / 32) : ℚ)⟩ : ℂ)‖ ≤ ((21119064940726245677007 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1478
  apply criticalBallCertificate_not_mem (P := ⟨56668397794435742564352, 868915432848014719320064, 42238129881452491354014⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1479 : ∀ c : ℂ, ‖c - (⟨((5 / 64) : ℚ), ((45 / 64) : ℚ)⟩ : ℂ)‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1479
  apply criticalBallCertificate_not_mem (P := ⟨94447329657392904273920, 850025966916536138465280, 26713738906281537970893⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1480 : ∀ c : ℂ, ‖c - (⟨((5 / 64) : ℚ), ((47 / 64) : ℚ)⟩ : ℂ)‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1480
  apply criticalBallCertificate_not_mem (P := ⟨94447329657392904273920, 887804898779493300174848, 26713738906281537970893⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1481 : ∀ c : ℂ, ‖c - (⟨((7 / 64) : ℚ), ((47 / 64) : ℚ)⟩ : ℂ)‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1481
  apply criticalBallCertificate_not_mem (P := ⟨132226261520350065983488, 887804898779493300174848, 26713738906281537970893⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1482 : ∀ c : ℂ, ‖c - (⟨((1 / 32) : ℚ), ((25 / 32) : ℚ)⟩ : ℂ)‖ ≤ ((53427477812563075941785 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1482
  apply criticalBallCertificate_not_mem (P := ⟨37778931862957161709568, 944473296573929042739200, 53427477812563075941785⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1483 : ∀ c : ℂ, ‖c - (⟨((1 / 32) : ℚ), ((27 / 32) : ℚ)⟩ : ℂ)‖ ≤ ((53427477812563075941785 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1483
  apply criticalBallCertificate_not_mem (P := ⟨37778931862957161709568, 1020031160299843366158336, 53427477812563075941785⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1484 : ∀ c : ℂ, ‖c - (⟨((5 / 64) : ℚ), ((25 / 32) : ℚ)⟩ : ℂ)‖ ≤ ((21119064940726245677007 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1484
  apply criticalBallCertificate_not_mem (P := ⟨94447329657392904273920, 944473296573929042739200, 42238129881452491354014⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1485 : ∀ c : ℂ, ‖c - (⟨((7 / 64) : ℚ), ((49 / 64) : ℚ)⟩ : ℂ)‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1485
  apply criticalBallCertificate_not_mem (P := ⟨132226261520350065983488, 925583830642450461884416, 26713738906281537970893⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1486 : ∀ c : ℂ, ‖c - (⟨((7 / 64) : ℚ), ((51 / 64) : ℚ)⟩ : ℂ)‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1486
  apply criticalBallCertificate_not_mem (P := ⟨132226261520350065983488, 963362762505407623593984, 26713738906281537970893⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1487 : ∀ c : ℂ, ‖c - (⟨((5 / 64) : ℚ), ((27 / 32) : ℚ)⟩ : ℂ)‖ ≤ ((21119064940726245677007 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1487
  apply criticalBallCertificate_not_mem (P := ⟨94447329657392904273920, 1020031160299843366158336, 42238129881452491354014⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1488 : ∀ c : ℂ, ‖c - (⟨((7 / 64) : ℚ), ((27 / 32) : ℚ)⟩ : ℂ)‖ ≤ ((21119064940726245677007 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1488
  apply criticalBallCertificate_not_mem (P := ⟨132226261520350065983488, 1020031160299843366158336, 42238129881452491354014⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1489 : ∀ c : ℂ, ‖c - (⟨((1 / 32) : ℚ), ((15 / 16) : ℚ)⟩ : ℂ)‖ ≤ ((84476259762904982708027 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1489
  apply criticalBallCertificate_not_mem (P := ⟨37778931862957161709568, 1133367955888714851287040, 84476259762904982708027⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1490 : ∀ c : ℂ, ‖c - (⟨((3 / 32) : ℚ), ((29 / 32) : ℚ)⟩ : ℂ)‖ ≤ ((53427477812563075941785 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1490
  apply criticalBallCertificate_not_mem (P := ⟨113336795588871485128704, 1095589024025757689577472, 53427477812563075941785⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1491 : ∀ c : ℂ, ‖c - (⟨((3 / 32) : ℚ), ((31 / 32) : ℚ)⟩ : ℂ)‖ ≤ ((53427477812563075941785 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1491
  apply criticalBallCertificate_not_mem (P := ⟨113336795588871485128704, 1171146887751672012996608, 53427477812563075941785⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1492 : ∀ c : ℂ, ‖c - (⟨((9 / 64) : ℚ), ((49 / 64) : ℚ)⟩ : ℂ)‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1492
  apply criticalBallCertificate_not_mem (P := ⟨170005193383307227693056, 925583830642450461884416, 26713738906281537970893⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1493 : ∀ c : ℂ, ‖c - (⟨((9 / 64) : ℚ), ((51 / 64) : ℚ)⟩ : ℂ)‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1493
  apply criticalBallCertificate_not_mem (P := ⟨170005193383307227693056, 963362762505407623593984, 26713738906281537970893⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1494 : ∀ c : ℂ, ‖c - (⟨((21 / 128) : ℚ), ((51 / 64) : ℚ)⟩ : ℂ)‖ ≤ ((1319941558795390354813 / 75557863725914323419136) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1494
  apply criticalBallCertificate_not_mem (P := ⟨198339392280525098975232, 963362762505407623593984, 21119064940726245677008⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1495 : ∀ c : ℂ, ‖c - (⟨((23 / 128) : ℚ), ((51 / 64) : ℚ)⟩ : ℂ)‖ ≤ ((1319941558795390354813 / 75557863725914323419136) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1495
  apply criticalBallCertificate_not_mem (P := ⟨217228858212003679830016, 963362762505407623593984, 21119064940726245677008⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1496 : ∀ c : ℂ, ‖c - (⟨((9 / 64) : ℚ), ((27 / 32) : ℚ)⟩ : ℂ)‖ ≤ ((21119064940726245677007 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1496
  apply criticalBallCertificate_not_mem (P := ⟨170005193383307227693056, 1020031160299843366158336, 42238129881452491354014⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1497 : ∀ c : ℂ, ‖c - (⟨((11 / 64) : ℚ), ((53 / 64) : ℚ)⟩ : ℂ)‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1497
  apply criticalBallCertificate_not_mem (P := ⟨207784125246264389402624, 1001141694368364785303552, 26713738906281537970893⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1498 : ∀ c : ℂ, ‖c - (⟨((11 / 64) : ℚ), ((55 / 64) : ℚ)⟩ : ℂ)‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1498
  apply criticalBallCertificate_not_mem (P := ⟨207784125246264389402624, 1038920626231321947013120, 26713738906281537970893⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1499 : ∀ c : ℂ, ‖c - (⟨((25 / 128) : ℚ), ((101 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1499
  apply criticalBallCertificate_not_mem (P := ⟨236118324143482260684800, 953918029539668333166592, 13356869453140768985447⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1500 : ∀ c : ℂ, ‖c - (⟨((25 / 128) : ℚ), ((103 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1500
  apply criticalBallCertificate_not_mem (P := ⟨236118324143482260684800, 972807495471146914021376, 13356869453140768985447⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1501 : ∀ c : ℂ, ‖c - (⟨((27 / 128) : ℚ), ((101 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1501
  apply criticalBallCertificate_not_mem (P := ⟨255007790074960841539584, 953918029539668333166592, 13356869453140768985447⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1502 : ∀ c : ℂ, ‖c - (⟨((27 / 128) : ℚ), ((103 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1502
  apply criticalBallCertificate_not_mem (P := ⟨255007790074960841539584, 972807495471146914021376, 13356869453140768985447⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1503 : ∀ c : ℂ, ‖c - (⟨((25 / 128) : ℚ), ((53 / 64) : ℚ)⟩ : ℂ)‖ ≤ ((1319941558795390354813 / 75557863725914323419136) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1503
  apply criticalBallCertificate_not_mem (P := ⟨236118324143482260684800, 1001141694368364785303552, 21119064940726245677008⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1504 : ∀ c : ℂ, ‖c - (⟨((27 / 128) : ℚ), ((105 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1504
  apply criticalBallCertificate_not_mem (P := ⟨255007790074960841539584, 991696961402625494876160, 13356869453140768985447⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1505 : ∀ c : ℂ, ‖c - (⟨((27 / 128) : ℚ), ((107 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1505
  apply criticalBallCertificate_not_mem (P := ⟨255007790074960841539584, 1010586427334104075730944, 13356869453140768985447⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1506 : ∀ c : ℂ, ‖c - (⟨((13 / 64) : ℚ), ((55 / 64) : ℚ)⟩ : ℂ)‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1506
  apply criticalBallCertificate_not_mem (P := ⟨245563057109221551112192, 1038920626231321947013120, 26713738906281537970893⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1507 : ∀ c : ℂ, ‖c - (⟨((29 / 128) : ℚ), ((105 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1507
  apply criticalBallCertificate_not_mem (P := ⟨273897256006439422394368, 991696961402625494876160, 13356869453140768985447⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1508 : ∀ c : ℂ, ‖c - (⟨((29 / 128) : ℚ), ((107 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1508
  apply criticalBallCertificate_not_mem (P := ⟨273897256006439422394368, 1010586427334104075730944, 13356869453140768985447⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1509 : ∀ c : ℂ, ‖c - (⟨((61 / 256) : ℚ), ((107 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((10559532470363122838505 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1509
  apply criticalBallCertificate_not_mem (P := ⟨288064355455048358035456, 1010586427334104075730944, 10559532470363122838505⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1510 : ∀ c : ℂ, ‖c - (⟨((63 / 256) : ℚ), ((107 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((10559532470363122838505 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1510
  apply criticalBallCertificate_not_mem (P := ⟨297509088420787648462848, 1010586427334104075730944, 10559532470363122838505⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1511 : ∀ c : ℂ, ‖c - (⟨((29 / 128) : ℚ), ((109 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1511
  apply criticalBallCertificate_not_mem (P := ⟨273897256006439422394368, 1029475893265582656585728, 13356869453140768985447⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1512 : ∀ c : ℂ, ‖c - (⟨((29 / 128) : ℚ), ((111 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1512
  apply criticalBallCertificate_not_mem (P := ⟨273897256006439422394368, 1048365359197061237440512, 13356869453140768985447⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1513 : ∀ c : ℂ, ‖c - (⟨((31 / 128) : ℚ), ((109 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1513
  apply criticalBallCertificate_not_mem (P := ⟨292786721937918003249152, 1029475893265582656585728, 13356869453140768985447⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1514 : ∀ c : ℂ, ‖c - (⟨((31 / 128) : ℚ), ((111 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1514
  apply criticalBallCertificate_not_mem (P := ⟨292786721937918003249152, 1048365359197061237440512, 13356869453140768985447⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1515 : ∀ c : ℂ, ‖c - (⟨((9 / 64) : ℚ), ((29 / 32) : ℚ)⟩ : ℂ)‖ ≤ ((21119064940726245677007 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1515
  apply criticalBallCertificate_not_mem (P := ⟨170005193383307227693056, 1095589024025757689577472, 42238129881452491354014⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1516 : ∀ c : ℂ, ‖c - (⟨((11 / 64) : ℚ), ((57 / 64) : ℚ)⟩ : ℂ)‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1516
  apply criticalBallCertificate_not_mem (P := ⟨207784125246264389402624, 1076699558094279108722688, 26713738906281537970893⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1517 : ∀ c : ℂ, ‖c - (⟨((11 / 64) : ℚ), ((59 / 64) : ℚ)⟩ : ℂ)‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1517
  apply criticalBallCertificate_not_mem (P := ⟨207784125246264389402624, 1114478489957236270432256, 26713738906281537970893⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1518 : ∀ c : ℂ, ‖c - (⟨((5 / 32) : ℚ), ((31 / 32) : ℚ)⟩ : ℂ)‖ ≤ ((53427477812563075941785 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1518
  apply criticalBallCertificate_not_mem (P := ⟨188894659314785808547840, 1171146887751672012996608, 53427477812563075941785⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1519 : ∀ c : ℂ, ‖c - (⟨((13 / 64) : ℚ), ((57 / 64) : ℚ)⟩ : ℂ)‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1519
  apply criticalBallCertificate_not_mem (P := ⟨245563057109221551112192, 1076699558094279108722688, 26713738906281537970893⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1520 : ∀ c : ℂ, ‖c - (⟨((13 / 64) : ℚ), ((59 / 64) : ℚ)⟩ : ℂ)‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1520
  apply criticalBallCertificate_not_mem (P := ⟨245563057109221551112192, 1114478489957236270432256, 26713738906281537970893⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1521 : ∀ c : ℂ, ‖c - (⟨((29 / 128) : ℚ), ((57 / 64) : ℚ)⟩ : ℂ)‖ ≤ ((1319941558795390354813 / 75557863725914323419136) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1521
  apply criticalBallCertificate_not_mem (P := ⟨273897256006439422394368, 1076699558094279108722688, 21119064940726245677008⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1522 : ∀ c : ℂ, ‖c - (⟨((31 / 128) : ℚ), ((113 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1522
  apply criticalBallCertificate_not_mem (P := ⟨292786721937918003249152, 1067254825128539818295296, 13356869453140768985447⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1523 : ∀ c : ℂ, ‖c - (⟨((31 / 128) : ℚ), ((115 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1523
  apply criticalBallCertificate_not_mem (P := ⟨292786721937918003249152, 1086144291060018399150080, 13356869453140768985447⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1524 : ∀ c : ℂ, ‖c - (⟨((15 / 64) : ℚ), ((59 / 64) : ℚ)⟩ : ℂ)‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1524
  apply criticalBallCertificate_not_mem (P := ⟨283341988972178712821760, 1114478489957236270432256, 26713738906281537970893⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1525 : ∀ c : ℂ, ‖c - (⟨((13 / 64) : ℚ), ((61 / 64) : ℚ)⟩ : ℂ)‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1525
  apply criticalBallCertificate_not_mem (P := ⟨245563057109221551112192, 1152257421820193432141824, 26713738906281537970893⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1526 : ∀ c : ℂ, ‖c - (⟨((13 / 64) : ℚ), ((63 / 64) : ℚ)⟩ : ℂ)‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1526
  apply criticalBallCertificate_not_mem (P := ⟨245563057109221551112192, 1190036353683150593851392, 26713738906281537970893⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1527 : ∀ c : ℂ, ‖c - (⟨((15 / 64) : ℚ), ((61 / 64) : ℚ)⟩ : ℂ)‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1527
  apply criticalBallCertificate_not_mem (P := ⟨283341988972178712821760, 1152257421820193432141824, 26713738906281537970893⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1528 : ∀ c : ℂ, ‖c - (⟨((15 / 64) : ℚ), ((63 / 64) : ℚ)⟩ : ℂ)‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1528
  apply criticalBallCertificate_not_mem (P := ⟨283341988972178712821760, 1190036353683150593851392, 26713738906281537970893⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1529 : ∀ c : ℂ, ‖c - (⟨((65 / 256) : ℚ), ((109 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((10559532470363122838505 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1529
  apply criticalBallCertificate_not_mem (P := ⟨306953821386526938890240, 1029475893265582656585728, 10559532470363122838505⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1530 : ∀ c : ℂ, ‖c - (⟨((67 / 256) : ℚ), ((217 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1530
  apply criticalBallCertificate_not_mem (P := ⟨316398554352266229317632, 1024753526782713011372032, 6678434726570384492724⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1531 : ∀ c : ℂ, ‖c - (⟨((67 / 256) : ℚ), ((219 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1531
  apply criticalBallCertificate_not_mem (P := ⟨316398554352266229317632, 1034198259748452301799424, 6678434726570384492724⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1532 : ∀ c : ℂ, ‖c - (⟨((65 / 256) : ℚ), ((111 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((10559532470363122838505 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1532
  apply criticalBallCertificate_not_mem (P := ⟨306953821386526938890240, 1048365359197061237440512, 10559532470363122838505⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1533 : ∀ c : ℂ, ‖c - (⟨((67 / 256) : ℚ), ((111 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((10559532470363122838505 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1533
  apply criticalBallCertificate_not_mem (P := ⟨316398554352266229317632, 1048365359197061237440512, 10559532470363122838505⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1534 : ∀ c : ℂ, ‖c - (⟨((69 / 256) : ℚ), ((217 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1534
  apply criticalBallCertificate_not_mem (P := ⟨325843287318005519745024, 1024753526782713011372032, 6678434726570384492724⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1535 : ∀ c : ℂ, ‖c - (⟨((69 / 256) : ℚ), ((219 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1535
  apply criticalBallCertificate_not_mem (P := ⟨325843287318005519745024, 1034198259748452301799424, 6678434726570384492724⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

end Submission.Obl.characteristic_ray_cover_first_quadrant_low
