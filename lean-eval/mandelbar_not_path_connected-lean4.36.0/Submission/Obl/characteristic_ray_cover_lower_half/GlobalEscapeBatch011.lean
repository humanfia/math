import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_lower_half.CriticalBallCertificate
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalEscapeData011

open Complex Set Filter Topology Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.characteristic_ray_cover_lower_half

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalEscape1408 : ∀ c : ℂ, ‖c - (⟨((31697 / 32768) : ℚ), ((-55171 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1408
  apply criticalBallCertificate_not_mem (P := ⟨1169412893808743315144704, -2035450634581259344412672, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1409 : ∀ c : ℂ, ‖c - (⟨((31699 / 32768) : ℚ), ((-55171 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1409
  apply criticalBallCertificate_not_mem (P := ⟨1169486680785038153351168, -2035450634581259344412672, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1410 : ∀ c : ℂ, ‖c - (⟨((63397 / 65536) : ℚ), ((-55169 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((41248173712355948589 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1410
  apply criticalBallCertificate_not_mem (P := ⟨1169468234040964443799552, -2035376847604964506206208, 41248173712355948589⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1411 : ∀ c : ℂ, ‖c - (⟨((63399 / 65536) : ℚ), ((-55169 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((41248173712355948589 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1411
  apply criticalBallCertificate_not_mem (P := ⟨1169505127529111862902784, -2035376847604964506206208, 41248173712355948589⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1412 : ∀ c : ℂ, ‖c - (⟨((31701 / 32768) : ℚ), ((-55175 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1412
  apply criticalBallCertificate_not_mem (P := ⟨1169560467761332991557632, -2035598208533849020825600, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1413 : ∀ c : ℂ, ‖c - (⟨((31701 / 32768) : ℚ), ((-55173 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1413
  apply criticalBallCertificate_not_mem (P := ⟨1169560467761332991557632, -2035524421557554182619136, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1414 : ∀ c : ℂ, ‖c - (⟨((31703 / 32768) : ℚ), ((-55175 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1414
  apply criticalBallCertificate_not_mem (P := ⟨1169634254737627829764096, -2035598208533849020825600, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1415 : ∀ c : ℂ, ‖c - (⟨((31703 / 32768) : ℚ), ((-55173 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1415
  apply criticalBallCertificate_not_mem (P := ⟨1169634254737627829764096, -2035524421557554182619136, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1416 : ∀ c : ℂ, ‖c - (⟨((31701 / 32768) : ℚ), ((-55171 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1416
  apply criticalBallCertificate_not_mem (P := ⟨1169560467761332991557632, -2035450634581259344412672, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1417 : ∀ c : ℂ, ‖c - (⟨((63401 / 65536) : ℚ), ((-55169 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((41248173712355948589 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1417
  apply criticalBallCertificate_not_mem (P := ⟨1169542021017259282006016, -2035376847604964506206208, 41248173712355948589⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1418 : ∀ c : ℂ, ‖c - (⟨((63403 / 65536) : ℚ), ((-55169 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((41248173712355948589 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1418
  apply criticalBallCertificate_not_mem (P := ⟨1169578914505406701109248, -2035376847604964506206208, 41248173712355948589⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1419 : ∀ c : ℂ, ‖c - (⟨((31703 / 32768) : ℚ), ((-55171 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1419
  apply criticalBallCertificate_not_mem (P := ⟨1169634254737627829764096, -2035450634581259344412672, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1420 : ∀ c : ℂ, ‖c - (⟨((15853 / 16384) : ℚ), ((-27591 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1420
  apply criticalBallCertificate_not_mem (P := ⟨1169744935202070087073792, -2035856462950880954548224, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1421 : ∀ c : ℂ, ‖c - (⟨((15853 / 16384) : ℚ), ((-27589 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1421
  apply criticalBallCertificate_not_mem (P := ⟨1169744935202070087073792, -2035708888998291278135296, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1422 : ∀ c : ℂ, ‖c - (⟨((15855 / 16384) : ℚ), ((-27591 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1422
  apply criticalBallCertificate_not_mem (P := ⟨1169892509154659763486720, -2035856462950880954548224, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1423 : ∀ c : ℂ, ‖c - (⟨((15855 / 16384) : ℚ), ((-27589 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1423
  apply criticalBallCertificate_not_mem (P := ⟨1169892509154659763486720, -2035708888998291278135296, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1424 : ∀ c : ℂ, ‖c - (⟨((3965 / 4096) : ℚ), ((-6903 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1424
  apply criticalBallCertificate_not_mem (P := ⟨1170261444036133954519040, -2037405989453072556883968, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1425 : ∀ c : ℂ, ‖c - (⟨((1977 / 2048) : ℚ), ((-3447 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1425
  apply criticalBallCertificate_not_mem (P := ⟨1167014817079161073434624, -2034749658306458381451264, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1426 : ∀ c : ℂ, ‖c - (⟨((3957 / 4096) : ℚ), ((-6895 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1426
  apply criticalBallCertificate_not_mem (P := ⟨1167900260794699131912192, -2035044806211637734277120, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1427 : ∀ c : ℂ, ‖c - (⟨((3957 / 4096) : ℚ), ((-6893 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1427
  apply criticalBallCertificate_not_mem (P := ⟨1167900260794699131912192, -2034454510401279028625408, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1428 : ∀ c : ℂ, ‖c - (⟨((7921 / 8192) : ℚ), ((-13791 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1428
  apply criticalBallCertificate_not_mem (P := ⟨1168933278462826866802688, -2035192380164227410690048, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1429 : ∀ c : ℂ, ‖c - (⟨((15845 / 16384) : ℚ), ((-27583 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1429
  apply criticalBallCertificate_not_mem (P := ⟨1169154639391711381422080, -2035266167140522248896512, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1430 : ∀ c : ℂ, ‖c - (⟨((126789 / 131072) : ℚ), ((-220659 / 131072) : ℚ)⟩ : ℂ)‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1430
  apply criticalBallCertificate_not_mem (P := ⟨1169422117180780169920512, -2035220050280337975017472, 13043817825332782214⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1431 : ∀ c : ℂ, ‖c - (⟨((126791 / 131072) : ℚ), ((-220659 / 131072) : ℚ)⟩ : ℂ)‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1431
  apply criticalBallCertificate_not_mem (P := ⟨1169440563924853879472128, -2035220050280337975017472, 13043817825332782214⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1432 : ∀ c : ℂ, ‖c - (⟨((126791 / 131072) : ℚ), ((-220657 / 131072) : ℚ)⟩ : ℂ)‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1432
  apply criticalBallCertificate_not_mem (P := ⟨1169440563924853879472128, -2035201603536264265465856, 13043817825332782214⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1433 : ∀ c : ℂ, ‖c - (⟨((63397 / 65536) : ℚ), ((-110335 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1433
  apply criticalBallCertificate_not_mem (P := ⟨1169468234040964443799552, -2035321507372743377551360, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1434 : ∀ c : ℂ, ‖c - (⟨((63397 / 65536) : ℚ), ((-110333 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1434
  apply criticalBallCertificate_not_mem (P := ⟨1169468234040964443799552, -2035284613884595958448128, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1435 : ∀ c : ℂ, ‖c - (⟨((63399 / 65536) : ℚ), ((-110335 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1435
  apply criticalBallCertificate_not_mem (P := ⟨1169505127529111862902784, -2035321507372743377551360, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1436 : ∀ c : ℂ, ‖c - (⟨((63399 / 65536) : ℚ), ((-110333 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1436
  apply criticalBallCertificate_not_mem (P := ⟨1169505127529111862902784, -2035284613884595958448128, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1437 : ∀ c : ℂ, ‖c - (⟨((126793 / 131072) : ℚ), ((-110331 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((20624086856177974295 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1437
  apply criticalBallCertificate_not_mem (P := ⟨1169459010668927589023744, -2035247720396448539344896, 20624086856177974295⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1438 : ∀ c : ℂ, ‖c - (⟨((126795 / 131072) : ℚ), ((-110331 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((20624086856177974295 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1438
  apply criticalBallCertificate_not_mem (P := ⟨1169477457413001298575360, -2035247720396448539344896, 20624086856177974295⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1439 : ∀ c : ℂ, ‖c - (⟨((126793 / 131072) : ℚ), ((-220659 / 131072) : ℚ)⟩ : ℂ)‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1439
  apply criticalBallCertificate_not_mem (P := ⟨1169459010668927589023744, -2035220050280337975017472, 13043817825332782214⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1440 : ∀ c : ℂ, ‖c - (⟨((126793 / 131072) : ℚ), ((-220657 / 131072) : ℚ)⟩ : ℂ)‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1440
  apply criticalBallCertificate_not_mem (P := ⟨1169459010668927589023744, -2035201603536264265465856, 13043817825332782214⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1441 : ∀ c : ℂ, ‖c - (⟨((126795 / 131072) : ℚ), ((-110329 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((20624086856177974295 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1441
  apply criticalBallCertificate_not_mem (P := ⟨1169477457413001298575360, -2035210826908301120241664, 20624086856177974295⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1442 : ∀ c : ℂ, ‖c - (⟨((63399 / 65536) : ℚ), ((-110331 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1442
  apply criticalBallCertificate_not_mem (P := ⟨1169505127529111862902784, -2035247720396448539344896, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1443 : ∀ c : ℂ, ‖c - (⟨((253581 / 262144) : ℚ), ((-220655 / 131072) : ℚ)⟩ : ℂ)‖ ≤ ((2578010857022246787 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1443
  apply criticalBallCertificate_not_mem (P := ⟨1169435952238835452084224, -2035183156792190555914240, 10312043428088987148⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1444 : ∀ c : ℂ, ‖c - (⟨((253583 / 262144) : ℚ), ((-220655 / 131072) : ℚ)⟩ : ℂ)‖ ≤ ((2578010857022246787 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1444
  apply criticalBallCertificate_not_mem (P := ⟨1169445175610872306860032, -2035183156792190555914240, 10312043428088987148⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1445 : ∀ c : ℂ, ‖c - (⟨((2053 / 2048) : ℚ), ((-3545 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1445
  apply criticalBallCertificate_not_mem (P := ⟨1211877298666422702964736, -2092598647721611535319040, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1446 : ∀ c : ℂ, ‖c - (⟨((4097 / 4096) : ℚ), ((-7085 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1446
  apply criticalBallCertificate_not_mem (P := ⟨1209220967519808527532032, -2091122908195714771189760, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1447 : ∀ c : ℂ, ‖c - (⟨((4099 / 4096) : ℚ), ((-3543 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((10312043428088987147 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1447
  apply criticalBallCertificate_not_mem (P := ⟨1209811263330167233183744, -2091418056100894124015616, 659970779397695177408⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1448 : ∀ c : ℂ, ‖c - (⟨((4097 / 4096) : ℚ), ((-3541 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((10312043428088987147 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1448
  apply criticalBallCertificate_not_mem (P := ⟨1209220967519808527532032, -2090237464480176712712192, 659970779397695177408⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1449 : ∀ c : ℂ, ‖c - (⟨((4099 / 4096) : ℚ), ((-3541 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((10312043428088987147 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1449
  apply criticalBallCertificate_not_mem (P := ⟨1209811263330167233183744, -2090237464480176712712192, 659970779397695177408⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1450 : ∀ c : ℂ, ‖c - (⟨((2051 / 2048) : ℚ), ((-3543 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1450
  apply criticalBallCertificate_not_mem (P := ⟨1210696707045705291661312, -2091418056100894124015616, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1451 : ∀ c : ℂ, ‖c - (⟨((2051 / 2048) : ℚ), ((-3541 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1451
  apply criticalBallCertificate_not_mem (P := ⟨1210696707045705291661312, -2090237464480176712712192, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1452 : ∀ c : ℂ, ‖c - (⟨((2049 / 2048) : ℚ), ((-3539 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1452
  apply criticalBallCertificate_not_mem (P := ⟨1209516115424987880357888, -2089056872859459301408768, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1453 : ∀ c : ℂ, ‖c - (⟨((2049 / 2048) : ℚ), ((-3537 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1453
  apply criticalBallCertificate_not_mem (P := ⟨1209516115424987880357888, -2087876281238741890105344, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1454 : ∀ c : ℂ, ‖c - (⟨((2051 / 2048) : ℚ), ((-3539 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1454
  apply criticalBallCertificate_not_mem (P := ⟨1210696707045705291661312, -2089056872859459301408768, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1455 : ∀ c : ℂ, ‖c - (⟨((2051 / 2048) : ℚ), ((-3537 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1455
  apply criticalBallCertificate_not_mem (P := ⟨1210696707045705291661312, -2087876281238741890105344, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1456 : ∀ c : ℂ, ‖c - (⟨((2053 / 2048) : ℚ), ((-3543 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1456
  apply criticalBallCertificate_not_mem (P := ⟨1211877298666422702964736, -2091418056100894124015616, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1457 : ∀ c : ℂ, ‖c - (⟨((2053 / 2048) : ℚ), ((-3541 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1457
  apply criticalBallCertificate_not_mem (P := ⟨1211877298666422702964736, -2090237464480176712712192, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1458 : ∀ c : ℂ, ‖c - (⟨((2055 / 2048) : ℚ), ((-1771 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((659970779397695177407 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1458
  apply criticalBallCertificate_not_mem (P := ⟨1213057890287140114268160, -2090827760290535418363904, 1319941558795390354814⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1459 : ∀ c : ℂ, ‖c - (⟨((1027 / 1024) : ℚ), ((-1769 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1459
  apply criticalBallCertificate_not_mem (P := ⟨1212467594476781408616448, -2088466577049100595757056, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1460 : ∀ c : ℂ, ‖c - (⟨((1029 / 1024) : ℚ), ((-1771 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1460
  apply criticalBallCertificate_not_mem (P := ⟨1214828777718216231223296, -2090827760290535418363904, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1461 : ∀ c : ℂ, ‖c - (⟨((1029 / 1024) : ℚ), ((-1769 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1461
  apply criticalBallCertificate_not_mem (P := ⟨1214828777718216231223296, -2088466577049100595757056, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1462 : ∀ c : ℂ, ‖c - (⟨((1031 / 1024) : ℚ), ((-885 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((2639883117590780709627 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1462
  apply criticalBallCertificate_not_mem (P := ⟨1217189960959651053830144, -2089647168669818007060480, 2639883117590780709627⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1463 : ∀ c : ℂ, ‖c - (⟨((515 / 512) : ℚ), ((-883 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1463
  apply criticalBallCertificate_not_mem (P := ⟨1216009369338933642526720, -2084924802186948361846784, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1464 : ∀ c : ℂ, ‖c - (⟨((515 / 512) : ℚ), ((-881 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1464
  apply criticalBallCertificate_not_mem (P := ⟨1216009369338933642526720, -2080202435704078716633088, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1465 : ∀ c : ℂ, ‖c - (⟨((517 / 512) : ℚ), ((-885 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1465
  apply criticalBallCertificate_not_mem (P := ⟨1220731735821803287740416, -2089647168669818007060480, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1466 : ∀ c : ℂ, ‖c - (⟨((11 / 8) : ℚ), ((-11 / 8) : ℚ)⟩ : ℂ)‖ ≤ ((213709911250252303767137 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1466
  apply criticalBallCertificate_not_mem (P := ⟨1662273001970115115220992, -1662273001970115115220992, 213709911250252303767137⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1467 : ∀ c : ℂ, ‖c - (⟨((11 / 8) : ℚ), ((-9 / 8) : ℚ)⟩ : ℂ)‖ ≤ ((213709911250252303767137 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1467
  apply criticalBallCertificate_not_mem (P := ⟨1662273001970115115220992, -1360041547066457821544448, 213709911250252303767137⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1468 : ∀ c : ℂ, ‖c - (⟨((7 / 4) : ℚ), ((-5 / 4) : ℚ)⟩ : ℂ)‖ ≤ ((6678434726570384492723 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1468
  apply criticalBallCertificate_not_mem (P := ⟨2115620184325601055735808, -1511157274518286468382720, 427419822500504607534272⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1469 : ∀ c : ℂ, ‖c - (⟨((9 / 8) : ℚ), ((-5 / 8) : ℚ)⟩ : ℂ)‖ ≤ ((213709911250252303767137 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1469
  apply criticalBallCertificate_not_mem (P := ⟨1360041547066457821544448, -755578637259143234191360, 213709911250252303767137⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1470 : ∀ c : ℂ, ‖c - (⟨((11 / 8) : ℚ), ((-7 / 8) : ℚ)⟩ : ℂ)‖ ≤ ((213709911250252303767137 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1470
  apply criticalBallCertificate_not_mem (P := ⟨1662273001970115115220992, -1057810092162800527867904, 213709911250252303767137⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1471 : ∀ c : ℂ, ‖c - (⟨((11 / 8) : ℚ), ((-5 / 8) : ℚ)⟩ : ℂ)‖ ≤ ((213709911250252303767137 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1471
  apply criticalBallCertificate_not_mem (P := ⟨1662273001970115115220992, -755578637259143234191360, 213709911250252303767137⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1472 : ∀ c : ℂ, ‖c - (⟨((9 / 8) : ℚ), ((-3 / 8) : ℚ)⟩ : ℂ)‖ ≤ ((213709911250252303767137 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1472
  apply criticalBallCertificate_not_mem (P := ⟨1360041547066457821544448, -453347182355485940514816, 213709911250252303767137⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1473 : ∀ c : ℂ, ‖c - (⟨((9 / 8) : ℚ), ((-1 / 8) : ℚ)⟩ : ℂ)‖ ≤ ((213709911250252303767137 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1473
  apply criticalBallCertificate_not_mem (P := ⟨1360041547066457821544448, -151115727451828646838272, 213709911250252303767137⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1474 : ∀ c : ℂ, ‖c - (⟨((11 / 8) : ℚ), ((-1 / 4) : ℚ)⟩ : ℂ)‖ ≤ ((337905039051619930832105 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1474
  apply criticalBallCertificate_not_mem (P := ⟨1662273001970115115220992, -302231454903657293676544, 337905039051619930832105⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1475 : ∀ c : ℂ, ‖c - (⟨((7 / 4) : ℚ), ((-3 / 4) : ℚ)⟩ : ℂ)‖ ≤ ((6678434726570384492723 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1475
  apply criticalBallCertificate_not_mem (P := ⟨2115620184325601055735808, -906694364710971881029632, 427419822500504607534272⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1476 : ∀ c : ℂ, ‖c - (⟨((7 / 4) : ℚ), ((-1 / 4) : ℚ)⟩ : ℂ)‖ ≤ ((6678434726570384492723 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1476
  apply criticalBallCertificate_not_mem (P := ⟨2115620184325601055735808, -302231454903657293676544, 427419822500504607534272⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

end Submission.Obl.characteristic_ray_cover_lower_half
