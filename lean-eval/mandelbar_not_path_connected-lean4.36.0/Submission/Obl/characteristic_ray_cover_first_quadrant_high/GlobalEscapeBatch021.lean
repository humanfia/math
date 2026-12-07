import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_first_quadrant_high.CriticalBallCertificate
import Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalEscapeData021

open Complex Set Filter Topology Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.characteristic_ray_cover_first_quadrant_high

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalEscape2688 : ∀ c : ℂ, ‖c - (⟨((63 / 64) : ℚ), ((97 / 64) : ℚ)⟩ : ℂ)‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2688
  apply criticalBallCertificate_not_mem (P := ⟨1190036353683150593851392, 1832278195353422342914048, 26713738906281537970893⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2689 : ∀ c : ℂ, ‖c - (⟨((113 / 128) : ℚ), ((209 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2689
  apply criticalBallCertificate_not_mem (P := ⟨1067254825128539818295296, 1973949189839511699324928, 13356869453140768985447⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2690 : ∀ c : ℂ, ‖c - (⟨((113 / 128) : ℚ), ((211 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2690
  apply criticalBallCertificate_not_mem (P := ⟨1067254825128539818295296, 1992838655770990280179712, 13356869453140768985447⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2691 : ∀ c : ℂ, ‖c - (⟨((229 / 256) : ℚ), ((211 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((10559532470363122838505 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2691
  apply criticalBallCertificate_not_mem (P := ⟨1081421924577148753936384, 1992838655770990280179712, 10559532470363122838505⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2692 : ∀ c : ℂ, ‖c - (⟨((231 / 256) : ℚ), ((211 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((10559532470363122838505 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2692
  apply criticalBallCertificate_not_mem (P := ⟨1090866657542888044363776, 1992838655770990280179712, 10559532470363122838505⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2693 : ∀ c : ℂ, ‖c - (⟨((113 / 128) : ℚ), ((107 / 64) : ℚ)⟩ : ℂ)‖ ≤ ((1319941558795390354813 / 75557863725914323419136) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2693
  apply criticalBallCertificate_not_mem (P := ⟨1067254825128539818295296, 2021172854668208151461888, 21119064940726245677008⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2694 : ∀ c : ℂ, ‖c - (⟨((115 / 128) : ℚ), ((213 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2694
  apply criticalBallCertificate_not_mem (P := ⟨1086144291060018399150080, 2011728121702468861034496, 13356869453140768985447⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2695 : ∀ c : ℂ, ‖c - (⟨((115 / 128) : ℚ), ((215 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2695
  apply criticalBallCertificate_not_mem (P := ⟨1086144291060018399150080, 2030617587633947441889280, 13356869453140768985447⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2696 : ∀ c : ℂ, ‖c - (⟨((233 / 256) : ℚ), ((417 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2696
  apply criticalBallCertificate_not_mem (P := ⟨1100311390508627334791168, 1969226823356642054111232, 6678434726570384492724⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2697 : ∀ c : ℂ, ‖c - (⟨((233 / 256) : ℚ), ((419 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2697
  apply criticalBallCertificate_not_mem (P := ⟨1100311390508627334791168, 1978671556322381344538624, 6678434726570384492724⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2698 : ∀ c : ℂ, ‖c - (⟨((235 / 256) : ℚ), ((419 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2698
  apply criticalBallCertificate_not_mem (P := ⟨1109756123474366625218560, 1978671556322381344538624, 6678434726570384492724⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2699 : ∀ c : ℂ, ‖c - (⟨((233 / 256) : ℚ), ((421 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2699
  apply criticalBallCertificate_not_mem (P := ⟨1100311390508627334791168, 1988116289288120634966016, 6678434726570384492724⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2700 : ∀ c : ℂ, ‖c - (⟨((233 / 256) : ℚ), ((423 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2700
  apply criticalBallCertificate_not_mem (P := ⟨1100311390508627334791168, 1997561022253859925393408, 6678434726570384492724⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2701 : ∀ c : ℂ, ‖c - (⟨((235 / 256) : ℚ), ((421 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2701
  apply criticalBallCertificate_not_mem (P := ⟨1109756123474366625218560, 1988116289288120634966016, 6678434726570384492724⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2702 : ∀ c : ℂ, ‖c - (⟨((235 / 256) : ℚ), ((423 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2702
  apply criticalBallCertificate_not_mem (P := ⟨1109756123474366625218560, 1997561022253859925393408, 6678434726570384492724⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2703 : ∀ c : ℂ, ‖c - (⟨((473 / 512) : ℚ), ((833 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2703
  apply criticalBallCertificate_not_mem (P := ⟨1116839673198671093039104, 1966865640115207231504384, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2704 : ∀ c : ℂ, ‖c - (⟨((473 / 512) : ℚ), ((835 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2704
  apply criticalBallCertificate_not_mem (P := ⟨1116839673198671093039104, 1971588006598076876718080, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2705 : ∀ c : ℂ, ‖c - (⟨((949 / 1024) : ℚ), ((835 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((2639883117590780709627 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2705
  apply criticalBallCertificate_not_mem (P := ⟨1120381448060823326949376, 1971588006598076876718080, 2639883117590780709627⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2706 : ∀ c : ℂ, ‖c - (⟨((951 / 1024) : ℚ), ((835 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((2639883117590780709627 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2706
  apply criticalBallCertificate_not_mem (P := ⟨1122742631302258149556224, 1971588006598076876718080, 2639883117590780709627⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2707 : ∀ c : ℂ, ‖c - (⟨((473 / 512) : ℚ), ((419 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((5279766235181561419253 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2707
  apply criticalBallCertificate_not_mem (P := ⟨1116839673198671093039104, 1978671556322381344538624, 5279766235181561419253⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2708 : ∀ c : ℂ, ‖c - (⟨((475 / 512) : ℚ), ((837 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2708
  apply criticalBallCertificate_not_mem (P := ⟨1121562039681540738252800, 1976310373080946521931776, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2709 : ∀ c : ℂ, ‖c - (⟨((475 / 512) : ℚ), ((839 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2709
  apply criticalBallCertificate_not_mem (P := ⟨1121562039681540738252800, 1981032739563816167145472, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2710 : ∀ c : ℂ, ‖c - (⟨((953 / 1024) : ℚ), ((1669 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2710
  apply criticalBallCertificate_not_mem (P := ⟨1125103814543692972163072, 1970407414977359465414656, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2711 : ∀ c : ℂ, ‖c - (⟨((953 / 1024) : ℚ), ((1671 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2711
  apply criticalBallCertificate_not_mem (P := ⟨1125103814543692972163072, 1972768598218794288021504, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2712 : ∀ c : ℂ, ‖c - (⟨((955 / 1024) : ℚ), ((1669 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2712
  apply criticalBallCertificate_not_mem (P := ⟨1127464997785127794769920, 1970407414977359465414656, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2713 : ∀ c : ℂ, ‖c - (⟨((955 / 1024) : ℚ), ((1671 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2713
  apply criticalBallCertificate_not_mem (P := ⟨1127464997785127794769920, 1972768598218794288021504, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2714 : ∀ c : ℂ, ‖c - (⟨((1913 / 2048) : ℚ), ((1669 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((659970779397695177407 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2714
  apply criticalBallCertificate_not_mem (P := ⟨1129235885216203911725056, 1970407414977359465414656, 1319941558795390354814⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2715 : ∀ c : ℂ, ‖c - (⟨((1915 / 2048) : ℚ), ((1669 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((659970779397695177407 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2715
  apply criticalBallCertificate_not_mem (P := ⟨1130416476836921323028480, 1970407414977359465414656, 1319941558795390354814⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2716 : ∀ c : ℂ, ‖c - (⟨((957 / 1024) : ℚ), ((1671 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2716
  apply criticalBallCertificate_not_mem (P := ⟨1129826181026562617376768, 1972768598218794288021504, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2717 : ∀ c : ℂ, ‖c - (⟨((1917 / 2048) : ℚ), ((3337 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2717
  apply criticalBallCertificate_not_mem (P := ⟨1131597068457638734331904, 1969817119167000759762944, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2718 : ∀ c : ℂ, ‖c - (⟨((1917 / 2048) : ℚ), ((3339 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2718
  apply criticalBallCertificate_not_mem (P := ⟨1131597068457638734331904, 1970997710787718171066368, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2719 : ∀ c : ℂ, ‖c - (⟨((1919 / 2048) : ℚ), ((3339 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2719
  apply criticalBallCertificate_not_mem (P := ⟨1132777660078356145635328, 1970997710787718171066368, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2720 : ∀ c : ℂ, ‖c - (⟨((1917 / 2048) : ℚ), ((1671 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((659970779397695177407 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2720
  apply criticalBallCertificate_not_mem (P := ⟨1131597068457638734331904, 1972768598218794288021504, 1319941558795390354814⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2721 : ∀ c : ℂ, ‖c - (⟨((1919 / 2048) : ℚ), ((3341 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2721
  apply criticalBallCertificate_not_mem (P := ⟨1132777660078356145635328, 1972178302408435582369792, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2722 : ∀ c : ℂ, ‖c - (⟨((1919 / 2048) : ℚ), ((3343 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2722
  apply criticalBallCertificate_not_mem (P := ⟨1132777660078356145635328, 1973358894029152993673216, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2723 : ∀ c : ℂ, ‖c - (⟨((953 / 1024) : ℚ), ((837 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((2639883117590780709627 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2723
  apply criticalBallCertificate_not_mem (P := ⟨1125103814543692972163072, 1976310373080946521931776, 2639883117590780709627⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2724 : ∀ c : ℂ, ‖c - (⟨((955 / 1024) : ℚ), ((1673 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2724
  apply criticalBallCertificate_not_mem (P := ⟨1127464997785127794769920, 1975129781460229110628352, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2725 : ∀ c : ℂ, ‖c - (⟨((955 / 1024) : ℚ), ((1675 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2725
  apply criticalBallCertificate_not_mem (P := ⟨1127464997785127794769920, 1977490964701663933235200, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2726 : ∀ c : ℂ, ‖c - (⟨((953 / 1024) : ℚ), ((839 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((2639883117590780709627 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2726
  apply criticalBallCertificate_not_mem (P := ⟨1125103814543692972163072, 1981032739563816167145472, 2639883117590780709627⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2727 : ∀ c : ℂ, ‖c - (⟨((955 / 1024) : ℚ), ((839 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((2639883117590780709627 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2727
  apply criticalBallCertificate_not_mem (P := ⟨1127464997785127794769920, 1981032739563816167145472, 2639883117590780709627⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2728 : ∀ c : ℂ, ‖c - (⟨((957 / 1024) : ℚ), ((1673 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2728
  apply criticalBallCertificate_not_mem (P := ⟨1129826181026562617376768, 1975129781460229110628352, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2729 : ∀ c : ℂ, ‖c - (⟨((957 / 1024) : ℚ), ((1675 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2729
  apply criticalBallCertificate_not_mem (P := ⟨1129826181026562617376768, 1977490964701663933235200, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2730 : ∀ c : ℂ, ‖c - (⟨((959 / 1024) : ℚ), ((1673 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2730
  apply criticalBallCertificate_not_mem (P := ⟨1132187364267997439983616, 1975129781460229110628352, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2731 : ∀ c : ℂ, ‖c - (⟨((959 / 1024) : ℚ), ((1675 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2731
  apply criticalBallCertificate_not_mem (P := ⟨1132187364267997439983616, 1977490964701663933235200, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2732 : ∀ c : ℂ, ‖c - (⟨((957 / 1024) : ℚ), ((1677 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2732
  apply criticalBallCertificate_not_mem (P := ⟨1129826181026562617376768, 1979852147943098755842048, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2733 : ∀ c : ℂ, ‖c - (⟨((957 / 1024) : ℚ), ((1679 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2733
  apply criticalBallCertificate_not_mem (P := ⟨1129826181026562617376768, 1982213331184533578448896, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2734 : ∀ c : ℂ, ‖c - (⟨((959 / 1024) : ℚ), ((1677 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2734
  apply criticalBallCertificate_not_mem (P := ⟨1132187364267997439983616, 1979852147943098755842048, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2735 : ∀ c : ℂ, ‖c - (⟨((959 / 1024) : ℚ), ((1679 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2735
  apply criticalBallCertificate_not_mem (P := ⟨1132187364267997439983616, 1982213331184533578448896, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2736 : ∀ c : ℂ, ‖c - (⟨((473 / 512) : ℚ), ((421 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((5279766235181561419253 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2736
  apply criticalBallCertificate_not_mem (P := ⟨1116839673198671093039104, 1988116289288120634966016, 5279766235181561419253⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2737 : ∀ c : ℂ, ‖c - (⟨((475 / 512) : ℚ), ((841 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2737
  apply criticalBallCertificate_not_mem (P := ⟨1121562039681540738252800, 1985755106046685812359168, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2738 : ∀ c : ℂ, ‖c - (⟨((475 / 512) : ℚ), ((843 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2738
  apply criticalBallCertificate_not_mem (P := ⟨1121562039681540738252800, 1990477472529555457572864, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2739 : ∀ c : ℂ, ‖c - (⟨((237 / 256) : ℚ), ((423 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2739
  apply criticalBallCertificate_not_mem (P := ⟨1119200856440105915645952, 1997561022253859925393408, 6678434726570384492724⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2740 : ∀ c : ℂ, ‖c - (⟨((477 / 512) : ℚ), ((841 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2740
  apply criticalBallCertificate_not_mem (P := ⟨1126284406164410383466496, 1985755106046685812359168, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2741 : ∀ c : ℂ, ‖c - (⟨((477 / 512) : ℚ), ((843 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2741
  apply criticalBallCertificate_not_mem (P := ⟨1126284406164410383466496, 1990477472529555457572864, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2742 : ∀ c : ℂ, ‖c - (⟨((479 / 512) : ℚ), ((843 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2742
  apply criticalBallCertificate_not_mem (P := ⟨1131006772647280028680192, 1990477472529555457572864, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2743 : ∀ c : ℂ, ‖c - (⟨((477 / 512) : ℚ), ((845 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2743
  apply criticalBallCertificate_not_mem (P := ⟨1126284406164410383466496, 1995199839012425102786560, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2744 : ∀ c : ℂ, ‖c - (⟨((477 / 512) : ℚ), ((847 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2744
  apply criticalBallCertificate_not_mem (P := ⟨1126284406164410383466496, 1999922205495294748000256, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2745 : ∀ c : ℂ, ‖c - (⟨((479 / 512) : ℚ), ((845 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2745
  apply criticalBallCertificate_not_mem (P := ⟨1131006772647280028680192, 1995199839012425102786560, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2746 : ∀ c : ℂ, ‖c - (⟨((479 / 512) : ℚ), ((847 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2746
  apply criticalBallCertificate_not_mem (P := ⟨1131006772647280028680192, 1999922205495294748000256, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2747 : ∀ c : ℂ, ‖c - (⟨((233 / 256) : ℚ), ((213 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((10559532470363122838505 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2747
  apply criticalBallCertificate_not_mem (P := ⟨1100311390508627334791168, 2011728121702468861034496, 10559532470363122838505⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2748 : ∀ c : ℂ, ‖c - (⟨((235 / 256) : ℚ), ((425 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2748
  apply criticalBallCertificate_not_mem (P := ⟨1109756123474366625218560, 2007005755219599215820800, 6678434726570384492724⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2749 : ∀ c : ℂ, ‖c - (⟨((235 / 256) : ℚ), ((427 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2749
  apply criticalBallCertificate_not_mem (P := ⟨1109756123474366625218560, 2016450488185338506248192, 6678434726570384492724⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2750 : ∀ c : ℂ, ‖c - (⟨((117 / 128) : ℚ), ((215 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2750
  apply criticalBallCertificate_not_mem (P := ⟨1105033756991496980004864, 2030617587633947441889280, 13356869453140768985447⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2751 : ∀ c : ℂ, ‖c - (⟨((237 / 256) : ℚ), ((425 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2751
  apply criticalBallCertificate_not_mem (P := ⟨1119200856440105915645952, 2007005755219599215820800, 6678434726570384492724⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2752 : ∀ c : ℂ, ‖c - (⟨((237 / 256) : ℚ), ((427 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2752
  apply criticalBallCertificate_not_mem (P := ⟨1119200856440105915645952, 2016450488185338506248192, 6678434726570384492724⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2753 : ∀ c : ℂ, ‖c - (⟨((239 / 256) : ℚ), ((427 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2753
  apply criticalBallCertificate_not_mem (P := ⟨1128645589405845206073344, 2016450488185338506248192, 6678434726570384492724⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2754 : ∀ c : ℂ, ‖c - (⟨((57 / 64) : ℚ), ((109 / 64) : ℚ)⟩ : ℂ)‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2754
  apply criticalBallCertificate_not_mem (P := ⟨1076699558094279108722688, 2058951786531165313171456, 26713738906281537970893⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2755 : ∀ c : ℂ, ‖c - (⟨((57 / 64) : ℚ), ((111 / 64) : ℚ)⟩ : ℂ)‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2755
  apply criticalBallCertificate_not_mem (P := ⟨1076699558094279108722688, 2096730718394122474881024, 26713738906281537970893⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2756 : ∀ c : ℂ, ‖c - (⟨((117 / 128) : ℚ), ((217 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2756
  apply criticalBallCertificate_not_mem (P := ⟨1105033756991496980004864, 2049507053565426022744064, 13356869453140768985447⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2757 : ∀ c : ℂ, ‖c - (⟨((117 / 128) : ℚ), ((219 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2757
  apply criticalBallCertificate_not_mem (P := ⟨1105033756991496980004864, 2068396519496904603598848, 13356869453140768985447⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2758 : ∀ c : ℂ, ‖c - (⟨((119 / 128) : ℚ), ((217 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2758
  apply criticalBallCertificate_not_mem (P := ⟨1123923222922975560859648, 2049507053565426022744064, 13356869453140768985447⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2759 : ∀ c : ℂ, ‖c - (⟨((119 / 128) : ℚ), ((219 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2759
  apply criticalBallCertificate_not_mem (P := ⟨1123923222922975560859648, 2068396519496904603598848, 13356869453140768985447⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2760 : ∀ c : ℂ, ‖c - (⟨((117 / 128) : ℚ), ((111 / 64) : ℚ)⟩ : ℂ)‖ ≤ ((1319941558795390354813 / 75557863725914323419136) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2760
  apply criticalBallCertificate_not_mem (P := ⟨1105033756991496980004864, 2096730718394122474881024, 21119064940726245677008⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2761 : ∀ c : ℂ, ‖c - (⟨((119 / 128) : ℚ), ((111 / 64) : ℚ)⟩ : ℂ)‖ ≤ ((1319941558795390354813 / 75557863725914323419136) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2761
  apply criticalBallCertificate_not_mem (P := ⟨1123923222922975560859648, 2096730718394122474881024, 21119064940726245677008⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2762 : ∀ c : ℂ, ‖c - (⟨((3841 / 4096) : ℚ), ((6673 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2762
  apply criticalBallCertificate_not_mem (P := ⟨1133663103793894204112896, 1969521971261821406937088, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2763 : ∀ c : ℂ, ‖c - (⟨((3841 / 4096) : ℚ), ((6675 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2763
  apply criticalBallCertificate_not_mem (P := ⟨1133663103793894204112896, 1970112267072180112588800, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2764 : ∀ c : ℂ, ‖c - (⟨((3843 / 4096) : ℚ), ((6673 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2764
  apply criticalBallCertificate_not_mem (P := ⟨1134253399604252909764608, 1969521971261821406937088, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2765 : ∀ c : ℂ, ‖c - (⟨((3843 / 4096) : ℚ), ((6675 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2765
  apply criticalBallCertificate_not_mem (P := ⟨1134253399604252909764608, 1970112267072180112588800, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2766 : ∀ c : ℂ, ‖c - (⟨((3841 / 4096) : ℚ), ((3339 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((10312043428088987147 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2766
  apply criticalBallCertificate_not_mem (P := ⟨1133663103793894204112896, 1970997710787718171066368, 659970779397695177408⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2767 : ∀ c : ℂ, ‖c - (⟨((3843 / 4096) : ℚ), ((6677 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2767
  apply criticalBallCertificate_not_mem (P := ⟨1134253399604252909764608, 1970702562882538818240512, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2768 : ∀ c : ℂ, ‖c - (⟨((3843 / 4096) : ℚ), ((6679 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2768
  apply criticalBallCertificate_not_mem (P := ⟨1134253399604252909764608, 1971292858692897523892224, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2769 : ∀ c : ℂ, ‖c - (⟨((3845 / 4096) : ℚ), ((6675 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2769
  apply criticalBallCertificate_not_mem (P := ⟨1134843695414611615416320, 1970112267072180112588800, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2770 : ∀ c : ℂ, ‖c - (⟨((7693 / 8192) : ℚ), ((6675 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2770
  apply criticalBallCertificate_not_mem (P := ⟨1135286417272380644655104, 1970112267072180112588800, 329985389698847588705⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2771 : ∀ c : ℂ, ‖c - (⟨((7695 / 8192) : ℚ), ((13349 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2771
  apply criticalBallCertificate_not_mem (P := ⟨1135581565177559997480960, 1969964693119590436175872, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2772 : ∀ c : ℂ, ‖c - (⟨((7695 / 8192) : ℚ), ((13351 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2772
  apply criticalBallCertificate_not_mem (P := ⟨1135581565177559997480960, 1970259841024769789001728, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2773 : ∀ c : ℂ, ‖c - (⟨((3845 / 4096) : ℚ), ((6677 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2773
  apply criticalBallCertificate_not_mem (P := ⟨1134843695414611615416320, 1970702562882538818240512, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2774 : ∀ c : ℂ, ‖c - (⟨((3845 / 4096) : ℚ), ((6679 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2774
  apply criticalBallCertificate_not_mem (P := ⟨1134843695414611615416320, 1971292858692897523892224, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2775 : ∀ c : ℂ, ‖c - (⟨((7693 / 8192) : ℚ), ((6677 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2775
  apply criticalBallCertificate_not_mem (P := ⟨1135286417272380644655104, 1970702562882538818240512, 329985389698847588705⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2776 : ∀ c : ℂ, ‖c - (⟨((7695 / 8192) : ℚ), ((6677 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2776
  apply criticalBallCertificate_not_mem (P := ⟨1135581565177559997480960, 1970702562882538818240512, 329985389698847588705⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2777 : ∀ c : ℂ, ‖c - (⟨((3847 / 4096) : ℚ), ((6679 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2777
  apply criticalBallCertificate_not_mem (P := ⟨1135433991224970321068032, 1971292858692897523892224, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2778 : ∀ c : ℂ, ‖c - (⟨((1921 / 2048) : ℚ), ((3341 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2778
  apply criticalBallCertificate_not_mem (P := ⟨1133958251699073556938752, 1972178302408435582369792, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2779 : ∀ c : ℂ, ‖c - (⟨((1921 / 2048) : ℚ), ((3343 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2779
  apply criticalBallCertificate_not_mem (P := ⟨1133958251699073556938752, 1973358894029152993673216, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2780 : ∀ c : ℂ, ‖c - (⟨((3845 / 4096) : ℚ), ((3341 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((10312043428088987147 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2780
  apply criticalBallCertificate_not_mem (P := ⟨1134843695414611615416320, 1972178302408435582369792, 659970779397695177408⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2781 : ∀ c : ℂ, ‖c - (⟨((3847 / 4096) : ℚ), ((6681 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2781
  apply criticalBallCertificate_not_mem (P := ⟨1135433991224970321068032, 1971883154503256229543936, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2782 : ∀ c : ℂ, ‖c - (⟨((3847 / 4096) : ℚ), ((6683 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2782
  apply criticalBallCertificate_not_mem (P := ⟨1135433991224970321068032, 1972473450313614935195648, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2783 : ∀ c : ℂ, ‖c - (⟨((1923 / 2048) : ℚ), ((3343 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2783
  apply criticalBallCertificate_not_mem (P := ⟨1135138843319790968242176, 1973358894029152993673216, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2784 : ∀ c : ℂ, ‖c - (⟨((7697 / 8192) : ℚ), ((13349 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2784
  apply criticalBallCertificate_not_mem (P := ⟨1135876713082739350306816, 1969964693119590436175872, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2785 : ∀ c : ℂ, ‖c - (⟨((7697 / 8192) : ℚ), ((13351 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2785
  apply criticalBallCertificate_not_mem (P := ⟨1135876713082739350306816, 1970259841024769789001728, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2786 : ∀ c : ℂ, ‖c - (⟨((7699 / 8192) : ℚ), ((13349 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2786
  apply criticalBallCertificate_not_mem (P := ⟨1136171860987918703132672, 1969964693119590436175872, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2787 : ∀ c : ℂ, ‖c - (⟨((7699 / 8192) : ℚ), ((13351 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2787
  apply criticalBallCertificate_not_mem (P := ⟨1136171860987918703132672, 1970259841024769789001728, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2788 : ∀ c : ℂ, ‖c - (⟨((15401 / 16384) : ℚ), ((13351 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2788
  apply criticalBallCertificate_not_mem (P := ⟨1136393221916803217752064, 1970259841024769789001728, 164992694849423794353⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2789 : ∀ c : ℂ, ‖c - (⟨((15403 / 16384) : ℚ), ((13351 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2789
  apply criticalBallCertificate_not_mem (P := ⟨1136540795869392894164992, 1970259841024769789001728, 164992694849423794353⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2790 : ∀ c : ℂ, ‖c - (⟨((15405 / 16384) : ℚ), ((26701 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2790
  apply criticalBallCertificate_not_mem (P := ⟨1136688369821982570577920, 1970186054048474950795264, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2791 : ∀ c : ℂ, ‖c - (⟨((15405 / 16384) : ℚ), ((26703 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2791
  apply criticalBallCertificate_not_mem (P := ⟨1136688369821982570577920, 1970333628001064627208192, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2792 : ∀ c : ℂ, ‖c - (⟨((15407 / 16384) : ℚ), ((26703 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2792
  apply criticalBallCertificate_not_mem (P := ⟨1136835943774572246990848, 1970333628001064627208192, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2793 : ∀ c : ℂ, ‖c - (⟨((7697 / 8192) : ℚ), ((13353 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2793
  apply criticalBallCertificate_not_mem (P := ⟨1135876713082739350306816, 1970554988929949141827584, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2794 : ∀ c : ℂ, ‖c - (⟨((7697 / 8192) : ℚ), ((13355 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2794
  apply criticalBallCertificate_not_mem (P := ⟨1135876713082739350306816, 1970850136835128494653440, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2795 : ∀ c : ℂ, ‖c - (⟨((7699 / 8192) : ℚ), ((13353 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2795
  apply criticalBallCertificate_not_mem (P := ⟨1136171860987918703132672, 1970554988929949141827584, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2796 : ∀ c : ℂ, ‖c - (⟨((7699 / 8192) : ℚ), ((13355 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2796
  apply criticalBallCertificate_not_mem (P := ⟨1136171860987918703132672, 1970850136835128494653440, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2797 : ∀ c : ℂ, ‖c - (⟨((7697 / 8192) : ℚ), ((13357 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2797
  apply criticalBallCertificate_not_mem (P := ⟨1135876713082739350306816, 1971145284740307847479296, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2798 : ∀ c : ℂ, ‖c - (⟨((7697 / 8192) : ℚ), ((13359 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2798
  apply criticalBallCertificate_not_mem (P := ⟨1135876713082739350306816, 1971440432645487200305152, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2799 : ∀ c : ℂ, ‖c - (⟨((7699 / 8192) : ℚ), ((13357 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2799
  apply criticalBallCertificate_not_mem (P := ⟨1136171860987918703132672, 1971145284740307847479296, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2800 : ∀ c : ℂ, ‖c - (⟨((7699 / 8192) : ℚ), ((13359 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2800
  apply criticalBallCertificate_not_mem (P := ⟨1136171860987918703132672, 1971440432645487200305152, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2801 : ∀ c : ℂ, ‖c - (⟨((7701 / 8192) : ℚ), ((13353 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2801
  apply criticalBallCertificate_not_mem (P := ⟨1136467008893098055958528, 1970554988929949141827584, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2802 : ∀ c : ℂ, ‖c - (⟨((7701 / 8192) : ℚ), ((13355 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2802
  apply criticalBallCertificate_not_mem (P := ⟨1136467008893098055958528, 1970850136835128494653440, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2803 : ∀ c : ℂ, ‖c - (⟨((15405 / 16384) : ℚ), ((13353 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2803
  apply criticalBallCertificate_not_mem (P := ⟨1136688369821982570577920, 1970554988929949141827584, 164992694849423794353⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2804 : ∀ c : ℂ, ‖c - (⟨((15407 / 16384) : ℚ), ((13353 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2804
  apply criticalBallCertificate_not_mem (P := ⟨1136835943774572246990848, 1970554988929949141827584, 164992694849423794353⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2805 : ∀ c : ℂ, ‖c - (⟨((7703 / 8192) : ℚ), ((13355 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2805
  apply criticalBallCertificate_not_mem (P := ⟨1136762156798277408784384, 1970850136835128494653440, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2806 : ∀ c : ℂ, ‖c - (⟨((7701 / 8192) : ℚ), ((13357 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2806
  apply criticalBallCertificate_not_mem (P := ⟨1136467008893098055958528, 1971145284740307847479296, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2807 : ∀ c : ℂ, ‖c - (⟨((7701 / 8192) : ℚ), ((13359 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2807
  apply criticalBallCertificate_not_mem (P := ⟨1136467008893098055958528, 1971440432645487200305152, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2808 : ∀ c : ℂ, ‖c - (⟨((7703 / 8192) : ℚ), ((13357 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2808
  apply criticalBallCertificate_not_mem (P := ⟨1136762156798277408784384, 1971145284740307847479296, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2809 : ∀ c : ℂ, ‖c - (⟨((7703 / 8192) : ℚ), ((13359 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2809
  apply criticalBallCertificate_not_mem (P := ⟨1136762156798277408784384, 1971440432645487200305152, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2810 : ∀ c : ℂ, ‖c - (⟨((15409 / 16384) : ℚ), ((26705 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2810
  apply criticalBallCertificate_not_mem (P := ⟨1136983517727161923403776, 1970481201953654303621120, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2811 : ∀ c : ℂ, ‖c - (⟨((15409 / 16384) : ℚ), ((26707 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2811
  apply criticalBallCertificate_not_mem (P := ⟨1136983517727161923403776, 1970628775906243980034048, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2812 : ∀ c : ℂ, ‖c - (⟨((30821 / 32768) : ℚ), ((26705 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2812
  apply criticalBallCertificate_not_mem (P := ⟨1137094198191604180713472, 1970481201953654303621120, 82496347424711897177⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2813 : ∀ c : ℂ, ‖c - (⟨((30823 / 32768) : ℚ), ((53409 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2813
  apply criticalBallCertificate_not_mem (P := ⟨1137167985167899018919936, 1970444308465506884517888, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2814 : ∀ c : ℂ, ‖c - (⟨((30823 / 32768) : ℚ), ((53411 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2814
  apply criticalBallCertificate_not_mem (P := ⟨1137167985167899018919936, 1970518095441801722724352, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2815 : ∀ c : ℂ, ‖c - (⟨((15411 / 16384) : ℚ), ((26707 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2815
  apply criticalBallCertificate_not_mem (P := ⟨1137131091679751599816704, 1970628775906243980034048, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

end Submission.Obl.characteristic_ray_cover_first_quadrant_high
