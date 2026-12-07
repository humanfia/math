import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_first_quadrant_high.CriticalBallCertificate
import Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalEscapeData015

open Complex Set Filter Topology Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.characteristic_ray_cover_first_quadrant_high

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalEscape1995 : ∀ c : ℂ, ‖c - (⟨((1 / 16) : ℚ), ((17 / 16) : ℚ)⟩ : ℂ)‖ ≤ ((106854955625126151883569 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1995
  apply criticalBallCertificate_not_mem (P := ⟨75557863725914323419136, 1284483683340543498125312, 106854955625126151883569⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1996 : ∀ c : ℂ, ‖c - (⟨((1 / 16) : ℚ), ((19 / 16) : ℚ)⟩ : ℂ)‖ ≤ ((106854955625126151883569 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1996
  apply criticalBallCertificate_not_mem (P := ⟨75557863725914323419136, 1435599410792372144963584, 106854955625126151883569⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1997 : ∀ c : ℂ, ‖c - (⟨((5 / 32) : ℚ), ((33 / 32) : ℚ)⟩ : ℂ)‖ ≤ ((53427477812563075941785 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1997
  apply criticalBallCertificate_not_mem (P := ⟨188894659314785808547840, 1246704751477586336415744, 53427477812563075941785⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1998 : ∀ c : ℂ, ‖c - (⟨((5 / 32) : ℚ), ((35 / 32) : ℚ)⟩ : ℂ)‖ ≤ ((53427477812563075941785 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1998
  apply criticalBallCertificate_not_mem (P := ⟨188894659314785808547840, 1322262615203500659834880, 53427477812563075941785⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1999 : ∀ c : ℂ, ‖c - (⟨((7 / 32) : ℚ), ((35 / 32) : ℚ)⟩ : ℂ)‖ ≤ ((53427477812563075941785 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1999
  apply criticalBallCertificate_not_mem (P := ⟨264452523040700131966976, 1322262615203500659834880, 53427477812563075941785⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2000 : ∀ c : ℂ, ‖c - (⟨((3 / 16) : ℚ), ((19 / 16) : ℚ)⟩ : ℂ)‖ ≤ ((106854955625126151883569 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2000
  apply criticalBallCertificate_not_mem (P := ⟨226673591177742970257408, 1435599410792372144963584, 106854955625126151883569⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2001 : ∀ c : ℂ, ‖c - (⟨((1 / 16) : ℚ), ((11 / 8) : ℚ)⟩ : ℂ)‖ ≤ ((168952519525809965416053 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2001
  apply criticalBallCertificate_not_mem (P := ⟨75557863725914323419136, 1662273001970115115220992, 168952519525809965416053⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2002 : ∀ c : ℂ, ‖c - (⟨((3 / 16) : ℚ), ((11 / 8) : ℚ)⟩ : ℂ)‖ ≤ ((168952519525809965416053 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2002
  apply criticalBallCertificate_not_mem (P := ⟨226673591177742970257408, 1662273001970115115220992, 168952519525809965416053⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2003 : ∀ c : ℂ, ‖c - (⟨((9 / 32) : ℚ), ((37 / 32) : ℚ)⟩ : ℂ)‖ ≤ ((53427477812563075941785 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2003
  apply criticalBallCertificate_not_mem (P := ⟨340010386766614455386112, 1397820478929414983254016, 53427477812563075941785⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2004 : ∀ c : ℂ, ‖c - (⟨((9 / 32) : ℚ), ((39 / 32) : ℚ)⟩ : ℂ)‖ ≤ ((53427477812563075941785 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2004
  apply criticalBallCertificate_not_mem (P := ⟨340010386766614455386112, 1473378342655329306673152, 53427477812563075941785⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2005 : ∀ c : ℂ, ‖c - (⟨((11 / 32) : ℚ), ((39 / 32) : ℚ)⟩ : ℂ)‖ ≤ ((53427477812563075941785 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2005
  apply criticalBallCertificate_not_mem (P := ⟨415568250492528778805248, 1473378342655329306673152, 53427477812563075941785⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2006 : ∀ c : ℂ, ‖c - (⟨((25 / 64) : ℚ), ((77 / 64) : ℚ)⟩ : ℂ)‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2006
  apply criticalBallCertificate_not_mem (P := ⟨472236648286964521369600, 1454488876723850725818368, 26713738906281537970893⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2007 : ∀ c : ℂ, ‖c - (⟨((25 / 64) : ℚ), ((79 / 64) : ℚ)⟩ : ℂ)‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2007
  apply criticalBallCertificate_not_mem (P := ⟨472236648286964521369600, 1492267808586807887527936, 26713738906281537970893⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2008 : ∀ c : ℂ, ‖c - (⟨((29679 / 65536) : ℚ), ((75381 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2008
  apply criticalBallCertificate_not_mem (P := ⟨547480917363625782411264, 1390534015020299710365696, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2009 : ∀ c : ℂ, ‖c - (⟨((59357 / 131072) : ℚ), ((150777 / 131072) : ℚ)⟩ : ℂ)‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2009
  apply criticalBallCertificate_not_mem (P := ⟨547471693991588927635456, 1390672365600852532002816, 13043817825332782214⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2010 : ∀ c : ℂ, ‖c - (⟨((59359 / 131072) : ℚ), ((150777 / 131072) : ℚ)⟩ : ℂ)‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2010
  apply criticalBallCertificate_not_mem (P := ⟨547490140735662637187072, 1390672365600852532002816, 13043817825332782214⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2011 : ∀ c : ℂ, ‖c - (⟨((59359 / 131072) : ℚ), ((150779 / 131072) : ℚ)⟩ : ℂ)‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2011
  apply criticalBallCertificate_not_mem (P := ⟨547490140735662637187072, 1390690812344926241554432, 13043817825332782214⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2012 : ∀ c : ℂ, ‖c - (⟨((14847 / 32768) : ℚ), ((37685 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2012
  apply criticalBallCertificate_not_mem (P := ⟨547757618524731425685504, 1390331100835488905297920, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2013 : ∀ c : ℂ, ‖c - (⟨((29681 / 65536) : ℚ), ((75377 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2013
  apply criticalBallCertificate_not_mem (P := ⟨547517810851773201514496, 1390460228044004872159232, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2014 : ∀ c : ℂ, ‖c - (⟨((29681 / 65536) : ℚ), ((75379 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2014
  apply criticalBallCertificate_not_mem (P := ⟨547517810851773201514496, 1390497121532152291262464, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2015 : ∀ c : ℂ, ‖c - (⟨((29683 / 65536) : ℚ), ((75377 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2015
  apply criticalBallCertificate_not_mem (P := ⟨547554704339920620617728, 1390460228044004872159232, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2016 : ∀ c : ℂ, ‖c - (⟨((29683 / 65536) : ℚ), ((75379 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2016
  apply criticalBallCertificate_not_mem (P := ⟨547554704339920620617728, 1390497121532152291262464, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2017 : ∀ c : ℂ, ‖c - (⟨((29681 / 65536) : ℚ), ((75381 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2017
  apply criticalBallCertificate_not_mem (P := ⟨547517810851773201514496, 1390534015020299710365696, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2018 : ∀ c : ℂ, ‖c - (⟨((29681 / 65536) : ℚ), ((75383 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2018
  apply criticalBallCertificate_not_mem (P := ⟨547517810851773201514496, 1390570908508447129468928, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2019 : ∀ c : ℂ, ‖c - (⟨((29683 / 65536) : ℚ), ((75381 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2019
  apply criticalBallCertificate_not_mem (P := ⟨547554704339920620617728, 1390534015020299710365696, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2020 : ∀ c : ℂ, ‖c - (⟨((29683 / 65536) : ℚ), ((75383 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2020
  apply criticalBallCertificate_not_mem (P := ⟨547554704339920620617728, 1390570908508447129468928, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2021 : ∀ c : ℂ, ‖c - (⟨((29685 / 65536) : ℚ), ((75377 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2021
  apply criticalBallCertificate_not_mem (P := ⟨547591597828068039720960, 1390460228044004872159232, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2022 : ∀ c : ℂ, ‖c - (⟨((29685 / 65536) : ℚ), ((75379 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2022
  apply criticalBallCertificate_not_mem (P := ⟨547591597828068039720960, 1390497121532152291262464, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2023 : ∀ c : ℂ, ‖c - (⟨((29687 / 65536) : ℚ), ((75377 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2023
  apply criticalBallCertificate_not_mem (P := ⟨547628491316215458824192, 1390460228044004872159232, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2024 : ∀ c : ℂ, ‖c - (⟨((29687 / 65536) : ℚ), ((75379 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2024
  apply criticalBallCertificate_not_mem (P := ⟨547628491316215458824192, 1390497121532152291262464, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2025 : ∀ c : ℂ, ‖c - (⟨((29685 / 65536) : ℚ), ((75381 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2025
  apply criticalBallCertificate_not_mem (P := ⟨547591597828068039720960, 1390534015020299710365696, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2026 : ∀ c : ℂ, ‖c - (⟨((29685 / 65536) : ℚ), ((75383 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2026
  apply criticalBallCertificate_not_mem (P := ⟨547591597828068039720960, 1390570908508447129468928, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2027 : ∀ c : ℂ, ‖c - (⟨((29687 / 65536) : ℚ), ((75381 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2027
  apply criticalBallCertificate_not_mem (P := ⟨547628491316215458824192, 1390534015020299710365696, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2028 : ∀ c : ℂ, ‖c - (⟨((29687 / 65536) : ℚ), ((75383 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2028
  apply criticalBallCertificate_not_mem (P := ⟨547628491316215458824192, 1390570908508447129468928, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2029 : ∀ c : ℂ, ‖c - (⟨((59361 / 131072) : ℚ), ((75385 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((20624086856177974295 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2029
  apply criticalBallCertificate_not_mem (P := ⟨547508587479736346738688, 1390607801996594548572160, 20624086856177974295⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2030 : ∀ c : ℂ, ‖c - (⟨((59363 / 131072) : ℚ), ((75385 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((20624086856177974295 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2030
  apply criticalBallCertificate_not_mem (P := ⟨547527034223810056290304, 1390607801996594548572160, 20624086856177974295⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2031 : ∀ c : ℂ, ‖c - (⟨((59361 / 131072) : ℚ), ((150773 / 131072) : ℚ)⟩ : ℂ)‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2031
  apply criticalBallCertificate_not_mem (P := ⟨547508587479736346738688, 1390635472112705112899584, 13043817825332782214⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2032 : ∀ c : ℂ, ‖c - (⟨((59361 / 131072) : ℚ), ((150775 / 131072) : ℚ)⟩ : ℂ)‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2032
  apply criticalBallCertificate_not_mem (P := ⟨547508587479736346738688, 1390653918856778822451200, 13043817825332782214⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2033 : ∀ c : ℂ, ‖c - (⟨((59363 / 131072) : ℚ), ((75387 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((20624086856177974295 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2033
  apply criticalBallCertificate_not_mem (P := ⟨547527034223810056290304, 1390644695484741967675392, 20624086856177974295⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2034 : ∀ c : ℂ, ‖c - (⟨((29683 / 65536) : ℚ), ((75385 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2034
  apply criticalBallCertificate_not_mem (P := ⟨547554704339920620617728, 1390607801996594548572160, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2035 : ∀ c : ℂ, ‖c - (⟨((59365 / 131072) : ℚ), ((75387 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((20624086856177974295 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2035
  apply criticalBallCertificate_not_mem (P := ⟨547545480967883765841920, 1390644695484741967675392, 20624086856177974295⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2036 : ∀ c : ℂ, ‖c - (⟨((59367 / 131072) : ℚ), ((75387 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((20624086856177974295 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2036
  apply criticalBallCertificate_not_mem (P := ⟨547563927711957475393536, 1390644695484741967675392, 20624086856177974295⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2037 : ∀ c : ℂ, ‖c - (⟨((59361 / 131072) : ℚ), ((150777 / 131072) : ℚ)⟩ : ℂ)‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2037
  apply criticalBallCertificate_not_mem (P := ⟨547508587479736346738688, 1390672365600852532002816, 13043817825332782214⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2038 : ∀ c : ℂ, ‖c - (⟨((59361 / 131072) : ℚ), ((150779 / 131072) : ℚ)⟩ : ℂ)‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2038
  apply criticalBallCertificate_not_mem (P := ⟨547508587479736346738688, 1390690812344926241554432, 13043817825332782214⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2039 : ∀ c : ℂ, ‖c - (⟨((59363 / 131072) : ℚ), ((150777 / 131072) : ℚ)⟩ : ℂ)‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2039
  apply criticalBallCertificate_not_mem (P := ⟨547527034223810056290304, 1390672365600852532002816, 13043817825332782214⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2040 : ∀ c : ℂ, ‖c - (⟨((59363 / 131072) : ℚ), ((150779 / 131072) : ℚ)⟩ : ℂ)‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2040
  apply criticalBallCertificate_not_mem (P := ⟨547527034223810056290304, 1390690812344926241554432, 13043817825332782214⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2041 : ∀ c : ℂ, ‖c - (⟨((59361 / 131072) : ℚ), ((150781 / 131072) : ℚ)⟩ : ℂ)‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2041
  apply criticalBallCertificate_not_mem (P := ⟨547508587479736346738688, 1390709259088999951106048, 13043817825332782214⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2042 : ∀ c : ℂ, ‖c - (⟨((118721 / 262144) : ℚ), ((150783 / 131072) : ℚ)⟩ : ℂ)‖ ≤ ((2578010857022246787 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2042
  apply criticalBallCertificate_not_mem (P := ⟨547503975793717919350784, 1390727705833073660657664, 10312043428088987148⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2043 : ∀ c : ℂ, ‖c - (⟨((118723 / 262144) : ℚ), ((150783 / 131072) : ℚ)⟩ : ℂ)‖ ≤ ((2578010857022246787 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2043
  apply criticalBallCertificate_not_mem (P := ⟨547513199165754774126592, 1390727705833073660657664, 10312043428088987148⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2044 : ∀ c : ℂ, ‖c - (⟨((59363 / 131072) : ℚ), ((150781 / 131072) : ℚ)⟩ : ℂ)‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2044
  apply criticalBallCertificate_not_mem (P := ⟨547527034223810056290304, 1390709259088999951106048, 13043817825332782214⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2045 : ∀ c : ℂ, ‖c - (⟨((59363 / 131072) : ℚ), ((150783 / 131072) : ℚ)⟩ : ℂ)‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2045
  apply criticalBallCertificate_not_mem (P := ⟨547527034223810056290304, 1390727705833073660657664, 13043817825332782214⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2046 : ∀ c : ℂ, ‖c - (⟨((59365 / 131072) : ℚ), ((75389 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((20624086856177974295 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2046
  apply criticalBallCertificate_not_mem (P := ⟨547545480967883765841920, 1390681588972889386778624, 20624086856177974295⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2047 : ∀ c : ℂ, ‖c - (⟨((59367 / 131072) : ℚ), ((75389 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((20624086856177974295 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2047
  apply criticalBallCertificate_not_mem (P := ⟨547563927711957475393536, 1390681588972889386778624, 20624086856177974295⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

end Submission.Obl.characteristic_ray_cover_first_quadrant_high
