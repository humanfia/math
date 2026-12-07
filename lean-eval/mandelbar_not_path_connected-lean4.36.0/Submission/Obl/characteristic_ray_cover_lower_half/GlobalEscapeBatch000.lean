import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_lower_half.CriticalBallCertificate
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalEscapeData000

open Complex Set Filter Topology Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.characteristic_ray_cover_lower_half

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalEscape0000 : ∀ c : ℂ, ‖c - (⟨((-7 / 4) : ℚ), ((-3 / 2) : ℚ)⟩ : ℂ)‖ ≤ ((42238129881452491354013 / 75557863725914323419136) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0000
  apply criticalBallCertificate_not_mem (P := ⟨-2115620184325601055735808, -1813388729421943762059264, 675810078103239861664208⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0001 : ∀ c : ℂ, ‖c - (⟨((-5 / 4) : ℚ), ((-3 / 2) : ℚ)⟩ : ℂ)‖ ≤ ((42238129881452491354013 / 75557863725914323419136) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0001
  apply criticalBallCertificate_not_mem (P := ⟨-1511157274518286468382720, -1813388729421943762059264, 675810078103239861664208⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0002 : ∀ c : ℂ, ‖c - (⟨((-15 / 8) : ℚ), ((-3 / 4) : ℚ)⟩ : ℂ)‖ ≤ ((337905039051619930832105 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0002
  apply criticalBallCertificate_not_mem (P := ⟨-2266735911777429702574080, -906694364710971881029632, 337905039051619930832105⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0003 : ∀ c : ℂ, ‖c - (⟨((-13 / 8) : ℚ), ((-7 / 8) : ℚ)⟩ : ℂ)‖ ≤ ((213709911250252303767137 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0003
  apply criticalBallCertificate_not_mem (P := ⟨-1964504456873772408897536, -1057810092162800527867904, 213709911250252303767137⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0004 : ∀ c : ℂ, ‖c - (⟨((-13 / 8) : ℚ), ((-5 / 8) : ℚ)⟩ : ℂ)‖ ≤ ((213709911250252303767137 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0004
  apply criticalBallCertificate_not_mem (P := ⟨-1964504456873772408897536, -755578637259143234191360, 213709911250252303767137⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0005 : ∀ c : ℂ, ‖c - (⟨((-31 / 16) : ℚ), ((-3 / 8) : ℚ)⟩ : ℂ)‖ ≤ ((168952519525809965416053 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0005
  apply criticalBallCertificate_not_mem (P := ⟨-2342293775503344025993216, -453347182355485940514816, 168952519525809965416053⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0006 : ∀ c : ℂ, ‖c - (⟨((-29 / 16) : ℚ), ((-7 / 16) : ℚ)⟩ : ℂ)‖ ≤ ((106854955625126151883569 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0006
  apply criticalBallCertificate_not_mem (P := ⟨-2191178048051515379154944, -528905046081400263933952, 106854955625126151883569⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0007 : ∀ c : ℂ, ‖c - (⟨((-29 / 16) : ℚ), ((-5 / 16) : ℚ)⟩ : ℂ)‖ ≤ ((106854955625126151883569 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0007
  apply criticalBallCertificate_not_mem (P := ⟨-2191178048051515379154944, -377789318629571617095680, 106854955625126151883569⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0008 : ∀ c : ℂ, ‖c - (⟨((-59 / 32) : ℚ), ((-7 / 32) : ℚ)⟩ : ℂ)‖ ≤ ((53427477812563075941785 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0008
  apply criticalBallCertificate_not_mem (P := ⟨-2228956979914472540864512, -264452523040700131966976, 53427477812563075941785⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0009 : ∀ c : ℂ, ‖c - (⟨((-59 / 32) : ℚ), ((-5 / 32) : ℚ)⟩ : ℂ)‖ ≤ ((53427477812563075941785 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0009
  apply criticalBallCertificate_not_mem (P := ⟨-2228956979914472540864512, -188894659314785808547840, 53427477812563075941785⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0010 : ∀ c : ℂ, ‖c - (⟨((-57 / 32) : ℚ), ((-7 / 32) : ℚ)⟩ : ℂ)‖ ≤ ((53427477812563075941785 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0010
  apply criticalBallCertificate_not_mem (P := ⟨-2153399116188558217445376, -264452523040700131966976, 53427477812563075941785⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0011 : ∀ c : ℂ, ‖c - (⟨((-115 / 64) : ℚ), ((-5 / 32) : ℚ)⟩ : ℂ)‖ ≤ ((21119064940726245677007 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0011
  apply criticalBallCertificate_not_mem (P := ⟨-2172288582120036798300160, -188894659314785808547840, 42238129881452491354014⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0012 : ∀ c : ℂ, ‖c - (⟨((-113 / 64) : ℚ), ((-5 / 32) : ℚ)⟩ : ℂ)‖ ≤ ((21119064940726245677007 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0012
  apply criticalBallCertificate_not_mem (P := ⟨-2134509650257079636590592, -188894659314785808547840, 42238129881452491354014⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0013 : ∀ c : ℂ, ‖c - (⟨((-27 / 16) : ℚ), ((-7 / 16) : ℚ)⟩ : ℂ)‖ ≤ ((106854955625126151883569 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0013
  apply criticalBallCertificate_not_mem (P := ⟨-2040062320599686732316672, -528905046081400263933952, 106854955625126151883569⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0014 : ∀ c : ℂ, ‖c - (⟨((-55 / 32) : ℚ), ((-5 / 16) : ℚ)⟩ : ℂ)‖ ≤ ((84476259762904982708027 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0014
  apply criticalBallCertificate_not_mem (P := ⟨-2077841252462643894026240, -377789318629571617095680, 84476259762904982708027⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0015 : ∀ c : ℂ, ‖c - (⟨((-53 / 32) : ℚ), ((-5 / 16) : ℚ)⟩ : ℂ)‖ ≤ ((84476259762904982708027 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0015
  apply criticalBallCertificate_not_mem (P := ⟨-2002283388736729570607104, -377789318629571617095680, 84476259762904982708027⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0016 : ∀ c : ℂ, ‖c - (⟨((-25 / 16) : ℚ), ((-7 / 16) : ℚ)⟩ : ℂ)‖ ≤ ((106854955625126151883569 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0016
  apply criticalBallCertificate_not_mem (P := ⟨-1888946593147858085478400, -528905046081400263933952, 106854955625126151883569⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0017 : ∀ c : ℂ, ‖c - (⟨((-55 / 32) : ℚ), ((-7 / 32) : ℚ)⟩ : ℂ)‖ ≤ ((53427477812563075941785 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0017
  apply criticalBallCertificate_not_mem (P := ⟨-2077841252462643894026240, -264452523040700131966976, 53427477812563075941785⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0018 : ∀ c : ℂ, ‖c - (⟨((-111 / 64) : ℚ), ((-5 / 32) : ℚ)⟩ : ℂ)‖ ≤ ((21119064940726245677007 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0018
  apply criticalBallCertificate_not_mem (P := ⟨-2096730718394122474881024, -188894659314785808547840, 42238129881452491354014⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0019 : ∀ c : ℂ, ‖c - (⟨((-109 / 64) : ℚ), ((-11 / 64) : ℚ)⟩ : ℂ)‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0019
  apply criticalBallCertificate_not_mem (P := ⟨-2058951786531165313171456, -207784125246264389402624, 26713738906281537970893⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0020 : ∀ c : ℂ, ‖c - (⟨((-109 / 64) : ℚ), ((-9 / 64) : ℚ)⟩ : ℂ)‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0020
  apply criticalBallCertificate_not_mem (P := ⟨-2058951786531165313171456, -170005193383307227693056, 26713738906281537970893⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0021 : ∀ c : ℂ, ‖c - (⟨((-53 / 32) : ℚ), ((-7 / 32) : ℚ)⟩ : ℂ)‖ ≤ ((53427477812563075941785 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0021
  apply criticalBallCertificate_not_mem (P := ⟨-2002283388736729570607104, -264452523040700131966976, 53427477812563075941785⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0022 : ∀ c : ℂ, ‖c - (⟨((-107 / 64) : ℚ), ((-11 / 64) : ℚ)⟩ : ℂ)‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0022
  apply criticalBallCertificate_not_mem (P := ⟨-2021172854668208151461888, -207784125246264389402624, 26713738906281537970893⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0023 : ∀ c : ℂ, ‖c - (⟨((-107 / 64) : ℚ), ((-9 / 64) : ℚ)⟩ : ℂ)‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0023
  apply criticalBallCertificate_not_mem (P := ⟨-2021172854668208151461888, -170005193383307227693056, 26713738906281537970893⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0024 : ∀ c : ℂ, ‖c - (⟨((-105 / 64) : ℚ), ((-11 / 64) : ℚ)⟩ : ℂ)‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0024
  apply criticalBallCertificate_not_mem (P := ⟨-1983393922805250989752320, -207784125246264389402624, 26713738906281537970893⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0025 : ∀ c : ℂ, ‖c - (⟨((-105 / 64) : ℚ), ((-9 / 64) : ℚ)⟩ : ℂ)‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0025
  apply criticalBallCertificate_not_mem (P := ⟨-1983393922805250989752320, -170005193383307227693056, 26713738906281537970893⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0026 : ∀ c : ℂ, ‖c - (⟨((-111 / 64) : ℚ), ((-7 / 64) : ℚ)⟩ : ℂ)‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0026
  apply criticalBallCertificate_not_mem (P := ⟨-2096730718394122474881024, -132226261520350065983488, 26713738906281537970893⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0027 : ∀ c : ℂ, ‖c - (⟨((-215 / 128) : ℚ), ((-7 / 64) : ℚ)⟩ : ℂ)‖ ≤ ((1319941558795390354813 / 75557863725914323419136) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0027
  apply criticalBallCertificate_not_mem (P := ⟨-2030617587633947441889280, -132226261520350065983488, 21119064940726245677008⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0028 : ∀ c : ℂ, ‖c - (⟨((-213 / 128) : ℚ), ((-7 / 64) : ℚ)⟩ : ℂ)‖ ≤ ((1319941558795390354813 / 75557863725914323419136) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0028
  apply criticalBallCertificate_not_mem (P := ⟨-2011728121702468861034496, -132226261520350065983488, 21119064940726245677008⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0029 : ∀ c : ℂ, ‖c - (⟨((-215 / 128) : ℚ), ((-11 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0029
  apply criticalBallCertificate_not_mem (P := ⟨-2030617587633947441889280, -103892062623132194701312, 13356869453140768985447⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0030 : ∀ c : ℂ, ‖c - (⟨((-213 / 128) : ℚ), ((-11 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0030
  apply criticalBallCertificate_not_mem (P := ⟨-2011728121702468861034496, -103892062623132194701312, 13356869453140768985447⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0031 : ∀ c : ℂ, ‖c - (⟨((-211 / 128) : ℚ), ((-15 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0031
  apply criticalBallCertificate_not_mem (P := ⟨-1992838655770990280179712, -141670994486089356410880, 13356869453140768985447⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0032 : ∀ c : ℂ, ‖c - (⟨((-211 / 128) : ℚ), ((-13 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0032
  apply criticalBallCertificate_not_mem (P := ⟨-1992838655770990280179712, -122781528554610775556096, 13356869453140768985447⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0033 : ∀ c : ℂ, ‖c - (⟨((-209 / 128) : ℚ), ((-15 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0033
  apply criticalBallCertificate_not_mem (P := ⟨-1973949189839511699324928, -141670994486089356410880, 13356869453140768985447⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0034 : ∀ c : ℂ, ‖c - (⟨((-209 / 128) : ℚ), ((-13 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0034
  apply criticalBallCertificate_not_mem (P := ⟨-1973949189839511699324928, -122781528554610775556096, 13356869453140768985447⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0035 : ∀ c : ℂ, ‖c - (⟨((-211 / 128) : ℚ), ((-11 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0035
  apply criticalBallCertificate_not_mem (P := ⟨-1992838655770990280179712, -103892062623132194701312, 13356869453140768985447⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0036 : ∀ c : ℂ, ‖c - (⟨((-209 / 128) : ℚ), ((-11 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0036
  apply criticalBallCertificate_not_mem (P := ⟨-1973949189839511699324928, -103892062623132194701312, 13356869453140768985447⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0037 : ∀ c : ℂ, ‖c - (⟨((-419 / 256) : ℚ), ((-9 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((10559532470363122838505 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0037
  apply criticalBallCertificate_not_mem (P := ⟨-1978671556322381344538624, -85002596691653613846528, 10559532470363122838505⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0038 : ∀ c : ℂ, ‖c - (⟨((-417 / 256) : ℚ), ((-9 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((10559532470363122838505 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0038
  apply criticalBallCertificate_not_mem (P := ⟨-1969226823356642054111232, -85002596691653613846528, 10559532470363122838505⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0039 : ∀ c : ℂ, ‖c - (⟨((-419 / 256) : ℚ), ((-15 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0039
  apply criticalBallCertificate_not_mem (P := ⟨-1978671556322381344538624, -70835497243044678205440, 6678434726570384492724⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0040 : ∀ c : ℂ, ‖c - (⟨((-419 / 256) : ℚ), ((-13 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0040
  apply criticalBallCertificate_not_mem (P := ⟨-1978671556322381344538624, -61390764277305387778048, 6678434726570384492724⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0041 : ∀ c : ℂ, ‖c - (⟨((-417 / 256) : ℚ), ((-15 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0041
  apply criticalBallCertificate_not_mem (P := ⟨-1969226823356642054111232, -70835497243044678205440, 6678434726570384492724⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0042 : ∀ c : ℂ, ‖c - (⟨((-417 / 256) : ℚ), ((-13 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0042
  apply criticalBallCertificate_not_mem (P := ⟨-1969226823356642054111232, -61390764277305387778048, 6678434726570384492724⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0043 : ∀ c : ℂ, ‖c - (⟨((-103 / 64) : ℚ), ((-7 / 32) : ℚ)⟩ : ℂ)‖ ≤ ((21119064940726245677007 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0043
  apply criticalBallCertificate_not_mem (P := ⟨-1945614990942293828042752, -264452523040700131966976, 42238129881452491354014⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0044 : ∀ c : ℂ, ‖c - (⟨((-101 / 64) : ℚ), ((-7 / 32) : ℚ)⟩ : ℂ)‖ ≤ ((21119064940726245677007 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0044
  apply criticalBallCertificate_not_mem (P := ⟨-1907836059079336666333184, -264452523040700131966976, 42238129881452491354014⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0045 : ∀ c : ℂ, ‖c - (⟨((-103 / 64) : ℚ), ((-11 / 64) : ℚ)⟩ : ℂ)‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0045
  apply criticalBallCertificate_not_mem (P := ⟨-1945614990942293828042752, -207784125246264389402624, 26713738906281537970893⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0046 : ∀ c : ℂ, ‖c - (⟨((-103 / 64) : ℚ), ((-9 / 64) : ℚ)⟩ : ℂ)‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0046
  apply criticalBallCertificate_not_mem (P := ⟨-1945614990942293828042752, -170005193383307227693056, 26713738906281537970893⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0047 : ∀ c : ℂ, ‖c - (⟨((-101 / 64) : ℚ), ((-11 / 64) : ℚ)⟩ : ℂ)‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0047
  apply criticalBallCertificate_not_mem (P := ⟨-1907836059079336666333184, -207784125246264389402624, 26713738906281537970893⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0048 : ∀ c : ℂ, ‖c - (⟨((-203 / 128) : ℚ), ((-9 / 64) : ℚ)⟩ : ℂ)‖ ≤ ((1319941558795390354813 / 75557863725914323419136) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0048
  apply criticalBallCertificate_not_mem (P := ⟨-1917280792045075956760576, -170005193383307227693056, 21119064940726245677008⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0049 : ∀ c : ℂ, ‖c - (⟨((-201 / 128) : ℚ), ((-9 / 64) : ℚ)⟩ : ℂ)‖ ≤ ((1319941558795390354813 / 75557863725914323419136) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0049
  apply criticalBallCertificate_not_mem (P := ⟨-1898391326113597375905792, -170005193383307227693056, 21119064940726245677008⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0050 : ∀ c : ℂ, ‖c - (⟨((-99 / 64) : ℚ), ((-11 / 64) : ℚ)⟩ : ℂ)‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0050
  apply criticalBallCertificate_not_mem (P := ⟨-1870057127216379504623616, -207784125246264389402624, 26713738906281537970893⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0051 : ∀ c : ℂ, ‖c - (⟨((-97 / 64) : ℚ), ((-11 / 64) : ℚ)⟩ : ℂ)‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0051
  apply criticalBallCertificate_not_mem (P := ⟨-1832278195353422342914048, -207784125246264389402624, 26713738906281537970893⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0052 : ∀ c : ℂ, ‖c - (⟨((-207 / 128) : ℚ), ((-15 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0052
  apply criticalBallCertificate_not_mem (P := ⟨-1955059723908033118470144, -141670994486089356410880, 13356869453140768985447⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0053 : ∀ c : ℂ, ‖c - (⟨((-207 / 128) : ℚ), ((-13 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0053
  apply criticalBallCertificate_not_mem (P := ⟨-1955059723908033118470144, -122781528554610775556096, 13356869453140768985447⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0054 : ∀ c : ℂ, ‖c - (⟨((-205 / 128) : ℚ), ((-15 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0054
  apply criticalBallCertificate_not_mem (P := ⟨-1936170257976554537615360, -141670994486089356410880, 13356869453140768985447⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0055 : ∀ c : ℂ, ‖c - (⟨((-205 / 128) : ℚ), ((-13 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0055
  apply criticalBallCertificate_not_mem (P := ⟨-1936170257976554537615360, -122781528554610775556096, 13356869453140768985447⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0056 : ∀ c : ℂ, ‖c - (⟨((-207 / 128) : ℚ), ((-11 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0056
  apply criticalBallCertificate_not_mem (P := ⟨-1955059723908033118470144, -103892062623132194701312, 13356869453140768985447⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0057 : ∀ c : ℂ, ‖c - (⟨((-415 / 256) : ℚ), ((-9 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((10559532470363122838505 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0057
  apply criticalBallCertificate_not_mem (P := ⟨-1959782090390902763683840, -85002596691653613846528, 10559532470363122838505⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0058 : ∀ c : ℂ, ‖c - (⟨((-413 / 256) : ℚ), ((-9 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((10559532470363122838505 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0058
  apply criticalBallCertificate_not_mem (P := ⟨-1950337357425163473256448, -85002596691653613846528, 10559532470363122838505⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0059 : ∀ c : ℂ, ‖c - (⟨((-205 / 128) : ℚ), ((-11 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0059
  apply criticalBallCertificate_not_mem (P := ⟨-1936170257976554537615360, -103892062623132194701312, 13356869453140768985447⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0060 : ∀ c : ℂ, ‖c - (⟨((-411 / 256) : ℚ), ((-9 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((10559532470363122838505 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0060
  apply criticalBallCertificate_not_mem (P := ⟨-1940892624459424182829056, -85002596691653613846528, 10559532470363122838505⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0061 : ∀ c : ℂ, ‖c - (⟨((-409 / 256) : ℚ), ((-9 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((10559532470363122838505 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0061
  apply criticalBallCertificate_not_mem (P := ⟨-1931447891493684892401664, -85002596691653613846528, 10559532470363122838505⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0062 : ∀ c : ℂ, ‖c - (⟨((-203 / 128) : ℚ), ((-15 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0062
  apply criticalBallCertificate_not_mem (P := ⟨-1917280792045075956760576, -141670994486089356410880, 13356869453140768985447⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0063 : ∀ c : ℂ, ‖c - (⟨((-203 / 128) : ℚ), ((-13 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0063
  apply criticalBallCertificate_not_mem (P := ⟨-1917280792045075956760576, -122781528554610775556096, 13356869453140768985447⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0064 : ∀ c : ℂ, ‖c - (⟨((-201 / 128) : ℚ), ((-15 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0064
  apply criticalBallCertificate_not_mem (P := ⟨-1898391326113597375905792, -141670994486089356410880, 13356869453140768985447⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0065 : ∀ c : ℂ, ‖c - (⟨((-201 / 128) : ℚ), ((-13 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0065
  apply criticalBallCertificate_not_mem (P := ⟨-1898391326113597375905792, -122781528554610775556096, 13356869453140768985447⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0066 : ∀ c : ℂ, ‖c - (⟨((-203 / 128) : ℚ), ((-11 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0066
  apply criticalBallCertificate_not_mem (P := ⟨-1917280792045075956760576, -103892062623132194701312, 13356869453140768985447⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0067 : ∀ c : ℂ, ‖c - (⟨((-407 / 256) : ℚ), ((-9 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((10559532470363122838505 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0067
  apply criticalBallCertificate_not_mem (P := ⟨-1922003158527945601974272, -85002596691653613846528, 10559532470363122838505⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0068 : ∀ c : ℂ, ‖c - (⟨((-405 / 256) : ℚ), ((-9 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((10559532470363122838505 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0068
  apply criticalBallCertificate_not_mem (P := ⟨-1912558425562206311546880, -85002596691653613846528, 10559532470363122838505⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0069 : ∀ c : ℂ, ‖c - (⟨((-415 / 256) : ℚ), ((-15 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0069
  apply criticalBallCertificate_not_mem (P := ⟨-1959782090390902763683840, -70835497243044678205440, 6678434726570384492724⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0070 : ∀ c : ℂ, ‖c - (⟨((-415 / 256) : ℚ), ((-13 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0070
  apply criticalBallCertificate_not_mem (P := ⟨-1959782090390902763683840, -61390764277305387778048, 6678434726570384492724⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0071 : ∀ c : ℂ, ‖c - (⟨((-413 / 256) : ℚ), ((-15 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0071
  apply criticalBallCertificate_not_mem (P := ⟨-1950337357425163473256448, -70835497243044678205440, 6678434726570384492724⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0072 : ∀ c : ℂ, ‖c - (⟨((-413 / 256) : ℚ), ((-13 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0072
  apply criticalBallCertificate_not_mem (P := ⟨-1950337357425163473256448, -61390764277305387778048, 6678434726570384492724⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0073 : ∀ c : ℂ, ‖c - (⟨((-831 / 512) : ℚ), ((-19 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0073
  apply criticalBallCertificate_not_mem (P := ⟨-1962143273632337586290688, -44862481587261629530112, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0074 : ∀ c : ℂ, ‖c - (⟨((-831 / 512) : ℚ), ((-17 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0074
  apply criticalBallCertificate_not_mem (P := ⟨-1962143273632337586290688, -40140115104391984316416, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0075 : ∀ c : ℂ, ‖c - (⟨((-829 / 512) : ℚ), ((-19 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0075
  apply criticalBallCertificate_not_mem (P := ⟨-1957420907149467941076992, -44862481587261629530112, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0076 : ∀ c : ℂ, ‖c - (⟨((-829 / 512) : ℚ), ((-17 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0076
  apply criticalBallCertificate_not_mem (P := ⟨-1957420907149467941076992, -40140115104391984316416, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0077 : ∀ c : ℂ, ‖c - (⟨((-827 / 512) : ℚ), ((-11 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((5279766235181561419253 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0077
  apply criticalBallCertificate_not_mem (P := ⟨-1952698540666598295863296, -51946031311566097350656, 5279766235181561419253⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0078 : ∀ c : ℂ, ‖c - (⟨((-825 / 512) : ℚ), ((-11 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((5279766235181561419253 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0078
  apply criticalBallCertificate_not_mem (P := ⟨-1947976174183728650649600, -51946031311566097350656, 5279766235181561419253⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0079 : ∀ c : ℂ, ‖c - (⟨((-827 / 512) : ℚ), ((-19 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0079
  apply criticalBallCertificate_not_mem (P := ⟨-1952698540666598295863296, -44862481587261629530112, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0080 : ∀ c : ℂ, ‖c - (⟨((-825 / 512) : ℚ), ((-19 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0080
  apply criticalBallCertificate_not_mem (P := ⟨-1947976174183728650649600, -44862481587261629530112, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0081 : ∀ c : ℂ, ‖c - (⟨((-1651 / 1024) : ℚ), ((-17 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((2639883117590780709627 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0081
  apply criticalBallCertificate_not_mem (P := ⟨-1949156765804446061953024, -40140115104391984316416, 2639883117590780709627⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0082 : ∀ c : ℂ, ‖c - (⟨((-1649 / 1024) : ℚ), ((-17 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((2639883117590780709627 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0082
  apply criticalBallCertificate_not_mem (P := ⟨-1946795582563011239346176, -40140115104391984316416, 2639883117590780709627⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0083 : ∀ c : ℂ, ‖c - (⟨((-411 / 256) : ℚ), ((-15 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0083
  apply criticalBallCertificate_not_mem (P := ⟨-1940892624459424182829056, -70835497243044678205440, 6678434726570384492724⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0084 : ∀ c : ℂ, ‖c - (⟨((-411 / 256) : ℚ), ((-13 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0084
  apply criticalBallCertificate_not_mem (P := ⟨-1940892624459424182829056, -61390764277305387778048, 6678434726570384492724⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0085 : ∀ c : ℂ, ‖c - (⟨((-409 / 256) : ℚ), ((-15 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0085
  apply criticalBallCertificate_not_mem (P := ⟨-1931447891493684892401664, -70835497243044678205440, 6678434726570384492724⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0086 : ∀ c : ℂ, ‖c - (⟨((-409 / 256) : ℚ), ((-13 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0086
  apply criticalBallCertificate_not_mem (P := ⟨-1931447891493684892401664, -61390764277305387778048, 6678434726570384492724⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0087 : ∀ c : ℂ, ‖c - (⟨((-823 / 512) : ℚ), ((-11 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((5279766235181561419253 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0087
  apply criticalBallCertificate_not_mem (P := ⟨-1943253807700859005435904, -51946031311566097350656, 5279766235181561419253⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0088 : ∀ c : ℂ, ‖c - (⟨((-821 / 512) : ℚ), ((-11 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((5279766235181561419253 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0088
  apply criticalBallCertificate_not_mem (P := ⟨-1938531441217989360222208, -51946031311566097350656, 5279766235181561419253⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0089 : ∀ c : ℂ, ‖c - (⟨((-823 / 512) : ℚ), ((-19 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0089
  apply criticalBallCertificate_not_mem (P := ⟨-1943253807700859005435904, -44862481587261629530112, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0090 : ∀ c : ℂ, ‖c - (⟨((-1647 / 1024) : ℚ), ((-17 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((2639883117590780709627 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0090
  apply criticalBallCertificate_not_mem (P := ⟨-1944434399321576416739328, -40140115104391984316416, 2639883117590780709627⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0091 : ∀ c : ℂ, ‖c - (⟨((-1645 / 1024) : ℚ), ((-17 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((2639883117590780709627 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0091
  apply criticalBallCertificate_not_mem (P := ⟨-1942073216080141594132480, -40140115104391984316416, 2639883117590780709627⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0092 : ∀ c : ℂ, ‖c - (⟨((-821 / 512) : ℚ), ((-19 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0092
  apply criticalBallCertificate_not_mem (P := ⟨-1938531441217989360222208, -44862481587261629530112, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0093 : ∀ c : ℂ, ‖c - (⟨((-1643 / 1024) : ℚ), ((-17 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((2639883117590780709627 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0093
  apply criticalBallCertificate_not_mem (P := ⟨-1939712032838706771525632, -40140115104391984316416, 2639883117590780709627⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0094 : ∀ c : ℂ, ‖c - (⟨((-1641 / 1024) : ℚ), ((-17 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((2639883117590780709627 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0094
  apply criticalBallCertificate_not_mem (P := ⟨-1937350849597271948918784, -40140115104391984316416, 2639883117590780709627⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0095 : ∀ c : ℂ, ‖c - (⟨((-819 / 512) : ℚ), ((-11 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((5279766235181561419253 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0095
  apply criticalBallCertificate_not_mem (P := ⟨-1933809074735119715008512, -51946031311566097350656, 5279766235181561419253⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0096 : ∀ c : ℂ, ‖c - (⟨((-817 / 512) : ℚ), ((-11 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((5279766235181561419253 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0096
  apply criticalBallCertificate_not_mem (P := ⟨-1929086708252250069794816, -51946031311566097350656, 5279766235181561419253⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0097 : ∀ c : ℂ, ‖c - (⟨((-819 / 512) : ℚ), ((-19 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0097
  apply criticalBallCertificate_not_mem (P := ⟨-1933809074735119715008512, -44862481587261629530112, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0098 : ∀ c : ℂ, ‖c - (⟨((-819 / 512) : ℚ), ((-17 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0098
  apply criticalBallCertificate_not_mem (P := ⟨-1933809074735119715008512, -40140115104391984316416, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0099 : ∀ c : ℂ, ‖c - (⟨((-817 / 512) : ℚ), ((-19 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0099
  apply criticalBallCertificate_not_mem (P := ⟨-1929086708252250069794816, -44862481587261629530112, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0100 : ∀ c : ℂ, ‖c - (⟨((-817 / 512) : ℚ), ((-17 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0100
  apply criticalBallCertificate_not_mem (P := ⟨-1929086708252250069794816, -40140115104391984316416, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0101 : ∀ c : ℂ, ‖c - (⟨((-53129 / 32768) : ℚ), ((-613 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0101
  apply criticalBallCertificate_not_mem (P := ⟨-1960114131784229535612928, -22615708234367910281216, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0102 : ∀ c : ℂ, ‖c - (⟨((-53129 / 32768) : ℚ), ((-611 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0102
  apply criticalBallCertificate_not_mem (P := ⟨-1960114131784229535612928, -22541921258073072074752, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0103 : ∀ c : ℂ, ‖c - (⟨((-53129 / 32768) : ℚ), ((-609 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0103
  apply criticalBallCertificate_not_mem (P := ⟨-1960114131784229535612928, -22468134281778233868288, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0104 : ∀ c : ℂ, ‖c - (⟨((-53127 / 32768) : ℚ), ((-613 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0104
  apply criticalBallCertificate_not_mem (P := ⟨-1960040344807934697406464, -22615708234367910281216, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0105 : ∀ c : ℂ, ‖c - (⟨((-53125 / 32768) : ℚ), ((-615 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0105
  apply criticalBallCertificate_not_mem (P := ⟨-1959966557831639859200000, -22689495210662748487680, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0106 : ∀ c : ℂ, ‖c - (⟨((-53125 / 32768) : ℚ), ((-613 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0106
  apply criticalBallCertificate_not_mem (P := ⟨-1959966557831639859200000, -22615708234367910281216, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0107 : ∀ c : ℂ, ‖c - (⟨((-53127 / 32768) : ℚ), ((-611 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0107
  apply criticalBallCertificate_not_mem (P := ⟨-1960040344807934697406464, -22541921258073072074752, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0108 : ∀ c : ℂ, ‖c - (⟨((-53127 / 32768) : ℚ), ((-609 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0108
  apply criticalBallCertificate_not_mem (P := ⟨-1960040344807934697406464, -22468134281778233868288, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0109 : ∀ c : ℂ, ‖c - (⟨((-53125 / 32768) : ℚ), ((-611 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0109
  apply criticalBallCertificate_not_mem (P := ⟨-1959966557831639859200000, -22541921258073072074752, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0110 : ∀ c : ℂ, ‖c - (⟨((-53125 / 32768) : ℚ), ((-609 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0110
  apply criticalBallCertificate_not_mem (P := ⟨-1959966557831639859200000, -22468134281778233868288, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0111 : ∀ c : ℂ, ‖c - (⟨((-53123 / 32768) : ℚ), ((-615 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0111
  apply criticalBallCertificate_not_mem (P := ⟨-1959892770855345020993536, -22689495210662748487680, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0112 : ∀ c : ℂ, ‖c - (⟨((-53123 / 32768) : ℚ), ((-613 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0112
  apply criticalBallCertificate_not_mem (P := ⟨-1959892770855345020993536, -22615708234367910281216, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0113 : ∀ c : ℂ, ‖c - (⟨((-53121 / 32768) : ℚ), ((-615 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0113
  apply criticalBallCertificate_not_mem (P := ⟨-1959818983879050182787072, -22689495210662748487680, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0114 : ∀ c : ℂ, ‖c - (⟨((-53121 / 32768) : ℚ), ((-613 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0114
  apply criticalBallCertificate_not_mem (P := ⟨-1959818983879050182787072, -22615708234367910281216, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0115 : ∀ c : ℂ, ‖c - (⟨((-53123 / 32768) : ℚ), ((-611 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0115
  apply criticalBallCertificate_not_mem (P := ⟨-1959892770855345020993536, -22541921258073072074752, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0116 : ∀ c : ℂ, ‖c - (⟨((-53123 / 32768) : ℚ), ((-609 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0116
  apply criticalBallCertificate_not_mem (P := ⟨-1959892770855345020993536, -22468134281778233868288, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0117 : ∀ c : ℂ, ‖c - (⟨((-53121 / 32768) : ℚ), ((-611 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0117
  apply criticalBallCertificate_not_mem (P := ⟨-1959818983879050182787072, -22541921258073072074752, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0118 : ∀ c : ℂ, ‖c - (⟨((-53121 / 32768) : ℚ), ((-609 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0118
  apply criticalBallCertificate_not_mem (P := ⟨-1959818983879050182787072, -22468134281778233868288, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0119 : ∀ c : ℂ, ‖c - (⟨((-53131 / 32768) : ℚ), ((-607 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0119
  apply criticalBallCertificate_not_mem (P := ⟨-1960187918760524373819392, -22394347305483395661824, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0120 : ∀ c : ℂ, ‖c - (⟨((-53131 / 32768) : ℚ), ((-605 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0120
  apply criticalBallCertificate_not_mem (P := ⟨-1960187918760524373819392, -22320560329188557455360, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0121 : ∀ c : ℂ, ‖c - (⟨((-53129 / 32768) : ℚ), ((-607 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0121
  apply criticalBallCertificate_not_mem (P := ⟨-1960114131784229535612928, -22394347305483395661824, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0122 : ∀ c : ℂ, ‖c - (⟨((-53129 / 32768) : ℚ), ((-605 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0122
  apply criticalBallCertificate_not_mem (P := ⟨-1960114131784229535612928, -22320560329188557455360, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0123 : ∀ c : ℂ, ‖c - (⟨((-53127 / 32768) : ℚ), ((-607 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0123
  apply criticalBallCertificate_not_mem (P := ⟨-1960040344807934697406464, -22394347305483395661824, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0124 : ∀ c : ℂ, ‖c - (⟨((-53127 / 32768) : ℚ), ((-605 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0124
  apply criticalBallCertificate_not_mem (P := ⟨-1960040344807934697406464, -22320560329188557455360, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0125 : ∀ c : ℂ, ‖c - (⟨((-53125 / 32768) : ℚ), ((-607 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0125
  apply criticalBallCertificate_not_mem (P := ⟨-1959966557831639859200000, -22394347305483395661824, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0126 : ∀ c : ℂ, ‖c - (⟨((-53125 / 32768) : ℚ), ((-605 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0126
  apply criticalBallCertificate_not_mem (P := ⟨-1959966557831639859200000, -22320560329188557455360, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0127 : ∀ c : ℂ, ‖c - (⟨((-53123 / 32768) : ℚ), ((-607 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0127
  apply criticalBallCertificate_not_mem (P := ⟨-1959892770855345020993536, -22394347305483395661824, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

end Submission.Obl.characteristic_ray_cover_lower_half
