import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_first_quadrant_high.CriticalBallCertificate
import Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalEscapeData016

open Complex Set Filter Topology Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.characteristic_ray_cover_first_quadrant_high

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalEscape2048 : ∀ c : ℂ, ‖c - (⟨((59365 / 131072) : ℚ), ((150781 / 131072) : ℚ)⟩ : ℂ)‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2048
  apply criticalBallCertificate_not_mem (P := ⟨547545480967883765841920, 1390709259088999951106048, 13043817825332782214⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2049 : ∀ c : ℂ, ‖c - (⟨((59365 / 131072) : ℚ), ((150783 / 131072) : ℚ)⟩ : ℂ)‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2049
  apply criticalBallCertificate_not_mem (P := ⟨547545480967883765841920, 1390727705833073660657664, 13043817825332782214⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2050 : ∀ c : ℂ, ‖c - (⟨((59367 / 131072) : ℚ), ((150781 / 131072) : ℚ)⟩ : ℂ)‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2050
  apply criticalBallCertificate_not_mem (P := ⟨547563927711957475393536, 1390709259088999951106048, 13043817825332782214⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2051 : ∀ c : ℂ, ‖c - (⟨((59367 / 131072) : ℚ), ((150783 / 131072) : ℚ)⟩ : ℂ)‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2051
  apply criticalBallCertificate_not_mem (P := ⟨547563927711957475393536, 1390727705833073660657664, 13043817825332782214⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2052 : ∀ c : ℂ, ‖c - (⟨((29685 / 65536) : ℚ), ((75385 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2052
  apply criticalBallCertificate_not_mem (P := ⟨547591597828068039720960, 1390607801996594548572160, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2053 : ∀ c : ℂ, ‖c - (⟨((29685 / 65536) : ℚ), ((75387 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2053
  apply criticalBallCertificate_not_mem (P := ⟨547591597828068039720960, 1390644695484741967675392, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2054 : ∀ c : ℂ, ‖c - (⟨((29687 / 65536) : ℚ), ((75385 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2054
  apply criticalBallCertificate_not_mem (P := ⟨547628491316215458824192, 1390607801996594548572160, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2055 : ∀ c : ℂ, ‖c - (⟨((29687 / 65536) : ℚ), ((75387 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2055
  apply criticalBallCertificate_not_mem (P := ⟨547628491316215458824192, 1390644695484741967675392, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2056 : ∀ c : ℂ, ‖c - (⟨((59369 / 131072) : ℚ), ((75389 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((20624086856177974295 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2056
  apply criticalBallCertificate_not_mem (P := ⟨547582374456031184945152, 1390681588972889386778624, 20624086856177974295⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2057 : ∀ c : ℂ, ‖c - (⟨((59371 / 131072) : ℚ), ((75389 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((20624086856177974295 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2057
  apply criticalBallCertificate_not_mem (P := ⟨547600821200104894496768, 1390681588972889386778624, 20624086856177974295⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2058 : ∀ c : ℂ, ‖c - (⟨((59369 / 131072) : ℚ), ((75391 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((20624086856177974295 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2058
  apply criticalBallCertificate_not_mem (P := ⟨547582374456031184945152, 1390718482461036805881856, 20624086856177974295⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2059 : ∀ c : ℂ, ‖c - (⟨((59371 / 131072) : ℚ), ((75391 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((20624086856177974295 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2059
  apply criticalBallCertificate_not_mem (P := ⟨547600821200104894496768, 1390718482461036805881856, 20624086856177974295⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2060 : ∀ c : ℂ, ‖c - (⟨((29687 / 65536) : ℚ), ((75389 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2060
  apply criticalBallCertificate_not_mem (P := ⟨547628491316215458824192, 1390681588972889386778624, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2061 : ∀ c : ℂ, ‖c - (⟨((59373 / 131072) : ℚ), ((75391 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((20624086856177974295 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2061
  apply criticalBallCertificate_not_mem (P := ⟨547619267944178604048384, 1390718482461036805881856, 20624086856177974295⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2062 : ∀ c : ℂ, ‖c - (⟨((59375 / 131072) : ℚ), ((75391 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((20624086856177974295 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2062
  apply criticalBallCertificate_not_mem (P := ⟨547637714688252313600000, 1390718482461036805881856, 20624086856177974295⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2063 : ∀ c : ℂ, ‖c - (⟨((29689 / 65536) : ℚ), ((75377 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2063
  apply criticalBallCertificate_not_mem (P := ⟨547665384804362877927424, 1390460228044004872159232, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2064 : ∀ c : ℂ, ‖c - (⟨((29689 / 65536) : ℚ), ((75379 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2064
  apply criticalBallCertificate_not_mem (P := ⟨547665384804362877927424, 1390497121532152291262464, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2065 : ∀ c : ℂ, ‖c - (⟨((29691 / 65536) : ℚ), ((37689 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((41248173712355948589 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2065
  apply criticalBallCertificate_not_mem (P := ⟨547702278292510297030656, 1390478674788078581710848, 41248173712355948589⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2066 : ∀ c : ℂ, ‖c - (⟨((29689 / 65536) : ℚ), ((75381 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2066
  apply criticalBallCertificate_not_mem (P := ⟨547665384804362877927424, 1390534015020299710365696, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2067 : ∀ c : ℂ, ‖c - (⟨((29689 / 65536) : ℚ), ((75383 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2067
  apply criticalBallCertificate_not_mem (P := ⟨547665384804362877927424, 1390570908508447129468928, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2068 : ∀ c : ℂ, ‖c - (⟨((29691 / 65536) : ℚ), ((75381 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2068
  apply criticalBallCertificate_not_mem (P := ⟨547702278292510297030656, 1390534015020299710365696, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2069 : ∀ c : ℂ, ‖c - (⟨((29691 / 65536) : ℚ), ((75383 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2069
  apply criticalBallCertificate_not_mem (P := ⟨547702278292510297030656, 1390570908508447129468928, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2070 : ∀ c : ℂ, ‖c - (⟨((29693 / 65536) : ℚ), ((37689 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((41248173712355948589 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2070
  apply criticalBallCertificate_not_mem (P := ⟨547739171780657716133888, 1390478674788078581710848, 41248173712355948589⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2071 : ∀ c : ℂ, ‖c - (⟨((29695 / 65536) : ℚ), ((37689 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((41248173712355948589 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2071
  apply criticalBallCertificate_not_mem (P := ⟨547776065268805135237120, 1390478674788078581710848, 41248173712355948589⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2072 : ∀ c : ℂ, ‖c - (⟨((29693 / 65536) : ℚ), ((75381 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2072
  apply criticalBallCertificate_not_mem (P := ⟨547739171780657716133888, 1390534015020299710365696, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2073 : ∀ c : ℂ, ‖c - (⟨((29693 / 65536) : ℚ), ((75383 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2073
  apply criticalBallCertificate_not_mem (P := ⟨547739171780657716133888, 1390570908508447129468928, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2074 : ∀ c : ℂ, ‖c - (⟨((29695 / 65536) : ℚ), ((75381 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2074
  apply criticalBallCertificate_not_mem (P := ⟨547776065268805135237120, 1390534015020299710365696, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2075 : ∀ c : ℂ, ‖c - (⟨((29695 / 65536) : ℚ), ((75383 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2075
  apply criticalBallCertificate_not_mem (P := ⟨547776065268805135237120, 1390570908508447129468928, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2076 : ∀ c : ℂ, ‖c - (⟨((29689 / 65536) : ℚ), ((75385 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2076
  apply criticalBallCertificate_not_mem (P := ⟨547665384804362877927424, 1390607801996594548572160, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2077 : ∀ c : ℂ, ‖c - (⟨((29689 / 65536) : ℚ), ((75387 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2077
  apply criticalBallCertificate_not_mem (P := ⟨547665384804362877927424, 1390644695484741967675392, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2078 : ∀ c : ℂ, ‖c - (⟨((29691 / 65536) : ℚ), ((75385 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2078
  apply criticalBallCertificate_not_mem (P := ⟨547702278292510297030656, 1390607801996594548572160, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2079 : ∀ c : ℂ, ‖c - (⟨((29691 / 65536) : ℚ), ((75387 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2079
  apply criticalBallCertificate_not_mem (P := ⟨547702278292510297030656, 1390644695484741967675392, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2080 : ∀ c : ℂ, ‖c - (⟨((29689 / 65536) : ℚ), ((75389 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2080
  apply criticalBallCertificate_not_mem (P := ⟨547665384804362877927424, 1390681588972889386778624, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2081 : ∀ c : ℂ, ‖c - (⟨((29689 / 65536) : ℚ), ((75391 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2081
  apply criticalBallCertificate_not_mem (P := ⟨547665384804362877927424, 1390718482461036805881856, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2082 : ∀ c : ℂ, ‖c - (⟨((29691 / 65536) : ℚ), ((75389 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2082
  apply criticalBallCertificate_not_mem (P := ⟨547702278292510297030656, 1390681588972889386778624, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2083 : ∀ c : ℂ, ‖c - (⟨((29691 / 65536) : ℚ), ((75391 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2083
  apply criticalBallCertificate_not_mem (P := ⟨547702278292510297030656, 1390718482461036805881856, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2084 : ∀ c : ℂ, ‖c - (⟨((29693 / 65536) : ℚ), ((75385 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2084
  apply criticalBallCertificate_not_mem (P := ⟨547739171780657716133888, 1390607801996594548572160, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2085 : ∀ c : ℂ, ‖c - (⟨((29693 / 65536) : ℚ), ((75387 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2085
  apply criticalBallCertificate_not_mem (P := ⟨547739171780657716133888, 1390644695484741967675392, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2086 : ∀ c : ℂ, ‖c - (⟨((29695 / 65536) : ℚ), ((75385 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2086
  apply criticalBallCertificate_not_mem (P := ⟨547776065268805135237120, 1390607801996594548572160, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2087 : ∀ c : ℂ, ‖c - (⟨((29695 / 65536) : ℚ), ((75387 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2087
  apply criticalBallCertificate_not_mem (P := ⟨547776065268805135237120, 1390644695484741967675392, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2088 : ∀ c : ℂ, ‖c - (⟨((29693 / 65536) : ℚ), ((75389 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2088
  apply criticalBallCertificate_not_mem (P := ⟨547739171780657716133888, 1390681588972889386778624, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2089 : ∀ c : ℂ, ‖c - (⟨((29693 / 65536) : ℚ), ((75391 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2089
  apply criticalBallCertificate_not_mem (P := ⟨547739171780657716133888, 1390718482461036805881856, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2090 : ∀ c : ℂ, ‖c - (⟨((29695 / 65536) : ℚ), ((75389 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2090
  apply criticalBallCertificate_not_mem (P := ⟨547776065268805135237120, 1390681588972889386778624, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2091 : ∀ c : ℂ, ‖c - (⟨((29695 / 65536) : ℚ), ((75391 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2091
  apply criticalBallCertificate_not_mem (P := ⟨547776065268805135237120, 1390718482461036805881856, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2092 : ∀ c : ℂ, ‖c - (⟨((118721 / 262144) : ℚ), ((150785 / 131072) : ℚ)⟩ : ℂ)‖ ≤ ((2578010857022246787 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2092
  apply criticalBallCertificate_not_mem (P := ⟨547503975793717919350784, 1390746152577147370209280, 10312043428088987148⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2093 : ∀ c : ℂ, ‖c - (⟨((118723 / 262144) : ℚ), ((150785 / 131072) : ℚ)⟩ : ℂ)‖ ≤ ((2578010857022246787 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2093
  apply criticalBallCertificate_not_mem (P := ⟨547513199165754774126592, 1390746152577147370209280, 10312043428088987148⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2094 : ∀ c : ℂ, ‖c - (⟨((7433 / 16384) : ℚ), ((18841 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2094
  apply criticalBallCertificate_not_mem (P := ⟨548458594799532388646912, 1390220420371046647988224, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2095 : ∀ c : ℂ, ‖c - (⟨((7435 / 16384) : ℚ), ((18841 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2095
  apply criticalBallCertificate_not_mem (P := ⟨548606168752122065059840, 1390220420371046647988224, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2096 : ∀ c : ℂ, ‖c - (⟨((7435 / 16384) : ℚ), ((18843 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2096
  apply criticalBallCertificate_not_mem (P := ⟨548606168752122065059840, 1390367994323636324401152, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2097 : ∀ c : ℂ, ‖c - (⟨((7435 / 16384) : ℚ), ((18845 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2097
  apply criticalBallCertificate_not_mem (P := ⟨548606168752122065059840, 1390515568276226000814080, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2098 : ∀ c : ℂ, ‖c - (⟨((7437 / 16384) : ℚ), ((18841 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2098
  apply criticalBallCertificate_not_mem (P := ⟨548753742704711741472768, 1390220420371046647988224, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2099 : ∀ c : ℂ, ‖c - (⟨((7437 / 16384) : ℚ), ((18843 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2099
  apply criticalBallCertificate_not_mem (P := ⟨548753742704711741472768, 1390367994323636324401152, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2100 : ∀ c : ℂ, ‖c - (⟨((7439 / 16384) : ℚ), ((18841 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2100
  apply criticalBallCertificate_not_mem (P := ⟨548901316657301417885696, 1390220420371046647988224, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2101 : ∀ c : ℂ, ‖c - (⟨((7439 / 16384) : ℚ), ((18843 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2101
  apply criticalBallCertificate_not_mem (P := ⟨548901316657301417885696, 1390367994323636324401152, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2102 : ∀ c : ℂ, ‖c - (⟨((7437 / 16384) : ℚ), ((18845 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2102
  apply criticalBallCertificate_not_mem (P := ⟨548753742704711741472768, 1390515568276226000814080, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2103 : ∀ c : ℂ, ‖c - (⟨((7437 / 16384) : ℚ), ((18847 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2103
  apply criticalBallCertificate_not_mem (P := ⟨548753742704711741472768, 1390663142228815677227008, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2104 : ∀ c : ℂ, ‖c - (⟨((7439 / 16384) : ℚ), ((18845 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2104
  apply criticalBallCertificate_not_mem (P := ⟨548901316657301417885696, 1390515568276226000814080, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2105 : ∀ c : ℂ, ‖c - (⟨((7439 / 16384) : ℚ), ((18847 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2105
  apply criticalBallCertificate_not_mem (P := ⟨548901316657301417885696, 1390663142228815677227008, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2106 : ∀ c : ℂ, ‖c - (⟨((3723 / 8192) : ℚ), ((9417 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2106
  apply criticalBallCertificate_not_mem (P := ⟨549417825491365285330944, 1389703911536982780542976, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2107 : ∀ c : ℂ, ‖c - (⟨((3723 / 8192) : ℚ), ((9419 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2107
  apply criticalBallCertificate_not_mem (P := ⟨549417825491365285330944, 1389999059442162133368832, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2108 : ∀ c : ℂ, ‖c - (⟨((7441 / 16384) : ℚ), ((9421 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2108
  apply criticalBallCertificate_not_mem (P := ⟨549048890609891094298624, 1390294207347341486194688, 164992694849423794353⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2109 : ∀ c : ℂ, ‖c - (⟨((7443 / 16384) : ℚ), ((9421 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2109
  apply criticalBallCertificate_not_mem (P := ⟨549196464562480770711552, 1390294207347341486194688, 164992694849423794353⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2110 : ∀ c : ℂ, ‖c - (⟨((7441 / 16384) : ℚ), ((18845 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2110
  apply criticalBallCertificate_not_mem (P := ⟨549048890609891094298624, 1390515568276226000814080, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2111 : ∀ c : ℂ, ‖c - (⟨((7441 / 16384) : ℚ), ((18847 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2111
  apply criticalBallCertificate_not_mem (P := ⟨549048890609891094298624, 1390663142228815677227008, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2112 : ∀ c : ℂ, ‖c - (⟨((7443 / 16384) : ℚ), ((18845 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2112
  apply criticalBallCertificate_not_mem (P := ⟨549196464562480770711552, 1390515568276226000814080, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2113 : ∀ c : ℂ, ‖c - (⟨((7443 / 16384) : ℚ), ((18847 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2113
  apply criticalBallCertificate_not_mem (P := ⟨549196464562480770711552, 1390663142228815677227008, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2114 : ∀ c : ℂ, ‖c - (⟨((7445 / 16384) : ℚ), ((9421 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2114
  apply criticalBallCertificate_not_mem (P := ⟨549344038515070447124480, 1390294207347341486194688, 164992694849423794353⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2115 : ∀ c : ℂ, ‖c - (⟨((7447 / 16384) : ℚ), ((9421 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2115
  apply criticalBallCertificate_not_mem (P := ⟨549491612467660123537408, 1390294207347341486194688, 164992694849423794353⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2116 : ∀ c : ℂ, ‖c - (⟨((7445 / 16384) : ℚ), ((9423 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2116
  apply criticalBallCertificate_not_mem (P := ⟨549344038515070447124480, 1390589355252520839020544, 164992694849423794353⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2117 : ∀ c : ℂ, ‖c - (⟨((7447 / 16384) : ℚ), ((9423 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2117
  apply criticalBallCertificate_not_mem (P := ⟨549491612467660123537408, 1390589355252520839020544, 164992694849423794353⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2118 : ∀ c : ℂ, ‖c - (⟨((3725 / 8192) : ℚ), ((9417 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2118
  apply criticalBallCertificate_not_mem (P := ⟨549712973396544638156800, 1389703911536982780542976, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2119 : ∀ c : ℂ, ‖c - (⟨((3725 / 8192) : ℚ), ((9419 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2119
  apply criticalBallCertificate_not_mem (P := ⟨549712973396544638156800, 1389999059442162133368832, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2120 : ∀ c : ℂ, ‖c - (⟨((3727 / 8192) : ℚ), ((9417 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2120
  apply criticalBallCertificate_not_mem (P := ⟨550008121301723990982656, 1389703911536982780542976, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2121 : ∀ c : ℂ, ‖c - (⟨((3727 / 8192) : ℚ), ((9419 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2121
  apply criticalBallCertificate_not_mem (P := ⟨550008121301723990982656, 1389999059442162133368832, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2122 : ∀ c : ℂ, ‖c - (⟨((3725 / 8192) : ℚ), ((9421 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2122
  apply criticalBallCertificate_not_mem (P := ⟨549712973396544638156800, 1390294207347341486194688, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2123 : ∀ c : ℂ, ‖c - (⟨((7449 / 16384) : ℚ), ((9423 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2123
  apply criticalBallCertificate_not_mem (P := ⟨549639186420249799950336, 1390589355252520839020544, 164992694849423794353⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2124 : ∀ c : ℂ, ‖c - (⟨((7451 / 16384) : ℚ), ((9423 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2124
  apply criticalBallCertificate_not_mem (P := ⟨549786760372839476363264, 1390589355252520839020544, 164992694849423794353⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2125 : ∀ c : ℂ, ‖c - (⟨((3727 / 8192) : ℚ), ((9421 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2125
  apply criticalBallCertificate_not_mem (P := ⟨550008121301723990982656, 1390294207347341486194688, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2126 : ∀ c : ℂ, ‖c - (⟨((3727 / 8192) : ℚ), ((9423 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2126
  apply criticalBallCertificate_not_mem (P := ⟨550008121301723990982656, 1390589355252520839020544, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2127 : ∀ c : ℂ, ‖c - (⟨((7437 / 16384) : ℚ), ((18849 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2127
  apply criticalBallCertificate_not_mem (P := ⟨548753742704711741472768, 1390810716181405353639936, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2128 : ∀ c : ℂ, ‖c - (⟨((7437 / 16384) : ℚ), ((18851 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2128
  apply criticalBallCertificate_not_mem (P := ⟨548753742704711741472768, 1390958290133995030052864, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2129 : ∀ c : ℂ, ‖c - (⟨((7439 / 16384) : ℚ), ((18849 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2129
  apply criticalBallCertificate_not_mem (P := ⟨548901316657301417885696, 1390810716181405353639936, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2130 : ∀ c : ℂ, ‖c - (⟨((7439 / 16384) : ℚ), ((18851 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2130
  apply criticalBallCertificate_not_mem (P := ⟨548901316657301417885696, 1390958290133995030052864, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2131 : ∀ c : ℂ, ‖c - (⟨((7437 / 16384) : ℚ), ((18853 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2131
  apply criticalBallCertificate_not_mem (P := ⟨548753742704711741472768, 1391105864086584706465792, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2132 : ∀ c : ℂ, ‖c - (⟨((7437 / 16384) : ℚ), ((18855 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2132
  apply criticalBallCertificate_not_mem (P := ⟨548753742704711741472768, 1391253438039174382878720, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2133 : ∀ c : ℂ, ‖c - (⟨((7439 / 16384) : ℚ), ((18853 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2133
  apply criticalBallCertificate_not_mem (P := ⟨548901316657301417885696, 1391105864086584706465792, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2134 : ∀ c : ℂ, ‖c - (⟨((7439 / 16384) : ℚ), ((18855 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2134
  apply criticalBallCertificate_not_mem (P := ⟨548901316657301417885696, 1391253438039174382878720, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2135 : ∀ c : ℂ, ‖c - (⟨((7441 / 16384) : ℚ), ((18849 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2135
  apply criticalBallCertificate_not_mem (P := ⟨549048890609891094298624, 1390810716181405353639936, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2136 : ∀ c : ℂ, ‖c - (⟨((7441 / 16384) : ℚ), ((18851 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2136
  apply criticalBallCertificate_not_mem (P := ⟨549048890609891094298624, 1390958290133995030052864, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2137 : ∀ c : ℂ, ‖c - (⟨((7443 / 16384) : ℚ), ((18849 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2137
  apply criticalBallCertificate_not_mem (P := ⟨549196464562480770711552, 1390810716181405353639936, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2138 : ∀ c : ℂ, ‖c - (⟨((7443 / 16384) : ℚ), ((18851 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2138
  apply criticalBallCertificate_not_mem (P := ⟨549196464562480770711552, 1390958290133995030052864, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2139 : ∀ c : ℂ, ‖c - (⟨((7441 / 16384) : ℚ), ((18853 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2139
  apply criticalBallCertificate_not_mem (P := ⟨549048890609891094298624, 1391105864086584706465792, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2140 : ∀ c : ℂ, ‖c - (⟨((7441 / 16384) : ℚ), ((18855 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2140
  apply criticalBallCertificate_not_mem (P := ⟨549048890609891094298624, 1391253438039174382878720, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2141 : ∀ c : ℂ, ‖c - (⟨((7443 / 16384) : ℚ), ((18853 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2141
  apply criticalBallCertificate_not_mem (P := ⟨549196464562480770711552, 1391105864086584706465792, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2142 : ∀ c : ℂ, ‖c - (⟨((7443 / 16384) : ℚ), ((18855 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2142
  apply criticalBallCertificate_not_mem (P := ⟨549196464562480770711552, 1391253438039174382878720, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2143 : ∀ c : ℂ, ‖c - (⟨((7445 / 16384) : ℚ), ((18849 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2143
  apply criticalBallCertificate_not_mem (P := ⟨549344038515070447124480, 1390810716181405353639936, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2144 : ∀ c : ℂ, ‖c - (⟨((7445 / 16384) : ℚ), ((18851 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2144
  apply criticalBallCertificate_not_mem (P := ⟨549344038515070447124480, 1390958290133995030052864, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2145 : ∀ c : ℂ, ‖c - (⟨((7447 / 16384) : ℚ), ((9425 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2145
  apply criticalBallCertificate_not_mem (P := ⟨549491612467660123537408, 1390884503157700191846400, 164992694849423794353⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2146 : ∀ c : ℂ, ‖c - (⟨((7445 / 16384) : ℚ), ((18853 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2146
  apply criticalBallCertificate_not_mem (P := ⟨549344038515070447124480, 1391105864086584706465792, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2147 : ∀ c : ℂ, ‖c - (⟨((7445 / 16384) : ℚ), ((18855 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2147
  apply criticalBallCertificate_not_mem (P := ⟨549344038515070447124480, 1391253438039174382878720, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2148 : ∀ c : ℂ, ‖c - (⟨((7447 / 16384) : ℚ), ((18853 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2148
  apply criticalBallCertificate_not_mem (P := ⟨549491612467660123537408, 1391105864086584706465792, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2149 : ∀ c : ℂ, ‖c - (⟨((7447 / 16384) : ℚ), ((18855 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2149
  apply criticalBallCertificate_not_mem (P := ⟨549491612467660123537408, 1391253438039174382878720, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2150 : ∀ c : ℂ, ‖c - (⟨((7449 / 16384) : ℚ), ((9425 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2150
  apply criticalBallCertificate_not_mem (P := ⟨549639186420249799950336, 1390884503157700191846400, 164992694849423794353⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2151 : ∀ c : ℂ, ‖c - (⟨((7451 / 16384) : ℚ), ((9425 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2151
  apply criticalBallCertificate_not_mem (P := ⟨549786760372839476363264, 1390884503157700191846400, 164992694849423794353⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2152 : ∀ c : ℂ, ‖c - (⟨((7449 / 16384) : ℚ), ((9427 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2152
  apply criticalBallCertificate_not_mem (P := ⟨549639186420249799950336, 1391179651062879544672256, 164992694849423794353⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2153 : ∀ c : ℂ, ‖c - (⟨((7451 / 16384) : ℚ), ((9427 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2153
  apply criticalBallCertificate_not_mem (P := ⟨549786760372839476363264, 1391179651062879544672256, 164992694849423794353⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2154 : ∀ c : ℂ, ‖c - (⟨((3727 / 8192) : ℚ), ((9425 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2154
  apply criticalBallCertificate_not_mem (P := ⟨550008121301723990982656, 1390884503157700191846400, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2155 : ∀ c : ℂ, ‖c - (⟨((7453 / 16384) : ℚ), ((9427 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2155
  apply criticalBallCertificate_not_mem (P := ⟨549934334325429152776192, 1391179651062879544672256, 164992694849423794353⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2156 : ∀ c : ℂ, ‖c - (⟨((7455 / 16384) : ℚ), ((9427 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2156
  apply criticalBallCertificate_not_mem (P := ⟨550081908278018829189120, 1391179651062879544672256, 164992694849423794353⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2157 : ∀ c : ℂ, ‖c - (⟨((3729 / 8192) : ℚ), ((9421 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2157
  apply criticalBallCertificate_not_mem (P := ⟨550303269206903343808512, 1390294207347341486194688, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2158 : ∀ c : ℂ, ‖c - (⟨((3729 / 8192) : ℚ), ((9423 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2158
  apply criticalBallCertificate_not_mem (P := ⟨550303269206903343808512, 1390589355252520839020544, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2159 : ∀ c : ℂ, ‖c - (⟨((3731 / 8192) : ℚ), ((9421 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2159
  apply criticalBallCertificate_not_mem (P := ⟨550598417112082696634368, 1390294207347341486194688, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2160 : ∀ c : ℂ, ‖c - (⟨((3731 / 8192) : ℚ), ((9423 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2160
  apply criticalBallCertificate_not_mem (P := ⟨550598417112082696634368, 1390589355252520839020544, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2161 : ∀ c : ℂ, ‖c - (⟨((3733 / 8192) : ℚ), ((9421 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2161
  apply criticalBallCertificate_not_mem (P := ⟨550893565017262049460224, 1390294207347341486194688, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2162 : ∀ c : ℂ, ‖c - (⟨((3733 / 8192) : ℚ), ((9423 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2162
  apply criticalBallCertificate_not_mem (P := ⟨550893565017262049460224, 1390589355252520839020544, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2163 : ∀ c : ℂ, ‖c - (⟨((3735 / 8192) : ℚ), ((4711 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2163
  apply criticalBallCertificate_not_mem (P := ⟨551188712922441402286080, 1390441781299931162607616, 329985389698847588705⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2164 : ∀ c : ℂ, ‖c - (⟨((1869 / 4096) : ℚ), ((4709 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2164
  apply criticalBallCertificate_not_mem (P := ⟨551631434780210431524864, 1389851485489572456955904, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2165 : ∀ c : ℂ, ‖c - (⟨((3737 / 8192) : ℚ), ((4711 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2165
  apply criticalBallCertificate_not_mem (P := ⟨551483860827620755111936, 1390441781299931162607616, 329985389698847588705⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2166 : ∀ c : ℂ, ‖c - (⟨((3739 / 8192) : ℚ), ((4711 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2166
  apply criticalBallCertificate_not_mem (P := ⟨551779008732800107937792, 1390441781299931162607616, 329985389698847588705⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2167 : ∀ c : ℂ, ‖c - (⟨((1871 / 4096) : ℚ), ((4709 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2167
  apply criticalBallCertificate_not_mem (P := ⟨552221730590569137176576, 1389851485489572456955904, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2168 : ∀ c : ℂ, ‖c - (⟨((1871 / 4096) : ℚ), ((4711 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2168
  apply criticalBallCertificate_not_mem (P := ⟨552221730590569137176576, 1390441781299931162607616, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2169 : ∀ c : ℂ, ‖c - (⟨((3729 / 8192) : ℚ), ((9425 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2169
  apply criticalBallCertificate_not_mem (P := ⟨550303269206903343808512, 1390884503157700191846400, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2170 : ∀ c : ℂ, ‖c - (⟨((3729 / 8192) : ℚ), ((9427 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2170
  apply criticalBallCertificate_not_mem (P := ⟨550303269206903343808512, 1391179651062879544672256, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2171 : ∀ c : ℂ, ‖c - (⟨((3731 / 8192) : ℚ), ((9425 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2171
  apply criticalBallCertificate_not_mem (P := ⟨550598417112082696634368, 1390884503157700191846400, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2172 : ∀ c : ℂ, ‖c - (⟨((3731 / 8192) : ℚ), ((9427 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2172
  apply criticalBallCertificate_not_mem (P := ⟨550598417112082696634368, 1391179651062879544672256, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2173 : ∀ c : ℂ, ‖c - (⟨((3731 / 8192) : ℚ), ((9429 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2173
  apply criticalBallCertificate_not_mem (P := ⟨550598417112082696634368, 1391474798968058897498112, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2174 : ∀ c : ℂ, ‖c - (⟨((3733 / 8192) : ℚ), ((9425 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2174
  apply criticalBallCertificate_not_mem (P := ⟨550893565017262049460224, 1390884503157700191846400, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2175 : ∀ c : ℂ, ‖c - (⟨((3733 / 8192) : ℚ), ((9427 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2175
  apply criticalBallCertificate_not_mem (P := ⟨550893565017262049460224, 1391179651062879544672256, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

end Submission.Obl.characteristic_ray_cover_first_quadrant_high
