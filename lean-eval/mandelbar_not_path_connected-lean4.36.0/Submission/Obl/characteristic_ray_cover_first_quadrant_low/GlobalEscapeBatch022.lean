import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.CriticalBallCertificate
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalEscapeData022

open Complex Set Filter Topology Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.characteristic_ray_cover_first_quadrant_low

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalEscape2907 : ∀ c : ℂ, ‖c - (⟨((9 / 8) : ℚ), ((1 / 8) : ℚ)⟩ : ℂ)‖ ≤ ((213709911250252303767137 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2907
  apply criticalBallCertificate_not_mem (P := ⟨1360041547066457821544448, 151115727451828646838272, 213709911250252303767137⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2908 : ∀ c : ℂ, ‖c - (⟨((9 / 8) : ℚ), ((3 / 8) : ℚ)⟩ : ℂ)‖ ≤ ((213709911250252303767137 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2908
  apply criticalBallCertificate_not_mem (P := ⟨1360041547066457821544448, 453347182355485940514816, 213709911250252303767137⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2909 : ∀ c : ℂ, ‖c - (⟨((11 / 8) : ℚ), ((1 / 4) : ℚ)⟩ : ℂ)‖ ≤ ((337905039051619930832105 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2909
  apply criticalBallCertificate_not_mem (P := ⟨1662273001970115115220992, 302231454903657293676544, 337905039051619930832105⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2910 : ∀ c : ℂ, ‖c - (⟨((9 / 8) : ℚ), ((5 / 8) : ℚ)⟩ : ℂ)‖ ≤ ((213709911250252303767137 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2910
  apply criticalBallCertificate_not_mem (P := ⟨1360041547066457821544448, 755578637259143234191360, 213709911250252303767137⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2911 : ∀ c : ℂ, ‖c - (⟨((11 / 8) : ℚ), ((5 / 8) : ℚ)⟩ : ℂ)‖ ≤ ((213709911250252303767137 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2911
  apply criticalBallCertificate_not_mem (P := ⟨1662273001970115115220992, 755578637259143234191360, 213709911250252303767137⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2912 : ∀ c : ℂ, ‖c - (⟨((11 / 8) : ℚ), ((7 / 8) : ℚ)⟩ : ℂ)‖ ≤ ((213709911250252303767137 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2912
  apply criticalBallCertificate_not_mem (P := ⟨1662273001970115115220992, 1057810092162800527867904, 213709911250252303767137⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2913 : ∀ c : ℂ, ‖c - (⟨((7 / 4) : ℚ), ((1 / 4) : ℚ)⟩ : ℂ)‖ ≤ ((6678434726570384492723 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2913
  apply criticalBallCertificate_not_mem (P := ⟨2115620184325601055735808, 302231454903657293676544, 427419822500504607534272⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2914 : ∀ c : ℂ, ‖c - (⟨((7 / 4) : ℚ), ((3 / 4) : ℚ)⟩ : ℂ)‖ ≤ ((6678434726570384492723 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2914
  apply criticalBallCertificate_not_mem (P := ⟨2115620184325601055735808, 906694364710971881029632, 427419822500504607534272⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

end Submission.Obl.characteristic_ray_cover_first_quadrant_low
