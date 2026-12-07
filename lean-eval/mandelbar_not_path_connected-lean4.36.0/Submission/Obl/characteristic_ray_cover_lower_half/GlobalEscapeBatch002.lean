import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_lower_half.CriticalBallCertificate
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalEscapeData002

open Complex Set Filter Topology Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.characteristic_ray_cover_lower_half

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalEscape0256 : ∀ c : ℂ, ‖c - (⟨((-3299 / 2048) : ℚ), ((-27 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((659970779397695177407 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0256
  apply criticalBallCertificate_not_mem (P := ⟨-1947385878373369944997888, -31875973759370105192448, 1319941558795390354814⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0257 : ∀ c : ℂ, ‖c - (⟨((-3297 / 2048) : ℚ), ((-27 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((659970779397695177407 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0257
  apply criticalBallCertificate_not_mem (P := ⟨-1946205286752652533694464, -31875973759370105192448, 1319941558795390354814⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0258 : ∀ c : ℂ, ‖c - (⟨((-3299 / 2048) : ℚ), ((-25 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((659970779397695177407 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0258
  apply criticalBallCertificate_not_mem (P := ⟨-1947385878373369944997888, -29514790517935282585600, 1319941558795390354814⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0259 : ∀ c : ℂ, ‖c - (⟨((-3297 / 2048) : ℚ), ((-25 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((659970779397695177407 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0259
  apply criticalBallCertificate_not_mem (P := ⟨-1946205286752652533694464, -29514790517935282585600, 1319941558795390354814⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0260 : ∀ c : ℂ, ‖c - (⟨((-6619 / 4096) : ℚ), ((-91 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0260
  apply criticalBallCertificate_not_mem (P := ⟨-1953583984382136354340864, -26858459371321107152896, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0261 : ∀ c : ℂ, ‖c - (⟨((-6619 / 4096) : ℚ), ((-89 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0261
  apply criticalBallCertificate_not_mem (P := ⟨-1953583984382136354340864, -26268163560962401501184, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0262 : ∀ c : ℂ, ‖c - (⟨((-6617 / 4096) : ℚ), ((-45 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((10312043428088987147 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0262
  apply criticalBallCertificate_not_mem (P := ⟨-1952993688571777648689152, -26563311466141754327040, 659970779397695177408⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0263 : ∀ c : ℂ, ‖c - (⟨((-6623 / 4096) : ℚ), ((-87 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0263
  apply criticalBallCertificate_not_mem (P := ⟨-1954764576002853765644288, -25677867750603695849472, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0264 : ∀ c : ℂ, ‖c - (⟨((-6623 / 4096) : ℚ), ((-85 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0264
  apply criticalBallCertificate_not_mem (P := ⟨-1954764576002853765644288, -25087571940244990197760, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0265 : ∀ c : ℂ, ‖c - (⟨((-6621 / 4096) : ℚ), ((-87 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0265
  apply criticalBallCertificate_not_mem (P := ⟨-1954174280192495059992576, -25677867750603695849472, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0266 : ∀ c : ℂ, ‖c - (⟨((-6621 / 4096) : ℚ), ((-85 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0266
  apply criticalBallCertificate_not_mem (P := ⟨-1954174280192495059992576, -25087571940244990197760, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0267 : ∀ c : ℂ, ‖c - (⟨((-6623 / 4096) : ℚ), ((-83 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0267
  apply criticalBallCertificate_not_mem (P := ⟨-1954764576002853765644288, -24497276129886284546048, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0268 : ∀ c : ℂ, ‖c - (⟨((-6623 / 4096) : ℚ), ((-81 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0268
  apply criticalBallCertificate_not_mem (P := ⟨-1954764576002853765644288, -23906980319527578894336, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0269 : ∀ c : ℂ, ‖c - (⟨((-6621 / 4096) : ℚ), ((-83 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0269
  apply criticalBallCertificate_not_mem (P := ⟨-1954174280192495059992576, -24497276129886284546048, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0270 : ∀ c : ℂ, ‖c - (⟨((-6621 / 4096) : ℚ), ((-81 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0270
  apply criticalBallCertificate_not_mem (P := ⟨-1954174280192495059992576, -23906980319527578894336, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0271 : ∀ c : ℂ, ‖c - (⟨((-6619 / 4096) : ℚ), ((-87 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0271
  apply criticalBallCertificate_not_mem (P := ⟨-1953583984382136354340864, -25677867750603695849472, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0272 : ∀ c : ℂ, ‖c - (⟨((-6619 / 4096) : ℚ), ((-85 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0272
  apply criticalBallCertificate_not_mem (P := ⟨-1953583984382136354340864, -25087571940244990197760, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0273 : ∀ c : ℂ, ‖c - (⟨((-6617 / 4096) : ℚ), ((-87 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0273
  apply criticalBallCertificate_not_mem (P := ⟨-1952993688571777648689152, -25677867750603695849472, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0274 : ∀ c : ℂ, ‖c - (⟨((-6617 / 4096) : ℚ), ((-85 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0274
  apply criticalBallCertificate_not_mem (P := ⟨-1952993688571777648689152, -25087571940244990197760, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0275 : ∀ c : ℂ, ‖c - (⟨((-6619 / 4096) : ℚ), ((-83 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0275
  apply criticalBallCertificate_not_mem (P := ⟨-1953583984382136354340864, -24497276129886284546048, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0276 : ∀ c : ℂ, ‖c - (⟨((-6619 / 4096) : ℚ), ((-81 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0276
  apply criticalBallCertificate_not_mem (P := ⟨-1953583984382136354340864, -23906980319527578894336, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0277 : ∀ c : ℂ, ‖c - (⟨((-6617 / 4096) : ℚ), ((-83 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0277
  apply criticalBallCertificate_not_mem (P := ⟨-1952993688571777648689152, -24497276129886284546048, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0278 : ∀ c : ℂ, ‖c - (⟨((-6617 / 4096) : ℚ), ((-81 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0278
  apply criticalBallCertificate_not_mem (P := ⟨-1952993688571777648689152, -23906980319527578894336, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0279 : ∀ c : ℂ, ‖c - (⟨((-6615 / 4096) : ℚ), ((-47 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((10312043428088987147 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0279
  apply criticalBallCertificate_not_mem (P := ⟨-1952403392761418943037440, -27743903086859165630464, 659970779397695177408⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0280 : ∀ c : ℂ, ‖c - (⟨((-6613 / 4096) : ℚ), ((-47 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((10312043428088987147 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0280
  apply criticalBallCertificate_not_mem (P := ⟨-1951813096951060237385728, -27743903086859165630464, 659970779397695177408⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0281 : ∀ c : ℂ, ‖c - (⟨((-6615 / 4096) : ℚ), ((-45 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((10312043428088987147 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0281
  apply criticalBallCertificate_not_mem (P := ⟨-1952403392761418943037440, -26563311466141754327040, 659970779397695177408⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0282 : ∀ c : ℂ, ‖c - (⟨((-6613 / 4096) : ℚ), ((-45 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((10312043428088987147 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0282
  apply criticalBallCertificate_not_mem (P := ⟨-1951813096951060237385728, -26563311466141754327040, 659970779397695177408⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0283 : ∀ c : ℂ, ‖c - (⟨((-3305 / 2048) : ℚ), ((-47 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0283
  apply criticalBallCertificate_not_mem (P := ⟨-1950927653235522178908160, -27743903086859165630464, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0284 : ∀ c : ℂ, ‖c - (⟨((-3305 / 2048) : ℚ), ((-45 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0284
  apply criticalBallCertificate_not_mem (P := ⟨-1950927653235522178908160, -26563311466141754327040, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0285 : ∀ c : ℂ, ‖c - (⟨((-6615 / 4096) : ℚ), ((-43 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((10312043428088987147 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0285
  apply criticalBallCertificate_not_mem (P := ⟨-1952403392761418943037440, -25382719845424343023616, 659970779397695177408⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0286 : ∀ c : ℂ, ‖c - (⟨((-6613 / 4096) : ℚ), ((-43 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((10312043428088987147 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0286
  apply criticalBallCertificate_not_mem (P := ⟨-1951813096951060237385728, -25382719845424343023616, 659970779397695177408⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0287 : ∀ c : ℂ, ‖c - (⟨((-6615 / 4096) : ℚ), ((-83 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0287
  apply criticalBallCertificate_not_mem (P := ⟨-1952403392761418943037440, -24497276129886284546048, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0288 : ∀ c : ℂ, ‖c - (⟨((-6615 / 4096) : ℚ), ((-81 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0288
  apply criticalBallCertificate_not_mem (P := ⟨-1952403392761418943037440, -23906980319527578894336, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0289 : ∀ c : ℂ, ‖c - (⟨((-6613 / 4096) : ℚ), ((-83 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0289
  apply criticalBallCertificate_not_mem (P := ⟨-1951813096951060237385728, -24497276129886284546048, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0290 : ∀ c : ℂ, ‖c - (⟨((-6613 / 4096) : ℚ), ((-81 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0290
  apply criticalBallCertificate_not_mem (P := ⟨-1951813096951060237385728, -23906980319527578894336, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0291 : ∀ c : ℂ, ‖c - (⟨((-6611 / 4096) : ℚ), ((-43 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((10312043428088987147 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0291
  apply criticalBallCertificate_not_mem (P := ⟨-1951222801140701531734016, -25382719845424343023616, 659970779397695177408⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0292 : ∀ c : ℂ, ‖c - (⟨((-6609 / 4096) : ℚ), ((-43 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((10312043428088987147 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0292
  apply criticalBallCertificate_not_mem (P := ⟨-1950632505330342826082304, -25382719845424343023616, 659970779397695177408⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0293 : ∀ c : ℂ, ‖c - (⟨((-6623 / 4096) : ℚ), ((-79 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0293
  apply criticalBallCertificate_not_mem (P := ⟨-1954764576002853765644288, -23316684509168873242624, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0294 : ∀ c : ℂ, ‖c - (⟨((-6621 / 4096) : ℚ), ((-79 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0294
  apply criticalBallCertificate_not_mem (P := ⟨-1954174280192495059992576, -23316684509168873242624, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0295 : ∀ c : ℂ, ‖c - (⟨((-3303 / 2048) : ℚ), ((-47 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0295
  apply criticalBallCertificate_not_mem (P := ⟨-1949747061614804767604736, -27743903086859165630464, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0296 : ∀ c : ℂ, ‖c - (⟨((-3303 / 2048) : ℚ), ((-45 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0296
  apply criticalBallCertificate_not_mem (P := ⟨-1949747061614804767604736, -26563311466141754327040, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0297 : ∀ c : ℂ, ‖c - (⟨((-3301 / 2048) : ℚ), ((-47 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0297
  apply criticalBallCertificate_not_mem (P := ⟨-1948566469994087356301312, -27743903086859165630464, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0298 : ∀ c : ℂ, ‖c - (⟨((-3301 / 2048) : ℚ), ((-45 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0298
  apply criticalBallCertificate_not_mem (P := ⟨-1948566469994087356301312, -26563311466141754327040, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0299 : ∀ c : ℂ, ‖c - (⟨((-3303 / 2048) : ℚ), ((-43 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0299
  apply criticalBallCertificate_not_mem (P := ⟨-1949747061614804767604736, -25382719845424343023616, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0300 : ∀ c : ℂ, ‖c - (⟨((-3303 / 2048) : ℚ), ((-41 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0300
  apply criticalBallCertificate_not_mem (P := ⟨-1949747061614804767604736, -24202128224706931720192, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0301 : ∀ c : ℂ, ‖c - (⟨((-3301 / 2048) : ℚ), ((-43 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0301
  apply criticalBallCertificate_not_mem (P := ⟨-1948566469994087356301312, -25382719845424343023616, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0302 : ∀ c : ℂ, ‖c - (⟨((-3301 / 2048) : ℚ), ((-41 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0302
  apply criticalBallCertificate_not_mem (P := ⟨-1948566469994087356301312, -24202128224706931720192, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0303 : ∀ c : ℂ, ‖c - (⟨((-3299 / 2048) : ℚ), ((-23 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((659970779397695177407 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0303
  apply criticalBallCertificate_not_mem (P := ⟨-1947385878373369944997888, -27153607276500459978752, 1319941558795390354814⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0304 : ∀ c : ℂ, ‖c - (⟨((-3297 / 2048) : ℚ), ((-23 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((659970779397695177407 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0304
  apply criticalBallCertificate_not_mem (P := ⟨-1946205286752652533694464, -27153607276500459978752, 1319941558795390354814⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0305 : ∀ c : ℂ, ‖c - (⟨((-1647 / 1024) : ℚ), ((-31 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0305
  apply criticalBallCertificate_not_mem (P := ⟨-1944434399321576416739328, -36598340242239750406144, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0306 : ∀ c : ℂ, ‖c - (⟨((-1647 / 1024) : ℚ), ((-29 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0306
  apply criticalBallCertificate_not_mem (P := ⟨-1944434399321576416739328, -34237157000804927799296, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0307 : ∀ c : ℂ, ‖c - (⟨((-1645 / 1024) : ℚ), ((-31 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0307
  apply criticalBallCertificate_not_mem (P := ⟨-1942073216080141594132480, -36598340242239750406144, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0308 : ∀ c : ℂ, ‖c - (⟨((-1645 / 1024) : ℚ), ((-29 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0308
  apply criticalBallCertificate_not_mem (P := ⟨-1942073216080141594132480, -34237157000804927799296, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0309 : ∀ c : ℂ, ‖c - (⟨((-1647 / 1024) : ℚ), ((-27 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0309
  apply criticalBallCertificate_not_mem (P := ⟨-1944434399321576416739328, -31875973759370105192448, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0310 : ∀ c : ℂ, ‖c - (⟨((-1647 / 1024) : ℚ), ((-25 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0310
  apply criticalBallCertificate_not_mem (P := ⟨-1944434399321576416739328, -29514790517935282585600, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0311 : ∀ c : ℂ, ‖c - (⟨((-1645 / 1024) : ℚ), ((-27 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0311
  apply criticalBallCertificate_not_mem (P := ⟨-1942073216080141594132480, -31875973759370105192448, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0312 : ∀ c : ℂ, ‖c - (⟨((-1645 / 1024) : ℚ), ((-25 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0312
  apply criticalBallCertificate_not_mem (P := ⟨-1942073216080141594132480, -29514790517935282585600, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0313 : ∀ c : ℂ, ‖c - (⟨((-1643 / 1024) : ℚ), ((-31 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0313
  apply criticalBallCertificate_not_mem (P := ⟨-1939712032838706771525632, -36598340242239750406144, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0314 : ∀ c : ℂ, ‖c - (⟨((-1643 / 1024) : ℚ), ((-29 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0314
  apply criticalBallCertificate_not_mem (P := ⟨-1939712032838706771525632, -34237157000804927799296, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0315 : ∀ c : ℂ, ‖c - (⟨((-1641 / 1024) : ℚ), ((-31 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0315
  apply criticalBallCertificate_not_mem (P := ⟨-1937350849597271948918784, -36598340242239750406144, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0316 : ∀ c : ℂ, ‖c - (⟨((-1641 / 1024) : ℚ), ((-29 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0316
  apply criticalBallCertificate_not_mem (P := ⟨-1937350849597271948918784, -34237157000804927799296, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0317 : ∀ c : ℂ, ‖c - (⟨((-1643 / 1024) : ℚ), ((-27 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0317
  apply criticalBallCertificate_not_mem (P := ⟨-1939712032838706771525632, -31875973759370105192448, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0318 : ∀ c : ℂ, ‖c - (⟨((-1643 / 1024) : ℚ), ((-25 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0318
  apply criticalBallCertificate_not_mem (P := ⟨-1939712032838706771525632, -29514790517935282585600, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0319 : ∀ c : ℂ, ‖c - (⟨((-1641 / 1024) : ℚ), ((-27 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0319
  apply criticalBallCertificate_not_mem (P := ⟨-1937350849597271948918784, -31875973759370105192448, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0320 : ∀ c : ℂ, ‖c - (⟨((-1641 / 1024) : ℚ), ((-25 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0320
  apply criticalBallCertificate_not_mem (P := ⟨-1937350849597271948918784, -29514790517935282585600, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0321 : ∀ c : ℂ, ‖c - (⟨((-3295 / 2048) : ℚ), ((-23 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((659970779397695177407 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0321
  apply criticalBallCertificate_not_mem (P := ⟨-1945024695131935122391040, -27153607276500459978752, 1319941558795390354814⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0322 : ∀ c : ℂ, ‖c - (⟨((-3293 / 2048) : ℚ), ((-23 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((659970779397695177407 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0322
  apply criticalBallCertificate_not_mem (P := ⟨-1943844103511217711087616, -27153607276500459978752, 1319941558795390354814⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0323 : ∀ c : ℂ, ‖c - (⟨((-1645 / 1024) : ℚ), ((-23 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0323
  apply criticalBallCertificate_not_mem (P := ⟨-1942073216080141594132480, -27153607276500459978752, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0324 : ∀ c : ℂ, ‖c - (⟨((-1639 / 1024) : ℚ), ((-31 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0324
  apply criticalBallCertificate_not_mem (P := ⟨-1934989666355837126311936, -36598340242239750406144, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0325 : ∀ c : ℂ, ‖c - (⟨((-1639 / 1024) : ℚ), ((-29 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0325
  apply criticalBallCertificate_not_mem (P := ⟨-1934989666355837126311936, -34237157000804927799296, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0326 : ∀ c : ℂ, ‖c - (⟨((-1637 / 1024) : ℚ), ((-15 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((2639883117590780709627 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0326
  apply criticalBallCertificate_not_mem (P := ⟨-1932628483114402303705088, -35417748621522339102720, 2639883117590780709627⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0327 : ∀ c : ℂ, ‖c - (⟨((-407 / 256) : ℚ), ((-15 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0327
  apply criticalBallCertificate_not_mem (P := ⟨-1922003158527945601974272, -70835497243044678205440, 6678434726570384492724⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0328 : ∀ c : ℂ, ‖c - (⟨((-407 / 256) : ℚ), ((-13 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0328
  apply criticalBallCertificate_not_mem (P := ⟨-1922003158527945601974272, -61390764277305387778048, 6678434726570384492724⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0329 : ∀ c : ℂ, ‖c - (⟨((-405 / 256) : ℚ), ((-15 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0329
  apply criticalBallCertificate_not_mem (P := ⟨-1912558425562206311546880, -70835497243044678205440, 6678434726570384492724⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0330 : ∀ c : ℂ, ‖c - (⟨((-815 / 512) : ℚ), ((-11 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((5279766235181561419253 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0330
  apply criticalBallCertificate_not_mem (P := ⟨-1924364341769380424581120, -51946031311566097350656, 5279766235181561419253⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0331 : ∀ c : ℂ, ‖c - (⟨((-813 / 512) : ℚ), ((-23 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0331
  apply criticalBallCertificate_not_mem (P := ⟨-1919641975286510779367424, -54307214553000919957504, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0332 : ∀ c : ℂ, ‖c - (⟨((-813 / 512) : ℚ), ((-21 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0332
  apply criticalBallCertificate_not_mem (P := ⟨-1919641975286510779367424, -49584848070131274743808, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0333 : ∀ c : ℂ, ‖c - (⟨((-815 / 512) : ℚ), ((-19 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0333
  apply criticalBallCertificate_not_mem (P := ⟨-1924364341769380424581120, -44862481587261629530112, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0334 : ∀ c : ℂ, ‖c - (⟨((-815 / 512) : ℚ), ((-17 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0334
  apply criticalBallCertificate_not_mem (P := ⟨-1924364341769380424581120, -40140115104391984316416, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0335 : ∀ c : ℂ, ‖c - (⟨((-813 / 512) : ℚ), ((-19 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0335
  apply criticalBallCertificate_not_mem (P := ⟨-1919641975286510779367424, -44862481587261629530112, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0336 : ∀ c : ℂ, ‖c - (⟨((-813 / 512) : ℚ), ((-17 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0336
  apply criticalBallCertificate_not_mem (P := ⟨-1919641975286510779367424, -40140115104391984316416, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0337 : ∀ c : ℂ, ‖c - (⟨((-11 / 8) : ℚ), ((-7 / 8) : ℚ)⟩ : ℂ)‖ ≤ ((213709911250252303767137 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0337
  apply criticalBallCertificate_not_mem (P := ⟨-1662273001970115115220992, -1057810092162800527867904, 213709911250252303767137⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0338 : ∀ c : ℂ, ‖c - (⟨((-11 / 8) : ℚ), ((-5 / 8) : ℚ)⟩ : ℂ)‖ ≤ ((213709911250252303767137 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0338
  apply criticalBallCertificate_not_mem (P := ⟨-1662273001970115115220992, -755578637259143234191360, 213709911250252303767137⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0339 : ∀ c : ℂ, ‖c - (⟨((-9 / 8) : ℚ), ((-7 / 8) : ℚ)⟩ : ℂ)‖ ≤ ((213709911250252303767137 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0339
  apply criticalBallCertificate_not_mem (P := ⟨-1360041547066457821544448, -1057810092162800527867904, 213709911250252303767137⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0340 : ∀ c : ℂ, ‖c - (⟨((-9 / 8) : ℚ), ((-5 / 8) : ℚ)⟩ : ℂ)‖ ≤ ((213709911250252303767137 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0340
  apply criticalBallCertificate_not_mem (P := ⟨-1360041547066457821544448, -755578637259143234191360, 213709911250252303767137⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0341 : ∀ c : ℂ, ‖c - (⟨((-3 / 4) : ℚ), ((-7 / 4) : ℚ)⟩ : ℂ)‖ ≤ ((6678434726570384492723 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0341
  apply criticalBallCertificate_not_mem (P := ⟨-906694364710971881029632, -2115620184325601055735808, 427419822500504607534272⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0342 : ∀ c : ℂ, ‖c - (⟨((-3 / 4) : ℚ), ((-5 / 4) : ℚ)⟩ : ℂ)‖ ≤ ((6678434726570384492723 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0342
  apply criticalBallCertificate_not_mem (P := ⟨-906694364710971881029632, -1511157274518286468382720, 427419822500504607534272⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0343 : ∀ c : ℂ, ‖c - (⟨((-1 / 4) : ℚ), ((-7 / 4) : ℚ)⟩ : ℂ)‖ ≤ ((6678434726570384492723 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0343
  apply criticalBallCertificate_not_mem (P := ⟨-302231454903657293676544, -2115620184325601055735808, 427419822500504607534272⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0344 : ∀ c : ℂ, ‖c - (⟨((-3 / 8) : ℚ), ((-11 / 8) : ℚ)⟩ : ℂ)‖ ≤ ((213709911250252303767137 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0344
  apply criticalBallCertificate_not_mem (P := ⟨-453347182355485940514816, -1662273001970115115220992, 213709911250252303767137⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0345 : ∀ c : ℂ, ‖c - (⟨((-3 / 8) : ℚ), ((-9 / 8) : ℚ)⟩ : ℂ)‖ ≤ ((213709911250252303767137 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0345
  apply criticalBallCertificate_not_mem (P := ⟨-453347182355485940514816, -1360041547066457821544448, 213709911250252303767137⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0346 : ∀ c : ℂ, ‖c - (⟨((-1 / 8) : ℚ), ((-11 / 8) : ℚ)⟩ : ℂ)‖ ≤ ((213709911250252303767137 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0346
  apply criticalBallCertificate_not_mem (P := ⟨-151115727451828646838272, -1662273001970115115220992, 213709911250252303767137⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0347 : ∀ c : ℂ, ‖c - (⟨((-1 / 8) : ℚ), ((-9 / 8) : ℚ)⟩ : ℂ)‖ ≤ ((213709911250252303767137 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0347
  apply criticalBallCertificate_not_mem (P := ⟨-151115727451828646838272, -1360041547066457821544448, 213709911250252303767137⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0348 : ∀ c : ℂ, ‖c - (⟨((-7 / 8) : ℚ), ((-7 / 8) : ℚ)⟩ : ℂ)‖ ≤ ((213709911250252303767137 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0348
  apply criticalBallCertificate_not_mem (P := ⟨-1057810092162800527867904, -1057810092162800527867904, 213709911250252303767137⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0349 : ∀ c : ℂ, ‖c - (⟨((-5 / 8) : ℚ), ((-7 / 8) : ℚ)⟩ : ℂ)‖ ≤ ((213709911250252303767137 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0349
  apply criticalBallCertificate_not_mem (P := ⟨-755578637259143234191360, -1057810092162800527867904, 213709911250252303767137⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

end Submission.Obl.characteristic_ray_cover_lower_half
