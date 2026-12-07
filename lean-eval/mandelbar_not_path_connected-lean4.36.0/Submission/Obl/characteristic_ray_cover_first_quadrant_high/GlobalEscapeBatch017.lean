import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_first_quadrant_high.CriticalBallCertificate
import Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalEscapeData017

open Complex Set Filter Topology Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.characteristic_ray_cover_first_quadrant_high

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalEscape2176 : ∀ c : ℂ, ‖c - (⟨((3735 / 8192) : ℚ), ((9425 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2176
  apply criticalBallCertificate_not_mem (P := ⟨551188712922441402286080, 1390884503157700191846400, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2177 : ∀ c : ℂ, ‖c - (⟨((3735 / 8192) : ℚ), ((9427 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2177
  apply criticalBallCertificate_not_mem (P := ⟨551188712922441402286080, 1391179651062879544672256, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2178 : ∀ c : ℂ, ‖c - (⟨((3733 / 8192) : ℚ), ((9429 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2178
  apply criticalBallCertificate_not_mem (P := ⟨550893565017262049460224, 1391474798968058897498112, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2179 : ∀ c : ℂ, ‖c - (⟨((3733 / 8192) : ℚ), ((9431 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2179
  apply criticalBallCertificate_not_mem (P := ⟨550893565017262049460224, 1391769946873238250323968, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2180 : ∀ c : ℂ, ‖c - (⟨((3735 / 8192) : ℚ), ((9429 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2180
  apply criticalBallCertificate_not_mem (P := ⟨551188712922441402286080, 1391474798968058897498112, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2181 : ∀ c : ℂ, ‖c - (⟨((3735 / 8192) : ℚ), ((9431 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2181
  apply criticalBallCertificate_not_mem (P := ⟨551188712922441402286080, 1391769946873238250323968, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2182 : ∀ c : ℂ, ‖c - (⟨((3737 / 8192) : ℚ), ((9425 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2182
  apply criticalBallCertificate_not_mem (P := ⟨551483860827620755111936, 1390884503157700191846400, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2183 : ∀ c : ℂ, ‖c - (⟨((3737 / 8192) : ℚ), ((9427 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2183
  apply criticalBallCertificate_not_mem (P := ⟨551483860827620755111936, 1391179651062879544672256, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2184 : ∀ c : ℂ, ‖c - (⟨((3739 / 8192) : ℚ), ((4713 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2184
  apply criticalBallCertificate_not_mem (P := ⟨551779008732800107937792, 1391032077110289868259328, 329985389698847588705⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2185 : ∀ c : ℂ, ‖c - (⟨((3737 / 8192) : ℚ), ((9429 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2185
  apply criticalBallCertificate_not_mem (P := ⟨551483860827620755111936, 1391474798968058897498112, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2186 : ∀ c : ℂ, ‖c - (⟨((3737 / 8192) : ℚ), ((9431 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2186
  apply criticalBallCertificate_not_mem (P := ⟨551483860827620755111936, 1391769946873238250323968, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2187 : ∀ c : ℂ, ‖c - (⟨((3739 / 8192) : ℚ), ((4715 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2187
  apply criticalBallCertificate_not_mem (P := ⟨551779008732800107937792, 1391622372920648573911040, 329985389698847588705⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2188 : ∀ c : ℂ, ‖c - (⟨((1871 / 4096) : ℚ), ((4713 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2188
  apply criticalBallCertificate_not_mem (P := ⟨552221730590569137176576, 1391032077110289868259328, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2189 : ∀ c : ℂ, ‖c - (⟨((1871 / 4096) : ℚ), ((4715 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2189
  apply criticalBallCertificate_not_mem (P := ⟨552221730590569137176576, 1391622372920648573911040, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2190 : ∀ c : ℂ, ‖c - (⟨((3737 / 8192) : ℚ), ((9433 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2190
  apply criticalBallCertificate_not_mem (P := ⟨551483860827620755111936, 1392065094778417603149824, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2191 : ∀ c : ℂ, ‖c - (⟨((3737 / 8192) : ℚ), ((9435 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2191
  apply criticalBallCertificate_not_mem (P := ⟨551483860827620755111936, 1392360242683596955975680, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2192 : ∀ c : ℂ, ‖c - (⟨((3739 / 8192) : ℚ), ((9433 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2192
  apply criticalBallCertificate_not_mem (P := ⟨551779008732800107937792, 1392065094778417603149824, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2193 : ∀ c : ℂ, ‖c - (⟨((3739 / 8192) : ℚ), ((9435 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2193
  apply criticalBallCertificate_not_mem (P := ⟨551779008732800107937792, 1392360242683596955975680, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2194 : ∀ c : ℂ, ‖c - (⟨((3741 / 8192) : ℚ), ((4717 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2194
  apply criticalBallCertificate_not_mem (P := ⟨552074156637979460763648, 1392212668731007279562752, 329985389698847588705⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2195 : ∀ c : ℂ, ‖c - (⟨((3743 / 8192) : ℚ), ((4717 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2195
  apply criticalBallCertificate_not_mem (P := ⟨552369304543158813589504, 1392212668731007279562752, 329985389698847588705⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2196 : ∀ c : ℂ, ‖c - (⟨((939 / 2048) : ℚ), ((2353 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2196
  apply criticalBallCertificate_not_mem (P := ⟨554287765926824606957568, 1388966041774034398478336, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2197 : ∀ c : ℂ, ‖c - (⟨((939 / 2048) : ℚ), ((2355 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2197
  apply criticalBallCertificate_not_mem (P := ⟨554287765926824606957568, 1390146633394751809781760, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2198 : ∀ c : ℂ, ‖c - (⟨((1873 / 4096) : ℚ), ((4713 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2198
  apply criticalBallCertificate_not_mem (P := ⟨552812026400927842828288, 1391032077110289868259328, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2199 : ∀ c : ℂ, ‖c - (⟨((1873 / 4096) : ℚ), ((4715 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2199
  apply criticalBallCertificate_not_mem (P := ⟨552812026400927842828288, 1391622372920648573911040, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2200 : ∀ c : ℂ, ‖c - (⟨((1875 / 4096) : ℚ), ((4713 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2200
  apply criticalBallCertificate_not_mem (P := ⟨553402322211286548480000, 1391032077110289868259328, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2201 : ∀ c : ℂ, ‖c - (⟨((1875 / 4096) : ℚ), ((4715 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2201
  apply criticalBallCertificate_not_mem (P := ⟨553402322211286548480000, 1391622372920648573911040, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2202 : ∀ c : ℂ, ‖c - (⟨((1873 / 4096) : ℚ), ((4717 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2202
  apply criticalBallCertificate_not_mem (P := ⟨552812026400927842828288, 1392212668731007279562752, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2203 : ∀ c : ℂ, ‖c - (⟨((1873 / 4096) : ℚ), ((4719 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2203
  apply criticalBallCertificate_not_mem (P := ⟨552812026400927842828288, 1392802964541365985214464, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2204 : ∀ c : ℂ, ‖c - (⟨((1875 / 4096) : ℚ), ((4717 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2204
  apply criticalBallCertificate_not_mem (P := ⟨553402322211286548480000, 1392212668731007279562752, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2205 : ∀ c : ℂ, ‖c - (⟨((1875 / 4096) : ℚ), ((4719 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2205
  apply criticalBallCertificate_not_mem (P := ⟨553402322211286548480000, 1392802964541365985214464, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2206 : ∀ c : ℂ, ‖c - (⟨((1877 / 4096) : ℚ), ((2357 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((10312043428088987147 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2206
  apply criticalBallCertificate_not_mem (P := ⟨553992618021645254131712, 1391327225015469221085184, 659970779397695177408⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2207 : ∀ c : ℂ, ‖c - (⟨((1879 / 4096) : ℚ), ((2357 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((10312043428088987147 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2207
  apply criticalBallCertificate_not_mem (P := ⟨554582913832003959783424, 1391327225015469221085184, 659970779397695177408⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2208 : ∀ c : ℂ, ‖c - (⟨((1877 / 4096) : ℚ), ((4717 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2208
  apply criticalBallCertificate_not_mem (P := ⟨553992618021645254131712, 1392212668731007279562752, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2209 : ∀ c : ℂ, ‖c - (⟨((1877 / 4096) : ℚ), ((4719 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2209
  apply criticalBallCertificate_not_mem (P := ⟨553992618021645254131712, 1392802964541365985214464, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2210 : ∀ c : ℂ, ‖c - (⟨((1879 / 4096) : ℚ), ((2359 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((10312043428088987147 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2210
  apply criticalBallCertificate_not_mem (P := ⟨554582913832003959783424, 1392507816636186632388608, 659970779397695177408⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2211 : ∀ c : ℂ, ‖c - (⟨((941 / 2048) : ℚ), ((2357 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2211
  apply criticalBallCertificate_not_mem (P := ⟨555468357547542018260992, 1391327225015469221085184, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2212 : ∀ c : ℂ, ‖c - (⟨((941 / 2048) : ℚ), ((2359 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2212
  apply criticalBallCertificate_not_mem (P := ⟨555468357547542018260992, 1392507816636186632388608, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2213 : ∀ c : ℂ, ‖c - (⟨((943 / 2048) : ℚ), ((2357 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2213
  apply criticalBallCertificate_not_mem (P := ⟨556648949168259429564416, 1391327225015469221085184, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2214 : ∀ c : ℂ, ‖c - (⟨((943 / 2048) : ℚ), ((2359 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2214
  apply criticalBallCertificate_not_mem (P := ⟨556648949168259429564416, 1392507816636186632388608, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2215 : ∀ c : ℂ, ‖c - (⟨((1875 / 4096) : ℚ), ((4721 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2215
  apply criticalBallCertificate_not_mem (P := ⟨553402322211286548480000, 1393393260351724690866176, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2216 : ∀ c : ℂ, ‖c - (⟨((1875 / 4096) : ℚ), ((4723 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2216
  apply criticalBallCertificate_not_mem (P := ⟨553402322211286548480000, 1393983556162083396517888, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2217 : ∀ c : ℂ, ‖c - (⟨((1877 / 4096) : ℚ), ((4721 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2217
  apply criticalBallCertificate_not_mem (P := ⟨553992618021645254131712, 1393393260351724690866176, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2218 : ∀ c : ℂ, ‖c - (⟨((1877 / 4096) : ℚ), ((4723 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2218
  apply criticalBallCertificate_not_mem (P := ⟨553992618021645254131712, 1393983556162083396517888, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2219 : ∀ c : ℂ, ‖c - (⟨((1879 / 4096) : ℚ), ((2361 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((10312043428088987147 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2219
  apply criticalBallCertificate_not_mem (P := ⟨554582913832003959783424, 1393688408256904043692032, 659970779397695177408⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2220 : ∀ c : ℂ, ‖c - (⟨((1877 / 4096) : ℚ), ((4725 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2220
  apply criticalBallCertificate_not_mem (P := ⟨553992618021645254131712, 1394573851972442102169600, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2221 : ∀ c : ℂ, ‖c - (⟨((1877 / 4096) : ℚ), ((4727 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2221
  apply criticalBallCertificate_not_mem (P := ⟨553992618021645254131712, 1395164147782800807821312, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2222 : ∀ c : ℂ, ‖c - (⟨((1879 / 4096) : ℚ), ((4725 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2222
  apply criticalBallCertificate_not_mem (P := ⟨554582913832003959783424, 1394573851972442102169600, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2223 : ∀ c : ℂ, ‖c - (⟨((1879 / 4096) : ℚ), ((4727 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2223
  apply criticalBallCertificate_not_mem (P := ⟨554582913832003959783424, 1395164147782800807821312, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2224 : ∀ c : ℂ, ‖c - (⟨((941 / 2048) : ℚ), ((2361 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2224
  apply criticalBallCertificate_not_mem (P := ⟨555468357547542018260992, 1393688408256904043692032, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2225 : ∀ c : ℂ, ‖c - (⟨((1881 / 4096) : ℚ), ((2363 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((10312043428088987147 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2225
  apply criticalBallCertificate_not_mem (P := ⟨555173209642362665435136, 1394868999877621454995456, 659970779397695177408⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2226 : ∀ c : ℂ, ‖c - (⟨((1883 / 4096) : ℚ), ((2363 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((10312043428088987147 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2226
  apply criticalBallCertificate_not_mem (P := ⟨555763505452721371086848, 1394868999877621454995456, 659970779397695177408⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2227 : ∀ c : ℂ, ‖c - (⟨((943 / 2048) : ℚ), ((2361 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2227
  apply criticalBallCertificate_not_mem (P := ⟨556648949168259429564416, 1393688408256904043692032, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2228 : ∀ c : ℂ, ‖c - (⟨((943 / 2048) : ℚ), ((2363 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2228
  apply criticalBallCertificate_not_mem (P := ⟨556648949168259429564416, 1394868999877621454995456, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2229 : ∀ c : ℂ, ‖c - (⟨((943 / 2048) : ℚ), ((2365 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2229
  apply criticalBallCertificate_not_mem (P := ⟨556648949168259429564416, 1396049591498338866298880, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2230 : ∀ c : ℂ, ‖c - (⟨((943 / 2048) : ℚ), ((2367 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2230
  apply criticalBallCertificate_not_mem (P := ⟨556648949168259429564416, 1397230183119056277602304, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2231 : ∀ c : ℂ, ‖c - (⟨((475 / 1024) : ℚ), ((1177 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2231
  apply criticalBallCertificate_not_mem (P := ⟨560781019840770369126400, 1389556337584393104130048, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2232 : ∀ c : ℂ, ‖c - (⟨((475 / 1024) : ℚ), ((1179 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2232
  apply criticalBallCertificate_not_mem (P := ⟨560781019840770369126400, 1391917520825827926736896, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2233 : ∀ c : ℂ, ‖c - (⟨((945 / 2048) : ℚ), ((2361 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2233
  apply criticalBallCertificate_not_mem (P := ⟨557829540788976840867840, 1393688408256904043692032, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2234 : ∀ c : ℂ, ‖c - (⟨((945 / 2048) : ℚ), ((2363 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2234
  apply criticalBallCertificate_not_mem (P := ⟨557829540788976840867840, 1394868999877621454995456, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2235 : ∀ c : ℂ, ‖c - (⟨((947 / 2048) : ℚ), ((1181 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((659970779397695177407 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2235
  apply criticalBallCertificate_not_mem (P := ⟨559010132409694252171264, 1394278704067262749343744, 1319941558795390354814⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2236 : ∀ c : ℂ, ‖c - (⟨((945 / 2048) : ℚ), ((2365 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2236
  apply criticalBallCertificate_not_mem (P := ⟨557829540788976840867840, 1396049591498338866298880, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2237 : ∀ c : ℂ, ‖c - (⟨((945 / 2048) : ℚ), ((2367 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2237
  apply criticalBallCertificate_not_mem (P := ⟨557829540788976840867840, 1397230183119056277602304, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2238 : ∀ c : ℂ, ‖c - (⟨((947 / 2048) : ℚ), ((1183 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((659970779397695177407 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2238
  apply criticalBallCertificate_not_mem (P := ⟨559010132409694252171264, 1396639887308697571950592, 1319941558795390354814⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2239 : ∀ c : ℂ, ‖c - (⟨((949 / 2048) : ℚ), ((1183 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((659970779397695177407 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2239
  apply criticalBallCertificate_not_mem (P := ⟨560190724030411663474688, 1396639887308697571950592, 1319941558795390354814⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2240 : ∀ c : ℂ, ‖c - (⟨((951 / 2048) : ℚ), ((1183 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((659970779397695177407 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2240
  apply criticalBallCertificate_not_mem (P := ⟨561371315651129074778112, 1396639887308697571950592, 1319941558795390354814⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2241 : ∀ c : ℂ, ‖c - (⟨((477 / 1024) : ℚ), ((1181 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2241
  apply criticalBallCertificate_not_mem (P := ⟨563142203082205191733248, 1394278704067262749343744, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2242 : ∀ c : ℂ, ‖c - (⟨((477 / 1024) : ℚ), ((1183 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2242
  apply criticalBallCertificate_not_mem (P := ⟨563142203082205191733248, 1396639887308697571950592, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2243 : ∀ c : ℂ, ‖c - (⟨((479 / 1024) : ℚ), ((591 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((2639883117590780709627 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2243
  apply criticalBallCertificate_not_mem (P := ⟨565503386323640014340096, 1395459295687980160647168, 2639883117590780709627⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2244 : ∀ c : ℂ, ‖c - (⟨((945 / 2048) : ℚ), ((2369 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2244
  apply criticalBallCertificate_not_mem (P := ⟨557829540788976840867840, 1398410774739773688905728, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2245 : ∀ c : ℂ, ‖c - (⟨((945 / 2048) : ℚ), ((2371 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2245
  apply criticalBallCertificate_not_mem (P := ⟨557829540788976840867840, 1399591366360491100209152, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2246 : ∀ c : ℂ, ‖c - (⟨((947 / 2048) : ℚ), ((1185 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((659970779397695177407 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2246
  apply criticalBallCertificate_not_mem (P := ⟨559010132409694252171264, 1399001070550132394557440, 1319941558795390354814⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2247 : ∀ c : ℂ, ‖c - (⟨((475 / 1024) : ℚ), ((1185 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2247
  apply criticalBallCertificate_not_mem (P := ⟨560781019840770369126400, 1399001070550132394557440, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2248 : ∀ c : ℂ, ‖c - (⟨((475 / 1024) : ℚ), ((1187 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2248
  apply criticalBallCertificate_not_mem (P := ⟨560781019840770369126400, 1401362253791567217164288, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2249 : ∀ c : ℂ, ‖c - (⟨((473 / 1024) : ℚ), ((1189 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2249
  apply criticalBallCertificate_not_mem (P := ⟨558419836599335546519552, 1403723437033002039771136, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2250 : ∀ c : ℂ, ‖c - (⟨((473 / 1024) : ℚ), ((1191 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2250
  apply criticalBallCertificate_not_mem (P := ⟨558419836599335546519552, 1406084620274436862377984, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2251 : ∀ c : ℂ, ‖c - (⟨((475 / 1024) : ℚ), ((1189 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2251
  apply criticalBallCertificate_not_mem (P := ⟨560781019840770369126400, 1403723437033002039771136, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2252 : ∀ c : ℂ, ‖c - (⟨((475 / 1024) : ℚ), ((1191 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2252
  apply criticalBallCertificate_not_mem (P := ⟨560781019840770369126400, 1406084620274436862377984, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2253 : ∀ c : ℂ, ‖c - (⟨((477 / 1024) : ℚ), ((1185 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2253
  apply criticalBallCertificate_not_mem (P := ⟨563142203082205191733248, 1399001070550132394557440, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2254 : ∀ c : ℂ, ‖c - (⟨((477 / 1024) : ℚ), ((1187 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2254
  apply criticalBallCertificate_not_mem (P := ⟨563142203082205191733248, 1401362253791567217164288, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2255 : ∀ c : ℂ, ‖c - (⟨((479 / 1024) : ℚ), ((1185 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2255
  apply criticalBallCertificate_not_mem (P := ⟨565503386323640014340096, 1399001070550132394557440, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2256 : ∀ c : ℂ, ‖c - (⟨((479 / 1024) : ℚ), ((1187 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2256
  apply criticalBallCertificate_not_mem (P := ⟨565503386323640014340096, 1401362253791567217164288, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2257 : ∀ c : ℂ, ‖c - (⟨((477 / 1024) : ℚ), ((1189 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2257
  apply criticalBallCertificate_not_mem (P := ⟨563142203082205191733248, 1403723437033002039771136, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2258 : ∀ c : ℂ, ‖c - (⟨((477 / 1024) : ℚ), ((1191 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2258
  apply criticalBallCertificate_not_mem (P := ⟨563142203082205191733248, 1406084620274436862377984, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2259 : ∀ c : ℂ, ‖c - (⟨((479 / 1024) : ℚ), ((595 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((2639883117590780709627 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2259
  apply criticalBallCertificate_not_mem (P := ⟨565503386323640014340096, 1404904028653719451074560, 2639883117590780709627⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2260 : ∀ c : ℂ, ‖c - (⟨((237 / 512) : ℚ), ((599 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2260
  apply criticalBallCertificate_not_mem (P := ⟨559600428220052957822976, 1414348761619458741501952, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2261 : ∀ c : ℂ, ‖c - (⟨((477 / 1024) : ℚ), ((597 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((2639883117590780709627 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2261
  apply criticalBallCertificate_not_mem (P := ⟨563142203082205191733248, 1409626395136589096288256, 2639883117590780709627⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2262 : ∀ c : ℂ, ‖c - (⟨((479 / 1024) : ℚ), ((597 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((2639883117590780709627 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2262
  apply criticalBallCertificate_not_mem (P := ⟨565503386323640014340096, 1409626395136589096288256, 2639883117590780709627⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2263 : ∀ c : ℂ, ‖c - (⟨((239 / 512) : ℚ), ((599 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2263
  apply criticalBallCertificate_not_mem (P := ⟨564322794702922603036672, 1414348761619458741501952, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2264 : ∀ c : ℂ, ‖c - (⟨((481 / 1024) : ℚ), ((595 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((2639883117590780709627 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2264
  apply criticalBallCertificate_not_mem (P := ⟨567864569565074836946944, 1404904028653719451074560, 2639883117590780709627⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2265 : ∀ c : ℂ, ‖c - (⟨((483 / 1024) : ℚ), ((595 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((2639883117590780709627 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2265
  apply criticalBallCertificate_not_mem (P := ⟨570225752806509659553792, 1404904028653719451074560, 2639883117590780709627⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2266 : ∀ c : ℂ, ‖c - (⟨((243 / 512) : ℚ), ((593 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2266
  apply criticalBallCertificate_not_mem (P := ⟨573767527668661893464064, 1400181662170849805860864, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2267 : ∀ c : ℂ, ‖c - (⟨((243 / 512) : ℚ), ((595 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2267
  apply criticalBallCertificate_not_mem (P := ⟨573767527668661893464064, 1404904028653719451074560, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2268 : ∀ c : ℂ, ‖c - (⟨((241 / 512) : ℚ), ((597 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2268
  apply criticalBallCertificate_not_mem (P := ⟨569045161185792248250368, 1409626395136589096288256, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2269 : ∀ c : ℂ, ‖c - (⟨((241 / 512) : ℚ), ((599 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2269
  apply criticalBallCertificate_not_mem (P := ⟨569045161185792248250368, 1414348761619458741501952, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2270 : ∀ c : ℂ, ‖c - (⟨((243 / 512) : ℚ), ((597 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2270
  apply criticalBallCertificate_not_mem (P := ⟨573767527668661893464064, 1409626395136589096288256, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2271 : ∀ c : ℂ, ‖c - (⟨((243 / 512) : ℚ), ((599 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2271
  apply criticalBallCertificate_not_mem (P := ⟨573767527668661893464064, 1414348761619458741501952, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2272 : ∀ c : ℂ, ‖c - (⟨((245 / 512) : ℚ), ((597 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2272
  apply criticalBallCertificate_not_mem (P := ⟨578489894151531538677760, 1409626395136589096288256, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2273 : ∀ c : ℂ, ‖c - (⟨((245 / 512) : ℚ), ((599 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2273
  apply criticalBallCertificate_not_mem (P := ⟨578489894151531538677760, 1414348761619458741501952, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2274 : ∀ c : ℂ, ‖c - (⟨((247 / 512) : ℚ), ((597 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2274
  apply criticalBallCertificate_not_mem (P := ⟨583212260634401183891456, 1409626395136589096288256, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2275 : ∀ c : ℂ, ‖c - (⟨((247 / 512) : ℚ), ((599 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2275
  apply criticalBallCertificate_not_mem (P := ⟨583212260634401183891456, 1414348761619458741501952, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2276 : ∀ c : ℂ, ‖c - (⟨((241 / 512) : ℚ), ((601 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2276
  apply criticalBallCertificate_not_mem (P := ⟨569045161185792248250368, 1419071128102328386715648, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2277 : ∀ c : ℂ, ‖c - (⟨((241 / 512) : ℚ), ((603 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2277
  apply criticalBallCertificate_not_mem (P := ⟨569045161185792248250368, 1423793494585198031929344, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2278 : ∀ c : ℂ, ‖c - (⟨((243 / 512) : ℚ), ((601 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2278
  apply criticalBallCertificate_not_mem (P := ⟨573767527668661893464064, 1419071128102328386715648, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2279 : ∀ c : ℂ, ‖c - (⟨((243 / 512) : ℚ), ((603 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2279
  apply criticalBallCertificate_not_mem (P := ⟨573767527668661893464064, 1423793494585198031929344, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2280 : ∀ c : ℂ, ‖c - (⟨((241 / 512) : ℚ), ((303 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((5279766235181561419253 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2280
  apply criticalBallCertificate_not_mem (P := ⟨569045161185792248250368, 1430877044309502499749888, 5279766235181561419253⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2281 : ∀ c : ℂ, ‖c - (⟨((243 / 512) : ℚ), ((303 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((5279766235181561419253 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2281
  apply criticalBallCertificate_not_mem (P := ⟨573767527668661893464064, 1430877044309502499749888, 5279766235181561419253⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2282 : ∀ c : ℂ, ‖c - (⟨((245 / 512) : ℚ), ((301 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((5279766235181561419253 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2282
  apply criticalBallCertificate_not_mem (P := ⟨578489894151531538677760, 1421432311343763209322496, 5279766235181561419253⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2283 : ∀ c : ℂ, ‖c - (⟨((247 / 512) : ℚ), ((301 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((5279766235181561419253 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2283
  apply criticalBallCertificate_not_mem (P := ⟨583212260634401183891456, 1421432311343763209322496, 5279766235181561419253⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2284 : ∀ c : ℂ, ‖c - (⟨((245 / 512) : ℚ), ((303 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((5279766235181561419253 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2284
  apply criticalBallCertificate_not_mem (P := ⟨578489894151531538677760, 1430877044309502499749888, 5279766235181561419253⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2285 : ∀ c : ℂ, ‖c - (⟨((247 / 512) : ℚ), ((303 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((5279766235181561419253 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2285
  apply criticalBallCertificate_not_mem (P := ⟨583212260634401183891456, 1430877044309502499749888, 5279766235181561419253⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2286 : ∀ c : ℂ, ‖c - (⟨((125 / 256) : ℚ), ((303 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2286
  apply criticalBallCertificate_not_mem (P := ⟨590295810358705651712000, 1430877044309502499749888, 6678434726570384492724⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2287 : ∀ c : ℂ, ‖c - (⟨((127 / 256) : ℚ), ((301 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2287
  apply criticalBallCertificate_not_mem (P := ⟨599740543324444942139392, 1421432311343763209322496, 6678434726570384492724⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2288 : ∀ c : ℂ, ‖c - (⟨((127 / 256) : ℚ), ((303 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2288
  apply criticalBallCertificate_not_mem (P := ⟨599740543324444942139392, 1430877044309502499749888, 6678434726570384492724⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2289 : ∀ c : ℂ, ‖c - (⟨((57 / 128) : ℚ), ((157 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2289
  apply criticalBallCertificate_not_mem (P := ⟨538349779047139554361344, 1482823075621068597100544, 13356869453140768985447⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2290 : ∀ c : ℂ, ‖c - (⟨((57 / 128) : ℚ), ((159 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2290
  apply criticalBallCertificate_not_mem (P := ⟨538349779047139554361344, 1501712541552547177955328, 13356869453140768985447⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2291 : ∀ c : ℂ, ‖c - (⟨((59 / 128) : ℚ), ((157 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2291
  apply criticalBallCertificate_not_mem (P := ⟨557239244978618135216128, 1482823075621068597100544, 13356869453140768985447⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2292 : ∀ c : ℂ, ‖c - (⟨((59 / 128) : ℚ), ((159 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2292
  apply criticalBallCertificate_not_mem (P := ⟨557239244978618135216128, 1501712541552547177955328, 13356869453140768985447⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2293 : ∀ c : ℂ, ‖c - (⟨((121 / 256) : ℚ), ((305 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2293
  apply criticalBallCertificate_not_mem (P := ⟨571406344427227070857216, 1440321777275241790177280, 6678434726570384492724⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2294 : ∀ c : ℂ, ‖c - (⟨((121 / 256) : ℚ), ((307 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2294
  apply criticalBallCertificate_not_mem (P := ⟨571406344427227070857216, 1449766510240981080604672, 6678434726570384492724⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2295 : ∀ c : ℂ, ‖c - (⟨((123 / 256) : ℚ), ((305 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2295
  apply criticalBallCertificate_not_mem (P := ⟨580851077392966361284608, 1440321777275241790177280, 6678434726570384492724⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2296 : ∀ c : ℂ, ‖c - (⟨((123 / 256) : ℚ), ((307 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2296
  apply criticalBallCertificate_not_mem (P := ⟨580851077392966361284608, 1449766510240981080604672, 6678434726570384492724⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2297 : ∀ c : ℂ, ‖c - (⟨((121 / 256) : ℚ), ((155 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((10559532470363122838505 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2297
  apply criticalBallCertificate_not_mem (P := ⟨571406344427227070857216, 1463933609689590016245760, 10559532470363122838505⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2298 : ∀ c : ℂ, ‖c - (⟨((123 / 256) : ℚ), ((155 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((10559532470363122838505 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2298
  apply criticalBallCertificate_not_mem (P := ⟨580851077392966361284608, 1463933609689590016245760, 10559532470363122838505⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2299 : ∀ c : ℂ, ‖c - (⟨((125 / 256) : ℚ), ((305 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2299
  apply criticalBallCertificate_not_mem (P := ⟨590295810358705651712000, 1440321777275241790177280, 6678434726570384492724⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2300 : ∀ c : ℂ, ‖c - (⟨((125 / 256) : ℚ), ((307 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2300
  apply criticalBallCertificate_not_mem (P := ⟨590295810358705651712000, 1449766510240981080604672, 6678434726570384492724⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2301 : ∀ c : ℂ, ‖c - (⟨((127 / 256) : ℚ), ((305 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2301
  apply criticalBallCertificate_not_mem (P := ⟨599740543324444942139392, 1440321777275241790177280, 6678434726570384492724⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2302 : ∀ c : ℂ, ‖c - (⟨((127 / 256) : ℚ), ((307 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2302
  apply criticalBallCertificate_not_mem (P := ⟨599740543324444942139392, 1449766510240981080604672, 6678434726570384492724⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2303 : ∀ c : ℂ, ‖c - (⟨((125 / 256) : ℚ), ((155 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((10559532470363122838505 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2303
  apply criticalBallCertificate_not_mem (P := ⟨590295810358705651712000, 1463933609689590016245760, 10559532470363122838505⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

end Submission.Obl.characteristic_ray_cover_first_quadrant_high
