import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_first_quadrant_high.CriticalBallCertificate
import Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalEscapeData018

open Complex Set Filter Topology Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.characteristic_ray_cover_first_quadrant_high

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalEscape2304 : ∀ c : ℂ, ‖c - (⟨((127 / 256) : ℚ), ((155 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((10559532470363122838505 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2304
  apply criticalBallCertificate_not_mem (P := ⟨599740543324444942139392, 1463933609689590016245760, 10559532470363122838505⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2305 : ∀ c : ℂ, ‖c - (⟨((121 / 256) : ℚ), ((157 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((10559532470363122838505 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2305
  apply criticalBallCertificate_not_mem (P := ⟨571406344427227070857216, 1482823075621068597100544, 10559532470363122838505⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2306 : ∀ c : ℂ, ‖c - (⟨((123 / 256) : ℚ), ((157 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((10559532470363122838505 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2306
  apply criticalBallCertificate_not_mem (P := ⟨580851077392966361284608, 1482823075621068597100544, 10559532470363122838505⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2307 : ∀ c : ℂ, ‖c - (⟨((61 / 128) : ℚ), ((159 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2307
  apply criticalBallCertificate_not_mem (P := ⟨576128710910096716070912, 1501712541552547177955328, 13356869453140768985447⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2308 : ∀ c : ℂ, ‖c - (⟨((125 / 256) : ℚ), ((157 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((10559532470363122838505 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2308
  apply criticalBallCertificate_not_mem (P := ⟨590295810358705651712000, 1482823075621068597100544, 10559532470363122838505⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2309 : ∀ c : ℂ, ‖c - (⟨((127 / 256) : ℚ), ((157 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((10559532470363122838505 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2309
  apply criticalBallCertificate_not_mem (P := ⟨599740543324444942139392, 1482823075621068597100544, 10559532470363122838505⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2310 : ∀ c : ℂ, ‖c - (⟨((63 / 128) : ℚ), ((159 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2310
  apply criticalBallCertificate_not_mem (P := ⟨595018176841575296925696, 1501712541552547177955328, 13356869453140768985447⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2311 : ∀ c : ℂ, ‖c - (⟨((5 / 16) : ℚ), ((21 / 16) : ℚ)⟩ : ℂ)‖ ≤ ((106854955625126151883569 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2311
  apply criticalBallCertificate_not_mem (P := ⟨377789318629571617095680, 1586715138244200791801856, 106854955625126151883569⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2312 : ∀ c : ℂ, ‖c - (⟨((5 / 16) : ℚ), ((23 / 16) : ℚ)⟩ : ℂ)‖ ≤ ((106854955625126151883569 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2312
  apply criticalBallCertificate_not_mem (P := ⟨377789318629571617095680, 1737830865696029438640128, 106854955625126151883569⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2313 : ∀ c : ℂ, ‖c - (⟨((25 / 64) : ℚ), ((41 / 32) : ℚ)⟩ : ℂ)‖ ≤ ((21119064940726245677007 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2313
  apply criticalBallCertificate_not_mem (P := ⟨472236648286964521369600, 1548936206381243630092288, 42238129881452491354014⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2314 : ∀ c : ℂ, ‖c - (⟨((27 / 64) : ℚ), ((41 / 32) : ℚ)⟩ : ℂ)‖ ≤ ((21119064940726245677007 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2314
  apply criticalBallCertificate_not_mem (P := ⟨510015580149921683079168, 1548936206381243630092288, 42238129881452491354014⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2315 : ∀ c : ℂ, ‖c - (⟨((13 / 32) : ℚ), ((43 / 32) : ℚ)⟩ : ℂ)‖ ≤ ((53427477812563075941785 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2315
  apply criticalBallCertificate_not_mem (P := ⟨491126114218443102224384, 1624494070107157953511424, 53427477812563075941785⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2316 : ∀ c : ℂ, ‖c - (⟨((57 / 128) : ℚ), ((81 / 64) : ℚ)⟩ : ℂ)‖ ≤ ((1319941558795390354813 / 75557863725914323419136) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2316
  apply criticalBallCertificate_not_mem (P := ⟨538349779047139554361344, 1530046740449765049237504, 21119064940726245677008⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2317 : ∀ c : ℂ, ‖c - (⟨((59 / 128) : ℚ), ((81 / 64) : ℚ)⟩ : ℂ)‖ ≤ ((1319941558795390354813 / 75557863725914323419136) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2317
  apply criticalBallCertificate_not_mem (P := ⟨557239244978618135216128, 1530046740449765049237504, 21119064940726245677008⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2318 : ∀ c : ℂ, ‖c - (⟨((29 / 64) : ℚ), ((83 / 64) : ℚ)⟩ : ℂ)‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2318
  apply criticalBallCertificate_not_mem (P := ⟨547794512012878844788736, 1567825672312722210947072, 26713738906281537970893⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2319 : ∀ c : ℂ, ‖c - (⟨((61 / 128) : ℚ), ((81 / 64) : ℚ)⟩ : ℂ)‖ ≤ ((1319941558795390354813 / 75557863725914323419136) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2319
  apply criticalBallCertificate_not_mem (P := ⟨576128710910096716070912, 1530046740449765049237504, 21119064940726245677008⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2320 : ∀ c : ℂ, ‖c - (⟨((63 / 128) : ℚ), ((161 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2320
  apply criticalBallCertificate_not_mem (P := ⟨595018176841575296925696, 1520602007484025758810112, 13356869453140768985447⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2321 : ∀ c : ℂ, ‖c - (⟨((63 / 128) : ℚ), ((163 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2321
  apply criticalBallCertificate_not_mem (P := ⟨595018176841575296925696, 1539491473415504339664896, 13356869453140768985447⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2322 : ∀ c : ℂ, ‖c - (⟨((31 / 64) : ℚ), ((83 / 64) : ℚ)⟩ : ℂ)‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2322
  apply criticalBallCertificate_not_mem (P := ⟨585573443875836006498304, 1567825672312722210947072, 26713738906281537970893⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2323 : ∀ c : ℂ, ‖c - (⟨((29 / 64) : ℚ), ((43 / 32) : ℚ)⟩ : ℂ)‖ ≤ ((21119064940726245677007 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2323
  apply criticalBallCertificate_not_mem (P := ⟨547794512012878844788736, 1624494070107157953511424, 42238129881452491354014⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2324 : ∀ c : ℂ, ‖c - (⟨((31 / 64) : ℚ), ((85 / 64) : ℚ)⟩ : ℂ)‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2324
  apply criticalBallCertificate_not_mem (P := ⟨585573443875836006498304, 1605604604175679372656640, 26713738906281537970893⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2325 : ∀ c : ℂ, ‖c - (⟨((31 / 64) : ℚ), ((87 / 64) : ℚ)⟩ : ℂ)‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2325
  apply criticalBallCertificate_not_mem (P := ⟨585573443875836006498304, 1643383536038636534366208, 26713738906281537970893⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2326 : ∀ c : ℂ, ‖c - (⟨((13 / 32) : ℚ), ((23 / 16) : ℚ)⟩ : ℂ)‖ ≤ ((84476259762904982708027 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2326
  apply criticalBallCertificate_not_mem (P := ⟨491126114218443102224384, 1737830865696029438640128, 84476259762904982708027⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2327 : ∀ c : ℂ, ‖c - (⟨((15 / 32) : ℚ), ((45 / 32) : ℚ)⟩ : ℂ)‖ ≤ ((53427477812563075941785 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2327
  apply criticalBallCertificate_not_mem (P := ⟨566683977944357425643520, 1700051933833072276930560, 53427477812563075941785⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2328 : ∀ c : ℂ, ‖c - (⟨((15 / 32) : ℚ), ((47 / 32) : ℚ)⟩ : ℂ)‖ ≤ ((53427477812563075941785 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2328
  apply criticalBallCertificate_not_mem (P := ⟨566683977944357425643520, 1775609797558986600349696, 53427477812563075941785⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2329 : ∀ c : ℂ, ‖c - (⟨((1 / 8) : ℚ), ((13 / 8) : ℚ)⟩ : ℂ)‖ ≤ ((213709911250252303767137 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2329
  apply criticalBallCertificate_not_mem (P := ⟨151115727451828646838272, 1964504456873772408897536, 213709911250252303767137⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2330 : ∀ c : ℂ, ‖c - (⟨((1 / 8) : ℚ), ((15 / 8) : ℚ)⟩ : ℂ)‖ ≤ ((213709911250252303767137 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2330
  apply criticalBallCertificate_not_mem (P := ⟨151115727451828646838272, 2266735911777429702574080, 213709911250252303767137⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2331 : ∀ c : ℂ, ‖c - (⟨((5 / 16) : ℚ), ((13 / 8) : ℚ)⟩ : ℂ)‖ ≤ ((168952519525809965416053 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2331
  apply criticalBallCertificate_not_mem (P := ⟨377789318629571617095680, 1964504456873772408897536, 168952519525809965416053⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2332 : ∀ c : ℂ, ‖c - (⟨((7 / 16) : ℚ), ((25 / 16) : ℚ)⟩ : ℂ)‖ ≤ ((106854955625126151883569 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2332
  apply criticalBallCertificate_not_mem (P := ⟨528905046081400263933952, 1888946593147858085478400, 106854955625126151883569⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2333 : ∀ c : ℂ, ‖c - (⟨((7 / 16) : ℚ), ((27 / 16) : ℚ)⟩ : ℂ)‖ ≤ ((106854955625126151883569 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2333
  apply criticalBallCertificate_not_mem (P := ⟨528905046081400263933952, 2040062320599686732316672, 106854955625126151883569⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2334 : ∀ c : ℂ, ‖c - (⟨((3 / 8) : ℚ), ((15 / 8) : ℚ)⟩ : ℂ)‖ ≤ ((213709911250252303767137 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2334
  apply criticalBallCertificate_not_mem (P := ⟨453347182355485940514816, 2266735911777429702574080, 213709911250252303767137⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2335 : ∀ c : ℂ, ‖c - (⟨((129 / 256) : ℚ), ((157 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((10559532470363122838505 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2335
  apply criticalBallCertificate_not_mem (P := ⟨609185276290184232566784, 1482823075621068597100544, 10559532470363122838505⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2336 : ∀ c : ℂ, ‖c - (⟨((131 / 256) : ℚ), ((157 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((10559532470363122838505 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2336
  apply criticalBallCertificate_not_mem (P := ⟨618630009255923522994176, 1482823075621068597100544, 10559532470363122838505⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2337 : ∀ c : ℂ, ‖c - (⟨((65 / 128) : ℚ), ((159 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2337
  apply criticalBallCertificate_not_mem (P := ⟨613907642773053877780480, 1501712541552547177955328, 13356869453140768985447⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2338 : ∀ c : ℂ, ‖c - (⟨((67 / 128) : ℚ), ((159 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2338
  apply criticalBallCertificate_not_mem (P := ⟨632797108704532458635264, 1501712541552547177955328, 13356869453140768985447⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2339 : ∀ c : ℂ, ‖c - (⟨((65 / 128) : ℚ), ((161 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2339
  apply criticalBallCertificate_not_mem (P := ⟨613907642773053877780480, 1520602007484025758810112, 13356869453140768985447⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2340 : ∀ c : ℂ, ‖c - (⟨((65 / 128) : ℚ), ((163 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2340
  apply criticalBallCertificate_not_mem (P := ⟨613907642773053877780480, 1539491473415504339664896, 13356869453140768985447⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2341 : ∀ c : ℂ, ‖c - (⟨((67 / 128) : ℚ), ((161 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2341
  apply criticalBallCertificate_not_mem (P := ⟨632797108704532458635264, 1520602007484025758810112, 13356869453140768985447⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2342 : ∀ c : ℂ, ‖c - (⟨((67 / 128) : ℚ), ((163 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2342
  apply criticalBallCertificate_not_mem (P := ⟨632797108704532458635264, 1539491473415504339664896, 13356869453140768985447⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2343 : ∀ c : ℂ, ‖c - (⟨((65 / 128) : ℚ), ((83 / 64) : ℚ)⟩ : ℂ)‖ ≤ ((1319941558795390354813 / 75557863725914323419136) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2343
  apply criticalBallCertificate_not_mem (P := ⟨613907642773053877780480, 1567825672312722210947072, 21119064940726245677008⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2344 : ∀ c : ℂ, ‖c - (⟨((67 / 128) : ℚ), ((83 / 64) : ℚ)⟩ : ℂ)‖ ≤ ((1319941558795390354813 / 75557863725914323419136) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2344
  apply criticalBallCertificate_not_mem (P := ⟨632797108704532458635264, 1567825672312722210947072, 21119064940726245677008⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2345 : ∀ c : ℂ, ‖c - (⟨((33 / 64) : ℚ), ((85 / 64) : ℚ)⟩ : ℂ)‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2345
  apply criticalBallCertificate_not_mem (P := ⟨623352375738793168207872, 1605604604175679372656640, 26713738906281537970893⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2346 : ∀ c : ℂ, ‖c - (⟨((33 / 64) : ℚ), ((87 / 64) : ℚ)⟩ : ℂ)‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2346
  apply criticalBallCertificate_not_mem (P := ⟨623352375738793168207872, 1643383536038636534366208, 26713738906281537970893⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2347 : ∀ c : ℂ, ‖c - (⟨((35 / 64) : ℚ), ((87 / 64) : ℚ)⟩ : ℂ)‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2347
  apply criticalBallCertificate_not_mem (P := ⟨661131307601750329917440, 1643383536038636534366208, 26713738906281537970893⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2348 : ∀ c : ℂ, ‖c - (⟨((33 / 64) : ℚ), ((45 / 32) : ℚ)⟩ : ℂ)‖ ≤ ((21119064940726245677007 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2348
  apply criticalBallCertificate_not_mem (P := ⟨623352375738793168207872, 1700051933833072276930560, 42238129881452491354014⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2349 : ∀ c : ℂ, ‖c - (⟨((35 / 64) : ℚ), ((89 / 64) : ℚ)⟩ : ℂ)‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2349
  apply criticalBallCertificate_not_mem (P := ⟨661131307601750329917440, 1681162467901593696075776, 26713738906281537970893⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2350 : ∀ c : ℂ, ‖c - (⟨((35 / 64) : ℚ), ((91 / 64) : ℚ)⟩ : ℂ)‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2350
  apply criticalBallCertificate_not_mem (P := ⟨661131307601750329917440, 1718941399764550857785344, 26713738906281537970893⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2351 : ∀ c : ℂ, ‖c - (⟨((17 / 32) : ℚ), ((47 / 32) : ℚ)⟩ : ℂ)‖ ≤ ((53427477812563075941785 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2351
  apply criticalBallCertificate_not_mem (P := ⟨642241841670271749062656, 1775609797558986600349696, 53427477812563075941785⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2352 : ∀ c : ℂ, ‖c - (⟨((117 / 128) : ℚ), ((181 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2352
  apply criticalBallCertificate_not_mem (P := ⟨1105033756991496980004864, 1709496666798811567357952, 13356869453140768985447⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2353 : ∀ c : ℂ, ‖c - (⟨((233 / 256) : ℚ), ((183 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((10559532470363122838505 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2353
  apply criticalBallCertificate_not_mem (P := ⟨1100311390508627334791168, 1728386132730290148212736, 10559532470363122838505⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2354 : ∀ c : ℂ, ‖c - (⟨((235 / 256) : ℚ), ((183 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((10559532470363122838505 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2354
  apply criticalBallCertificate_not_mem (P := ⟨1109756123474366625218560, 1728386132730290148212736, 10559532470363122838505⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2355 : ∀ c : ℂ, ‖c - (⟨((119 / 128) : ℚ), ((181 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2355
  apply criticalBallCertificate_not_mem (P := ⟨1123923222922975560859648, 1709496666798811567357952, 13356869453140768985447⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2356 : ∀ c : ℂ, ‖c - (⟨((119 / 128) : ℚ), ((183 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2356
  apply criticalBallCertificate_not_mem (P := ⟨1123923222922975560859648, 1728386132730290148212736, 13356869453140768985447⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2357 : ∀ c : ℂ, ‖c - (⟨((231 / 256) : ℚ), ((369 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2357
  apply criticalBallCertificate_not_mem (P := ⟨1090866657542888044363776, 1742553232178899083853824, 6678434726570384492724⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2358 : ∀ c : ℂ, ‖c - (⟨((231 / 256) : ℚ), ((371 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2358
  apply criticalBallCertificate_not_mem (P := ⟨1090866657542888044363776, 1751997965144638374281216, 6678434726570384492724⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2359 : ∀ c : ℂ, ‖c - (⟨((457 / 512) : ℚ), ((373 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((5279766235181561419253 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2359
  apply criticalBallCertificate_not_mem (P := ⟨1079060741335713931329536, 1761442698110377664708608, 5279766235181561419253⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2360 : ∀ c : ℂ, ‖c - (⟨((459 / 512) : ℚ), ((373 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((5279766235181561419253 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2360
  apply criticalBallCertificate_not_mem (P := ⟨1083783107818583576543232, 1761442698110377664708608, 5279766235181561419253⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2361 : ∀ c : ℂ, ‖c - (⟨((457 / 512) : ℚ), ((749 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2361
  apply criticalBallCertificate_not_mem (P := ⟨1079060741335713931329536, 1768526247834682132529152, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2362 : ∀ c : ℂ, ‖c - (⟨((457 / 512) : ℚ), ((751 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2362
  apply criticalBallCertificate_not_mem (P := ⟨1079060741335713931329536, 1773248614317551777742848, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2363 : ∀ c : ℂ, ‖c - (⟨((459 / 512) : ℚ), ((749 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2363
  apply criticalBallCertificate_not_mem (P := ⟨1083783107818583576543232, 1768526247834682132529152, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2364 : ∀ c : ℂ, ‖c - (⟨((459 / 512) : ℚ), ((751 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2364
  apply criticalBallCertificate_not_mem (P := ⟨1083783107818583576543232, 1773248614317551777742848, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2365 : ∀ c : ℂ, ‖c - (⟨((461 / 512) : ℚ), ((373 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((5279766235181561419253 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2365
  apply criticalBallCertificate_not_mem (P := ⟨1088505474301453221756928, 1761442698110377664708608, 5279766235181561419253⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2366 : ∀ c : ℂ, ‖c - (⟨((463 / 512) : ℚ), ((373 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((5279766235181561419253 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2366
  apply criticalBallCertificate_not_mem (P := ⟨1093227840784322866970624, 1761442698110377664708608, 5279766235181561419253⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2367 : ∀ c : ℂ, ‖c - (⟨((461 / 512) : ℚ), ((749 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2367
  apply criticalBallCertificate_not_mem (P := ⟨1088505474301453221756928, 1768526247834682132529152, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2368 : ∀ c : ℂ, ‖c - (⟨((461 / 512) : ℚ), ((751 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2368
  apply criticalBallCertificate_not_mem (P := ⟨1088505474301453221756928, 1773248614317551777742848, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2369 : ∀ c : ℂ, ‖c - (⟨((463 / 512) : ℚ), ((749 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2369
  apply criticalBallCertificate_not_mem (P := ⟨1093227840784322866970624, 1768526247834682132529152, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2370 : ∀ c : ℂ, ‖c - (⟨((463 / 512) : ℚ), ((751 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2370
  apply criticalBallCertificate_not_mem (P := ⟨1093227840784322866970624, 1773248614317551777742848, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2371 : ∀ c : ℂ, ‖c - (⟨((457 / 512) : ℚ), ((753 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2371
  apply criticalBallCertificate_not_mem (P := ⟨1079060741335713931329536, 1777970980800421422956544, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2372 : ∀ c : ℂ, ‖c - (⟨((459 / 512) : ℚ), ((753 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2372
  apply criticalBallCertificate_not_mem (P := ⟨1083783107818583576543232, 1777970980800421422956544, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2373 : ∀ c : ℂ, ‖c - (⟨((917 / 1024) : ℚ), ((755 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((2639883117590780709627 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2373
  apply criticalBallCertificate_not_mem (P := ⟨1082602516197866165239808, 1782693347283291068170240, 2639883117590780709627⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2374 : ∀ c : ℂ, ‖c - (⟨((919 / 1024) : ℚ), ((755 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((2639883117590780709627 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2374
  apply criticalBallCertificate_not_mem (P := ⟨1084963699439300987846656, 1782693347283291068170240, 2639883117590780709627⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2375 : ∀ c : ℂ, ‖c - (⟨((913 / 1024) : ℚ), ((1513 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2375
  apply criticalBallCertificate_not_mem (P := ⟨1077880149714996520026112, 1786235122145443302080512, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2376 : ∀ c : ℂ, ‖c - (⟨((913 / 1024) : ℚ), ((1515 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2376
  apply criticalBallCertificate_not_mem (P := ⟨1077880149714996520026112, 1788596305386878124687360, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2377 : ∀ c : ℂ, ‖c - (⟨((915 / 1024) : ℚ), ((1513 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2377
  apply criticalBallCertificate_not_mem (P := ⟨1080241332956431342632960, 1786235122145443302080512, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2378 : ∀ c : ℂ, ‖c - (⟨((915 / 1024) : ℚ), ((1515 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2378
  apply criticalBallCertificate_not_mem (P := ⟨1080241332956431342632960, 1788596305386878124687360, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2379 : ∀ c : ℂ, ‖c - (⟨((915 / 1024) : ℚ), ((1517 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2379
  apply criticalBallCertificate_not_mem (P := ⟨1080241332956431342632960, 1790957488628312947294208, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2380 : ∀ c : ℂ, ‖c - (⟨((917 / 1024) : ℚ), ((1513 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2380
  apply criticalBallCertificate_not_mem (P := ⟨1082602516197866165239808, 1786235122145443302080512, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2381 : ∀ c : ℂ, ‖c - (⟨((917 / 1024) : ℚ), ((1515 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2381
  apply criticalBallCertificate_not_mem (P := ⟨1082602516197866165239808, 1788596305386878124687360, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2382 : ∀ c : ℂ, ‖c - (⟨((919 / 1024) : ℚ), ((1513 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2382
  apply criticalBallCertificate_not_mem (P := ⟨1084963699439300987846656, 1786235122145443302080512, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2383 : ∀ c : ℂ, ‖c - (⟨((919 / 1024) : ℚ), ((1515 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2383
  apply criticalBallCertificate_not_mem (P := ⟨1084963699439300987846656, 1788596305386878124687360, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2384 : ∀ c : ℂ, ‖c - (⟨((917 / 1024) : ℚ), ((1517 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2384
  apply criticalBallCertificate_not_mem (P := ⟨1082602516197866165239808, 1790957488628312947294208, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2385 : ∀ c : ℂ, ‖c - (⟨((1833 / 2048) : ℚ), ((1519 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((659970779397695177407 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2385
  apply criticalBallCertificate_not_mem (P := ⟨1082012220387507459588096, 1793318671869747769901056, 1319941558795390354814⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2386 : ∀ c : ℂ, ‖c - (⟨((1835 / 2048) : ℚ), ((1519 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((659970779397695177407 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2386
  apply criticalBallCertificate_not_mem (P := ⟨1083192812008224870891520, 1793318671869747769901056, 1319941558795390354814⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2387 : ∀ c : ℂ, ‖c - (⟨((919 / 1024) : ℚ), ((1517 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2387
  apply criticalBallCertificate_not_mem (P := ⟨1084963699439300987846656, 1790957488628312947294208, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2388 : ∀ c : ℂ, ‖c - (⟨((919 / 1024) : ℚ), ((1519 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2388
  apply criticalBallCertificate_not_mem (P := ⟨1084963699439300987846656, 1793318671869747769901056, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2389 : ∀ c : ℂ, ‖c - (⟨((461 / 512) : ℚ), ((753 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2389
  apply criticalBallCertificate_not_mem (P := ⟨1088505474301453221756928, 1777970980800421422956544, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2390 : ∀ c : ℂ, ‖c - (⟨((461 / 512) : ℚ), ((755 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2390
  apply criticalBallCertificate_not_mem (P := ⟨1088505474301453221756928, 1782693347283291068170240, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2391 : ∀ c : ℂ, ‖c - (⟨((463 / 512) : ℚ), ((753 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2391
  apply criticalBallCertificate_not_mem (P := ⟨1093227840784322866970624, 1777970980800421422956544, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2392 : ∀ c : ℂ, ‖c - (⟨((463 / 512) : ℚ), ((755 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2392
  apply criticalBallCertificate_not_mem (P := ⟨1093227840784322866970624, 1782693347283291068170240, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2393 : ∀ c : ℂ, ‖c - (⟨((921 / 1024) : ℚ), ((1513 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2393
  apply criticalBallCertificate_not_mem (P := ⟨1087324882680735810453504, 1786235122145443302080512, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2394 : ∀ c : ℂ, ‖c - (⟨((921 / 1024) : ℚ), ((1515 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2394
  apply criticalBallCertificate_not_mem (P := ⟨1087324882680735810453504, 1788596305386878124687360, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2395 : ∀ c : ℂ, ‖c - (⟨((923 / 1024) : ℚ), ((757 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((2639883117590780709627 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2395
  apply criticalBallCertificate_not_mem (P := ⟨1089686065922170633060352, 1787415713766160713383936, 2639883117590780709627⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2396 : ∀ c : ℂ, ‖c - (⟨((921 / 1024) : ℚ), ((1517 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2396
  apply criticalBallCertificate_not_mem (P := ⟨1087324882680735810453504, 1790957488628312947294208, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2397 : ∀ c : ℂ, ‖c - (⟨((921 / 1024) : ℚ), ((1519 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2397
  apply criticalBallCertificate_not_mem (P := ⟨1087324882680735810453504, 1793318671869747769901056, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2398 : ∀ c : ℂ, ‖c - (⟨((923 / 1024) : ℚ), ((1517 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2398
  apply criticalBallCertificate_not_mem (P := ⟨1089686065922170633060352, 1790957488628312947294208, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2399 : ∀ c : ℂ, ‖c - (⟨((923 / 1024) : ℚ), ((1519 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2399
  apply criticalBallCertificate_not_mem (P := ⟨1089686065922170633060352, 1793318671869747769901056, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2400 : ∀ c : ℂ, ‖c - (⟨((1833 / 2048) : ℚ), ((1521 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((659970779397695177407 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2400
  apply criticalBallCertificate_not_mem (P := ⟨1082012220387507459588096, 1795679855111182592507904, 1319941558795390354814⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2401 : ∀ c : ℂ, ‖c - (⟨((1835 / 2048) : ℚ), ((3041 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2401
  apply criticalBallCertificate_not_mem (P := ⟨1083192812008224870891520, 1795089559300823886856192, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2402 : ∀ c : ℂ, ‖c - (⟨((1835 / 2048) : ℚ), ((3043 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2402
  apply criticalBallCertificate_not_mem (P := ⟨1083192812008224870891520, 1796270150921541298159616, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2403 : ∀ c : ℂ, ‖c - (⟨((1833 / 2048) : ℚ), ((3045 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2403
  apply criticalBallCertificate_not_mem (P := ⟨1082012220387507459588096, 1797450742542258709463040, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2404 : ∀ c : ℂ, ‖c - (⟨((1833 / 2048) : ℚ), ((3047 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2404
  apply criticalBallCertificate_not_mem (P := ⟨1082012220387507459588096, 1798631334162976120766464, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2405 : ∀ c : ℂ, ‖c - (⟨((1835 / 2048) : ℚ), ((3045 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2405
  apply criticalBallCertificate_not_mem (P := ⟨1083192812008224870891520, 1797450742542258709463040, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2406 : ∀ c : ℂ, ‖c - (⟨((1835 / 2048) : ℚ), ((3047 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2406
  apply criticalBallCertificate_not_mem (P := ⟨1083192812008224870891520, 1798631334162976120766464, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2407 : ∀ c : ℂ, ‖c - (⟨((1837 / 2048) : ℚ), ((1521 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((659970779397695177407 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2407
  apply criticalBallCertificate_not_mem (P := ⟨1084373403628942282194944, 1795679855111182592507904, 1319941558795390354814⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2408 : ∀ c : ℂ, ‖c - (⟨((1839 / 2048) : ℚ), ((1521 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((659970779397695177407 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2408
  apply criticalBallCertificate_not_mem (P := ⟨1085553995249659693498368, 1795679855111182592507904, 1319941558795390354814⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2409 : ∀ c : ℂ, ‖c - (⟨((1837 / 2048) : ℚ), ((3045 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2409
  apply criticalBallCertificate_not_mem (P := ⟨1084373403628942282194944, 1797450742542258709463040, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2410 : ∀ c : ℂ, ‖c - (⟨((1837 / 2048) : ℚ), ((3047 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2410
  apply criticalBallCertificate_not_mem (P := ⟨1084373403628942282194944, 1798631334162976120766464, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2411 : ∀ c : ℂ, ‖c - (⟨((1839 / 2048) : ℚ), ((3045 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2411
  apply criticalBallCertificate_not_mem (P := ⟨1085553995249659693498368, 1797450742542258709463040, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2412 : ∀ c : ℂ, ‖c - (⟨((1839 / 2048) : ℚ), ((3047 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2412
  apply criticalBallCertificate_not_mem (P := ⟨1085553995249659693498368, 1798631334162976120766464, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2413 : ∀ c : ℂ, ‖c - (⟨((1833 / 2048) : ℚ), ((3049 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2413
  apply criticalBallCertificate_not_mem (P := ⟨1082012220387507459588096, 1799811925783693532069888, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2414 : ∀ c : ℂ, ‖c - (⟨((1833 / 2048) : ℚ), ((3051 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2414
  apply criticalBallCertificate_not_mem (P := ⟨1082012220387507459588096, 1800992517404410943373312, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2415 : ∀ c : ℂ, ‖c - (⟨((1835 / 2048) : ℚ), ((3049 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2415
  apply criticalBallCertificate_not_mem (P := ⟨1083192812008224870891520, 1799811925783693532069888, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2416 : ∀ c : ℂ, ‖c - (⟨((1835 / 2048) : ℚ), ((3051 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2416
  apply criticalBallCertificate_not_mem (P := ⟨1083192812008224870891520, 1800992517404410943373312, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2417 : ∀ c : ℂ, ‖c - (⟨((1833 / 2048) : ℚ), ((3053 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2417
  apply criticalBallCertificate_not_mem (P := ⟨1082012220387507459588096, 1802173109025128354676736, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2418 : ∀ c : ℂ, ‖c - (⟨((1833 / 2048) : ℚ), ((3055 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2418
  apply criticalBallCertificate_not_mem (P := ⟨1082012220387507459588096, 1803353700645845765980160, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2419 : ∀ c : ℂ, ‖c - (⟨((1835 / 2048) : ℚ), ((3053 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2419
  apply criticalBallCertificate_not_mem (P := ⟨1083192812008224870891520, 1802173109025128354676736, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2420 : ∀ c : ℂ, ‖c - (⟨((3669 / 4096) : ℚ), ((3055 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((10312043428088987147 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2420
  apply criticalBallCertificate_not_mem (P := ⟨1082897664103045518065664, 1803353700645845765980160, 659970779397695177408⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2421 : ∀ c : ℂ, ‖c - (⟨((3671 / 4096) : ℚ), ((3055 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((10312043428088987147 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2421
  apply criticalBallCertificate_not_mem (P := ⟨1083487959913404223717376, 1803353700645845765980160, 659970779397695177408⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2422 : ∀ c : ℂ, ‖c - (⟨((1837 / 2048) : ℚ), ((3049 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2422
  apply criticalBallCertificate_not_mem (P := ⟨1084373403628942282194944, 1799811925783693532069888, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2423 : ∀ c : ℂ, ‖c - (⟨((1837 / 2048) : ℚ), ((3051 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2423
  apply criticalBallCertificate_not_mem (P := ⟨1084373403628942282194944, 1800992517404410943373312, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2424 : ∀ c : ℂ, ‖c - (⟨((1839 / 2048) : ℚ), ((3049 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2424
  apply criticalBallCertificate_not_mem (P := ⟨1085553995249659693498368, 1799811925783693532069888, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2425 : ∀ c : ℂ, ‖c - (⟨((1839 / 2048) : ℚ), ((3051 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2425
  apply criticalBallCertificate_not_mem (P := ⟨1085553995249659693498368, 1800992517404410943373312, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2426 : ∀ c : ℂ, ‖c - (⟨((1837 / 2048) : ℚ), ((3053 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2426
  apply criticalBallCertificate_not_mem (P := ⟨1084373403628942282194944, 1802173109025128354676736, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2427 : ∀ c : ℂ, ‖c - (⟨((3673 / 4096) : ℚ), ((3055 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((10312043428088987147 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2427
  apply criticalBallCertificate_not_mem (P := ⟨1084078255723762929369088, 1803353700645845765980160, 659970779397695177408⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2428 : ∀ c : ℂ, ‖c - (⟨((3675 / 4096) : ℚ), ((3055 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((10312043428088987147 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2428
  apply criticalBallCertificate_not_mem (P := ⟨1084668551534121635020800, 1803353700645845765980160, 659970779397695177408⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2429 : ∀ c : ℂ, ‖c - (⟨((1839 / 2048) : ℚ), ((3053 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2429
  apply criticalBallCertificate_not_mem (P := ⟨1085553995249659693498368, 1802173109025128354676736, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2430 : ∀ c : ℂ, ‖c - (⟨((3669 / 4096) : ℚ), ((3057 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((10312043428088987147 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2430
  apply criticalBallCertificate_not_mem (P := ⟨1082897664103045518065664, 1804534292266563177283584, 659970779397695177408⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2431 : ∀ c : ℂ, ‖c - (⟨((3671 / 4096) : ℚ), ((6113 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2431
  apply criticalBallCertificate_not_mem (P := ⟨1083487959913404223717376, 1804239144361383824457728, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

end Submission.Obl.characteristic_ray_cover_first_quadrant_high
