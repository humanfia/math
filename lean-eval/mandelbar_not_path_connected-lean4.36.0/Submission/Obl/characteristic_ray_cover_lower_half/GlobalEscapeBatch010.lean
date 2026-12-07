import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_lower_half.CriticalBallCertificate
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalEscapeData010

open Complex Set Filter Topology Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.characteristic_ray_cover_lower_half

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalEscape1289 : ∀ c : ℂ, ‖c - (⟨((1 / 8) : ℚ), ((-15 / 8) : ℚ)⟩ : ℂ)‖ ≤ ((213709911250252303767137 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1289
  apply criticalBallCertificate_not_mem (P := ⟨151115727451828646838272, -2266735911777429702574080, 213709911250252303767137⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1290 : ∀ c : ℂ, ‖c - (⟨((1 / 8) : ℚ), ((-13 / 8) : ℚ)⟩ : ℂ)‖ ≤ ((213709911250252303767137 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1290
  apply criticalBallCertificate_not_mem (P := ⟨151115727451828646838272, -1964504456873772408897536, 213709911250252303767137⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1291 : ∀ c : ℂ, ‖c - (⟨((3 / 8) : ℚ), ((-15 / 8) : ℚ)⟩ : ℂ)‖ ≤ ((213709911250252303767137 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1291
  apply criticalBallCertificate_not_mem (P := ⟨453347182355485940514816, -2266735911777429702574080, 213709911250252303767137⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1292 : ∀ c : ℂ, ‖c - (⟨((57 / 64) : ℚ), ((-57 / 32) : ℚ)⟩ : ℂ)‖ ≤ ((21119064940726245677007 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1292
  apply criticalBallCertificate_not_mem (P := ⟨1076699558094279108722688, -2153399116188558217445376, 42238129881452491354014⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1293 : ∀ c : ℂ, ‖c - (⟨((59 / 64) : ℚ), ((-57 / 32) : ℚ)⟩ : ℂ)‖ ≤ ((21119064940726245677007 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1293
  apply criticalBallCertificate_not_mem (P := ⟨1114478489957236270432256, -2153399116188558217445376, 42238129881452491354014⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1294 : ∀ c : ℂ, ‖c - (⟨((121 / 128) : ℚ), ((-113 / 64) : ℚ)⟩ : ℂ)‖ ≤ ((1319941558795390354813 / 75557863725914323419136) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1294
  apply criticalBallCertificate_not_mem (P := ⟨1142812688854454141714432, -2134509650257079636590592, 21119064940726245677008⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1295 : ∀ c : ℂ, ‖c - (⟨((123 / 128) : ℚ), ((-113 / 64) : ℚ)⟩ : ℂ)‖ ≤ ((1319941558795390354813 / 75557863725914323419136) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1295
  apply criticalBallCertificate_not_mem (P := ⟨1161702154785932722569216, -2134509650257079636590592, 21119064940726245677008⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1296 : ∀ c : ℂ, ‖c - (⟨((57 / 64) : ℚ), ((-111 / 64) : ℚ)⟩ : ℂ)‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1296
  apply criticalBallCertificate_not_mem (P := ⟨1076699558094279108722688, -2096730718394122474881024, 26713738906281537970893⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1297 : ∀ c : ℂ, ‖c - (⟨((57 / 64) : ℚ), ((-109 / 64) : ℚ)⟩ : ℂ)‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1297
  apply criticalBallCertificate_not_mem (P := ⟨1076699558094279108722688, -2058951786531165313171456, 26713738906281537970893⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1298 : ∀ c : ℂ, ‖c - (⟨((117 / 128) : ℚ), ((-111 / 64) : ℚ)⟩ : ℂ)‖ ≤ ((1319941558795390354813 / 75557863725914323419136) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1298
  apply criticalBallCertificate_not_mem (P := ⟨1105033756991496980004864, -2096730718394122474881024, 21119064940726245677008⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1299 : ∀ c : ℂ, ‖c - (⟨((119 / 128) : ℚ), ((-111 / 64) : ℚ)⟩ : ℂ)‖ ≤ ((1319941558795390354813 / 75557863725914323419136) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1299
  apply criticalBallCertificate_not_mem (P := ⟨1123923222922975560859648, -2096730718394122474881024, 21119064940726245677008⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1300 : ∀ c : ℂ, ‖c - (⟨((117 / 128) : ℚ), ((-219 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1300
  apply criticalBallCertificate_not_mem (P := ⟨1105033756991496980004864, -2068396519496904603598848, 13356869453140768985447⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1301 : ∀ c : ℂ, ‖c - (⟨((117 / 128) : ℚ), ((-217 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1301
  apply criticalBallCertificate_not_mem (P := ⟨1105033756991496980004864, -2049507053565426022744064, 13356869453140768985447⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1302 : ∀ c : ℂ, ‖c - (⟨((119 / 128) : ℚ), ((-219 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1302
  apply criticalBallCertificate_not_mem (P := ⟨1123923222922975560859648, -2068396519496904603598848, 13356869453140768985447⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1303 : ∀ c : ℂ, ‖c - (⟨((119 / 128) : ℚ), ((-217 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1303
  apply criticalBallCertificate_not_mem (P := ⟨1123923222922975560859648, -2049507053565426022744064, 13356869453140768985447⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1304 : ∀ c : ℂ, ‖c - (⟨((117 / 128) : ℚ), ((-215 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1304
  apply criticalBallCertificate_not_mem (P := ⟨1105033756991496980004864, -2030617587633947441889280, 13356869453140768985447⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1305 : ∀ c : ℂ, ‖c - (⟨((121 / 128) : ℚ), ((-223 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1305
  apply criticalBallCertificate_not_mem (P := ⟨1142812688854454141714432, -2106175451359861765308416, 13356869453140768985447⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1306 : ∀ c : ℂ, ‖c - (⟨((121 / 128) : ℚ), ((-221 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1306
  apply criticalBallCertificate_not_mem (P := ⟨1142812688854454141714432, -2087285985428383184453632, 13356869453140768985447⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1307 : ∀ c : ℂ, ‖c - (⟨((123 / 128) : ℚ), ((-223 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1307
  apply criticalBallCertificate_not_mem (P := ⟨1161702154785932722569216, -2106175451359861765308416, 13356869453140768985447⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1308 : ∀ c : ℂ, ‖c - (⟨((245 / 256) : ℚ), ((-221 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((10559532470363122838505 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1308
  apply criticalBallCertificate_not_mem (P := ⟨1156979788303063077355520, -2087285985428383184453632, 10559532470363122838505⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1309 : ∀ c : ℂ, ‖c - (⟨((247 / 256) : ℚ), ((-221 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((10559532470363122838505 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1309
  apply criticalBallCertificate_not_mem (P := ⟨1166424521268802367782912, -2087285985428383184453632, 10559532470363122838505⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1310 : ∀ c : ℂ, ‖c - (⟨((121 / 128) : ℚ), ((-219 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1310
  apply criticalBallCertificate_not_mem (P := ⟨1142812688854454141714432, -2068396519496904603598848, 13356869453140768985447⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1311 : ∀ c : ℂ, ‖c - (⟨((241 / 256) : ℚ), ((-217 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((10559532470363122838505 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1311
  apply criticalBallCertificate_not_mem (P := ⟨1138090322371584496500736, -2049507053565426022744064, 10559532470363122838505⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1312 : ∀ c : ℂ, ‖c - (⟨((243 / 256) : ℚ), ((-435 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1312
  apply criticalBallCertificate_not_mem (P := ⟨1147535055337323786928128, -2054229420048295667957760, 6678434726570384492724⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1313 : ∀ c : ℂ, ‖c - (⟨((243 / 256) : ℚ), ((-433 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1313
  apply criticalBallCertificate_not_mem (P := ⟨1147535055337323786928128, -2044784687082556377530368, 6678434726570384492724⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1314 : ∀ c : ℂ, ‖c - (⟨((245 / 256) : ℚ), ((-439 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1314
  apply criticalBallCertificate_not_mem (P := ⟨1156979788303063077355520, -2073118885979774248812544, 6678434726570384492724⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1315 : ∀ c : ℂ, ‖c - (⟨((245 / 256) : ℚ), ((-437 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1315
  apply criticalBallCertificate_not_mem (P := ⟨1156979788303063077355520, -2063674153014034958385152, 6678434726570384492724⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1316 : ∀ c : ℂ, ‖c - (⟨((247 / 256) : ℚ), ((-439 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1316
  apply criticalBallCertificate_not_mem (P := ⟨1166424521268802367782912, -2073118885979774248812544, 6678434726570384492724⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1317 : ∀ c : ℂ, ‖c - (⟨((493 / 512) : ℚ), ((-437 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((5279766235181561419253 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1317
  apply criticalBallCertificate_not_mem (P := ⟨1164063338027367545176064, -2063674153014034958385152, 5279766235181561419253⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1318 : ∀ c : ℂ, ‖c - (⟨((495 / 512) : ℚ), ((-437 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((5279766235181561419253 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1318
  apply criticalBallCertificate_not_mem (P := ⟨1168785704510237190389760, -2063674153014034958385152, 5279766235181561419253⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1319 : ∀ c : ℂ, ‖c - (⟨((245 / 256) : ℚ), ((-435 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1319
  apply criticalBallCertificate_not_mem (P := ⟨1156979788303063077355520, -2054229420048295667957760, 6678434726570384492724⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1320 : ∀ c : ℂ, ‖c - (⟨((489 / 512) : ℚ), ((-433 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((5279766235181561419253 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1320
  apply criticalBallCertificate_not_mem (P := ⟨1154618605061628254748672, -2044784687082556377530368, 5279766235181561419253⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1321 : ∀ c : ℂ, ‖c - (⟨((491 / 512) : ℚ), ((-433 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((5279766235181561419253 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1321
  apply criticalBallCertificate_not_mem (P := ⟨1159340971544497899962368, -2044784687082556377530368, 5279766235181561419253⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1322 : ∀ c : ℂ, ‖c - (⟨((493 / 512) : ℚ), ((-435 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((5279766235181561419253 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1322
  apply criticalBallCertificate_not_mem (P := ⟨1164063338027367545176064, -2054229420048295667957760, 5279766235181561419253⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1323 : ∀ c : ℂ, ‖c - (⟨((495 / 512) : ℚ), ((-871 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1323
  apply criticalBallCertificate_not_mem (P := ⟨1168785704510237190389760, -2056590603289730490564608, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1324 : ∀ c : ℂ, ‖c - (⟨((495 / 512) : ℚ), ((-869 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1324
  apply criticalBallCertificate_not_mem (P := ⟨1168785704510237190389760, -2051868236806860845350912, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1325 : ∀ c : ℂ, ‖c - (⟨((493 / 512) : ℚ), ((-867 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1325
  apply criticalBallCertificate_not_mem (P := ⟨1164063338027367545176064, -2047145870323991200137216, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1326 : ∀ c : ℂ, ‖c - (⟨((493 / 512) : ℚ), ((-865 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1326
  apply criticalBallCertificate_not_mem (P := ⟨1164063338027367545176064, -2042423503841121554923520, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1327 : ∀ c : ℂ, ‖c - (⟨((989 / 1024) : ℚ), ((-867 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((2639883117590780709627 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1327
  apply criticalBallCertificate_not_mem (P := ⟨1167605112889519779086336, -2047145870323991200137216, 2639883117590780709627⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1328 : ∀ c : ℂ, ‖c - (⟨((991 / 1024) : ℚ), ((-1735 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1328
  apply criticalBallCertificate_not_mem (P := ⟨1169966296130954601693184, -2048326461944708611440640, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1329 : ∀ c : ℂ, ‖c - (⟨((991 / 1024) : ℚ), ((-1733 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1329
  apply criticalBallCertificate_not_mem (P := ⟨1169966296130954601693184, -2045965278703273788833792, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1330 : ∀ c : ℂ, ‖c - (⟨((989 / 1024) : ℚ), ((-1731 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1330
  apply criticalBallCertificate_not_mem (P := ⟨1167605112889519779086336, -2043604095461838966226944, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1331 : ∀ c : ℂ, ‖c - (⟨((989 / 1024) : ℚ), ((-1729 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1331
  apply criticalBallCertificate_not_mem (P := ⟨1167605112889519779086336, -2041242912220404143620096, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1332 : ∀ c : ℂ, ‖c - (⟨((991 / 1024) : ℚ), ((-1731 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1332
  apply criticalBallCertificate_not_mem (P := ⟨1169966296130954601693184, -2043604095461838966226944, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1333 : ∀ c : ℂ, ‖c - (⟨((1981 / 2048) : ℚ), ((-1729 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((659970779397695177407 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1333
  apply criticalBallCertificate_not_mem (P := ⟨1169376000320595896041472, -2041242912220404143620096, 1319941558795390354814⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1334 : ∀ c : ℂ, ‖c - (⟨((1983 / 2048) : ℚ), ((-3459 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1334
  apply criticalBallCertificate_not_mem (P := ⟨1170556591941313307344896, -2041833208030762849271808, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1335 : ∀ c : ℂ, ‖c - (⟨((1983 / 2048) : ℚ), ((-3457 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1335
  apply criticalBallCertificate_not_mem (P := ⟨1170556591941313307344896, -2040652616410045437968384, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1336 : ∀ c : ℂ, ‖c - (⟨((32719 / 32768) : ℚ), ((-56657 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1336
  apply criticalBallCertificate_not_mem (P := ⟨1207118038695405638647808, -2090274357968324131815424, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1337 : ∀ c : ℂ, ‖c - (⟨((16359 / 16384) : ℚ), ((-28325 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1337
  apply criticalBallCertificate_not_mem (P := ⟨1207081145207258219544576, -2090016103551292198092800, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1338 : ∀ c : ℂ, ‖c - (⟨((32725 / 32768) : ℚ), ((-56667 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1338
  apply criticalBallCertificate_not_mem (P := ⟨1207339399624290153267200, -2090643292849798322847744, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1339 : ∀ c : ℂ, ‖c - (⟨((32725 / 32768) : ℚ), ((-56665 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1339
  apply criticalBallCertificate_not_mem (P := ⟨1207339399624290153267200, -2090569505873503484641280, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1340 : ∀ c : ℂ, ‖c - (⟨((32727 / 32768) : ℚ), ((-56667 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1340
  apply criticalBallCertificate_not_mem (P := ⟨1207413186600584991473664, -2090643292849798322847744, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1341 : ∀ c : ℂ, ‖c - (⟨((32727 / 32768) : ℚ), ((-56665 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1341
  apply criticalBallCertificate_not_mem (P := ⟨1207413186600584991473664, -2090569505873503484641280, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1342 : ∀ c : ℂ, ‖c - (⟨((32721 / 32768) : ℚ), ((-56657 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1342
  apply criticalBallCertificate_not_mem (P := ⟨1207191825671700476854272, -2090274357968324131815424, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1343 : ∀ c : ℂ, ‖c - (⟨((32723 / 32768) : ℚ), ((-28329 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1343
  apply criticalBallCertificate_not_mem (P := ⟨1207265612647995315060736, -2090311251456471550918656, 82496347424711897177⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1344 : ∀ c : ℂ, ‖c - (⟨((32725 / 32768) : ℚ), ((-56663 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1344
  apply criticalBallCertificate_not_mem (P := ⟨1207339399624290153267200, -2090495718897208646434816, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1345 : ∀ c : ℂ, ‖c - (⟨((32725 / 32768) : ℚ), ((-56661 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1345
  apply criticalBallCertificate_not_mem (P := ⟨1207339399624290153267200, -2090421931920913808228352, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1346 : ∀ c : ℂ, ‖c - (⟨((32727 / 32768) : ℚ), ((-28331 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1346
  apply criticalBallCertificate_not_mem (P := ⟨1207413186600584991473664, -2090458825409061227331584, 82496347424711897177⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1347 : ∀ c : ℂ, ‖c - (⟨((16363 / 16384) : ℚ), ((-28329 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1347
  apply criticalBallCertificate_not_mem (P := ⟨1207376293112437572370432, -2090311251456471550918656, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1348 : ∀ c : ℂ, ‖c - (⟨((16367 / 16384) : ℚ), ((-28335 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1348
  apply criticalBallCertificate_not_mem (P := ⟨1207671441017616925196288, -2090753973314240580157440, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1349 : ∀ c : ℂ, ‖c - (⟨((16367 / 16384) : ℚ), ((-28333 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1349
  apply criticalBallCertificate_not_mem (P := ⟨1207671441017616925196288, -2090606399361650903744512, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1350 : ∀ c : ℂ, ‖c - (⟨((16365 / 16384) : ℚ), ((-28331 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1350
  apply criticalBallCertificate_not_mem (P := ⟨1207523867065027248783360, -2090458825409061227331584, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1351 : ∀ c : ℂ, ‖c - (⟨((16365 / 16384) : ℚ), ((-28329 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1351
  apply criticalBallCertificate_not_mem (P := ⟨1207523867065027248783360, -2090311251456471550918656, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1352 : ∀ c : ℂ, ‖c - (⟨((16367 / 16384) : ℚ), ((-14165 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1352
  apply criticalBallCertificate_not_mem (P := ⟨1207671441017616925196288, -2090385038432766389125120, 164992694849423794353⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1353 : ∀ c : ℂ, ‖c - (⟨((16361 / 16384) : ℚ), ((-28327 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1353
  apply criticalBallCertificate_not_mem (P := ⟨1207228719159847895957504, -2090163677503881874505728, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1354 : ∀ c : ℂ, ‖c - (⟨((16361 / 16384) : ℚ), ((-28325 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1354
  apply criticalBallCertificate_not_mem (P := ⟨1207228719159847895957504, -2090016103551292198092800, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1355 : ∀ c : ℂ, ‖c - (⟨((16363 / 16384) : ℚ), ((-14163 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1355
  apply criticalBallCertificate_not_mem (P := ⟨1207376293112437572370432, -2090089890527587036299264, 164992694849423794353⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1356 : ∀ c : ℂ, ‖c - (⟨((8181 / 8192) : ℚ), ((-14161 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1356
  apply criticalBallCertificate_not_mem (P := ⟨1207302506136142734163968, -2089794742622407683473408, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1357 : ∀ c : ℂ, ‖c - (⟨((8183 / 8192) : ℚ), ((-14163 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1357
  apply criticalBallCertificate_not_mem (P := ⟨1207597654041322086989824, -2090089890527587036299264, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1358 : ∀ c : ℂ, ‖c - (⟨((8183 / 8192) : ℚ), ((-14161 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1358
  apply criticalBallCertificate_not_mem (P := ⟨1207597654041322086989824, -2089794742622407683473408, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1359 : ∀ c : ℂ, ‖c - (⟨((16369 / 16384) : ℚ), ((-28335 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1359
  apply criticalBallCertificate_not_mem (P := ⟨1207819014970206601609216, -2090753973314240580157440, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1360 : ∀ c : ℂ, ‖c - (⟨((16369 / 16384) : ℚ), ((-28333 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1360
  apply criticalBallCertificate_not_mem (P := ⟨1207819014970206601609216, -2090606399361650903744512, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1361 : ∀ c : ℂ, ‖c - (⟨((16371 / 16384) : ℚ), ((-14167 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1361
  apply criticalBallCertificate_not_mem (P := ⟨1207966588922796278022144, -2090680186337945741950976, 164992694849423794353⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1362 : ∀ c : ℂ, ‖c - (⟨((8185 / 8192) : ℚ), ((-14165 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1362
  apply criticalBallCertificate_not_mem (P := ⟨1207892801946501439815680, -2090385038432766389125120, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1363 : ∀ c : ℂ, ‖c - (⟨((8187 / 8192) : ℚ), ((-14167 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1363
  apply criticalBallCertificate_not_mem (P := ⟨1208187949851680792641536, -2090680186337945741950976, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1364 : ∀ c : ℂ, ‖c - (⟨((8187 / 8192) : ℚ), ((-14165 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1364
  apply criticalBallCertificate_not_mem (P := ⟨1208187949851680792641536, -2090385038432766389125120, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1365 : ∀ c : ℂ, ‖c - (⟨((4093 / 4096) : ℚ), ((-7081 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1365
  apply criticalBallCertificate_not_mem (P := ⟨1208040375899091116228608, -2089942316574997359886336, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1366 : ∀ c : ℂ, ‖c - (⟨((4095 / 4096) : ℚ), ((-7083 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1366
  apply criticalBallCertificate_not_mem (P := ⟨1208630671709449821880320, -2090532612385356065538048, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1367 : ∀ c : ℂ, ‖c - (⟨((4095 / 4096) : ℚ), ((-7081 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1367
  apply criticalBallCertificate_not_mem (P := ⟨1208630671709449821880320, -2089942316574997359886336, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1368 : ∀ c : ℂ, ‖c - (⟨((4093 / 4096) : ℚ), ((-7079 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1368
  apply criticalBallCertificate_not_mem (P := ⟨1208040375899091116228608, -2089352020764638654234624, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1369 : ∀ c : ℂ, ‖c - (⟨((4093 / 4096) : ℚ), ((-7077 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1369
  apply criticalBallCertificate_not_mem (P := ⟨1208040375899091116228608, -2088761724954279948582912, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1370 : ∀ c : ℂ, ‖c - (⟨((4095 / 4096) : ℚ), ((-3539 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((10312043428088987147 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1370
  apply criticalBallCertificate_not_mem (P := ⟨1208630671709449821880320, -2089056872859459301408768, 659970779397695177408⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1371 : ∀ c : ℂ, ‖c - (⟨((241 / 256) : ℚ), ((-431 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1371
  apply criticalBallCertificate_not_mem (P := ⟨1138090322371584496500736, -2035339954116817087102976, 6678434726570384492724⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1372 : ∀ c : ℂ, ‖c - (⟨((243 / 256) : ℚ), ((-431 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1372
  apply criticalBallCertificate_not_mem (P := ⟨1147535055337323786928128, -2035339954116817087102976, 6678434726570384492724⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1373 : ∀ c : ℂ, ‖c - (⟨((489 / 512) : ℚ), ((-863 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1373
  apply criticalBallCertificate_not_mem (P := ⟨1154618605061628254748672, -2037701137358251909709824, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1374 : ∀ c : ℂ, ‖c - (⟨((489 / 512) : ℚ), ((-861 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1374
  apply criticalBallCertificate_not_mem (P := ⟨1154618605061628254748672, -2032978770875382264496128, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1375 : ∀ c : ℂ, ‖c - (⟨((491 / 512) : ℚ), ((-863 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1375
  apply criticalBallCertificate_not_mem (P := ⟨1159340971544497899962368, -2037701137358251909709824, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1376 : ∀ c : ℂ, ‖c - (⟨((985 / 1024) : ℚ), ((-863 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((2639883117590780709627 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1376
  apply criticalBallCertificate_not_mem (P := ⟨1162882746406650133872640, -2037701137358251909709824, 2639883117590780709627⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1377 : ∀ c : ℂ, ‖c - (⟨((987 / 1024) : ℚ), ((-1727 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1377
  apply criticalBallCertificate_not_mem (P := ⟨1165243929648084956479488, -2038881728978969321013248, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1378 : ∀ c : ℂ, ‖c - (⟨((987 / 1024) : ℚ), ((-1725 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1378
  apply criticalBallCertificate_not_mem (P := ⟨1165243929648084956479488, -2036520545737534498406400, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1379 : ∀ c : ℂ, ‖c - (⟨((985 / 1024) : ℚ), ((-1723 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1379
  apply criticalBallCertificate_not_mem (P := ⟨1162882746406650133872640, -2034159362496099675799552, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1380 : ∀ c : ℂ, ‖c - (⟨((985 / 1024) : ℚ), ((-1721 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1380
  apply criticalBallCertificate_not_mem (P := ⟨1162882746406650133872640, -2031798179254664853192704, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1381 : ∀ c : ℂ, ‖c - (⟨((989 / 1024) : ℚ), ((-1727 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1381
  apply criticalBallCertificate_not_mem (P := ⟨1167605112889519779086336, -2038881728978969321013248, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1382 : ∀ c : ℂ, ‖c - (⟨((1977 / 2048) : ℚ), ((-1725 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((659970779397695177407 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1382
  apply criticalBallCertificate_not_mem (P := ⟨1167014817079161073434624, -2036520545737534498406400, 1319941558795390354814⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1383 : ∀ c : ℂ, ‖c - (⟨((1979 / 2048) : ℚ), ((-3451 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1383
  apply criticalBallCertificate_not_mem (P := ⟨1168195408699878484738048, -2037110841547893204058112, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1384 : ∀ c : ℂ, ‖c - (⟨((1979 / 2048) : ℚ), ((-3449 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1384
  apply criticalBallCertificate_not_mem (P := ⟨1168195408699878484738048, -2035930249927175792754688, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1385 : ∀ c : ℂ, ‖c - (⟨((1981 / 2048) : ℚ), ((-3455 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1385
  apply criticalBallCertificate_not_mem (P := ⟨1169376000320595896041472, -2039472024789328026664960, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1386 : ∀ c : ℂ, ‖c - (⟨((1981 / 2048) : ℚ), ((-3453 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1386
  apply criticalBallCertificate_not_mem (P := ⟨1169376000320595896041472, -2038291433168610615361536, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1387 : ∀ c : ℂ, ‖c - (⟨((3961 / 4096) : ℚ), ((-3451 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((10312043428088987147 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1387
  apply criticalBallCertificate_not_mem (P := ⟨1169080852415416543215616, -2037110841547893204058112, 659970779397695177408⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1388 : ∀ c : ℂ, ‖c - (⟨((3963 / 4096) : ℚ), ((-6903 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1388
  apply criticalBallCertificate_not_mem (P := ⟨1169671148225775248867328, -2037405989453072556883968, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1389 : ∀ c : ℂ, ‖c - (⟨((7925 / 8192) : ℚ), ((-6901 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1389
  apply criticalBallCertificate_not_mem (P := ⟨1169523574273185572454400, -2036815693642713851232256, 329985389698847588705⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1390 : ∀ c : ℂ, ‖c - (⟨((7927 / 8192) : ℚ), ((-6901 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1390
  apply criticalBallCertificate_not_mem (P := ⟨1169818722178364925280256, -2036815693642713851232256, 329985389698847588705⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1391 : ∀ c : ℂ, ‖c - (⟨((3961 / 4096) : ℚ), ((-6899 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1391
  apply criticalBallCertificate_not_mem (P := ⟨1169080852415416543215616, -2036225397832355145580544, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1392 : ∀ c : ℂ, ‖c - (⟨((7921 / 8192) : ℚ), ((-6897 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1392
  apply criticalBallCertificate_not_mem (P := ⟨1168933278462826866802688, -2035635102021996439928832, 329985389698847588705⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1393 : ∀ c : ℂ, ‖c - (⟨((7923 / 8192) : ℚ), ((-13795 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1393
  apply criticalBallCertificate_not_mem (P := ⟨1169228426368006219628544, -2035782675974586116341760, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1394 : ∀ c : ℂ, ‖c - (⟨((15845 / 16384) : ℚ), ((-13793 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1394
  apply criticalBallCertificate_not_mem (P := ⟨1169154639391711381422080, -2035487528069406763515904, 164992694849423794353⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1395 : ∀ c : ℂ, ‖c - (⟨((15847 / 16384) : ℚ), ((-27587 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1395
  apply criticalBallCertificate_not_mem (P := ⟨1169302213344301057835008, -2035561315045701601722368, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1396 : ∀ c : ℂ, ‖c - (⟨((7925 / 8192) : ℚ), ((-13799 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1396
  apply criticalBallCertificate_not_mem (P := ⟨1169523574273185572454400, -2036372971784944821993472, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1397 : ∀ c : ℂ, ‖c - (⟨((7925 / 8192) : ℚ), ((-13797 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1397
  apply criticalBallCertificate_not_mem (P := ⟨1169523574273185572454400, -2036077823879765469167616, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1398 : ∀ c : ℂ, ‖c - (⟨((7927 / 8192) : ℚ), ((-13799 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1398
  apply criticalBallCertificate_not_mem (P := ⟨1169818722178364925280256, -2036372971784944821993472, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1399 : ∀ c : ℂ, ‖c - (⟨((15853 / 16384) : ℚ), ((-13797 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1399
  apply criticalBallCertificate_not_mem (P := ⟨1169744935202070087073792, -2036077823879765469167616, 164992694849423794353⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1400 : ∀ c : ℂ, ‖c - (⟨((15855 / 16384) : ℚ), ((-13797 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1400
  apply criticalBallCertificate_not_mem (P := ⟨1169892509154659763486720, -2036077823879765469167616, 164992694849423794353⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1401 : ∀ c : ℂ, ‖c - (⟨((15849 / 16384) : ℚ), ((-27591 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1401
  apply criticalBallCertificate_not_mem (P := ⟨1169449787296890734247936, -2035856462950880954548224, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1402 : ∀ c : ℂ, ‖c - (⟨((15849 / 16384) : ℚ), ((-27589 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1402
  apply criticalBallCertificate_not_mem (P := ⟨1169449787296890734247936, -2035708888998291278135296, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1403 : ∀ c : ℂ, ‖c - (⟨((15851 / 16384) : ℚ), ((-27591 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1403
  apply criticalBallCertificate_not_mem (P := ⟨1169597361249480410660864, -2035856462950880954548224, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1404 : ∀ c : ℂ, ‖c - (⟨((15851 / 16384) : ℚ), ((-27589 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1404
  apply criticalBallCertificate_not_mem (P := ⟨1169597361249480410660864, -2035708888998291278135296, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1405 : ∀ c : ℂ, ‖c - (⟨((31697 / 32768) : ℚ), ((-27587 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1405
  apply criticalBallCertificate_not_mem (P := ⟨1169412893808743315144704, -2035561315045701601722368, 82496347424711897177⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1406 : ∀ c : ℂ, ‖c - (⟨((31699 / 32768) : ℚ), ((-55175 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1406
  apply criticalBallCertificate_not_mem (P := ⟨1169486680785038153351168, -2035598208533849020825600, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1407 : ∀ c : ℂ, ‖c - (⟨((31699 / 32768) : ℚ), ((-55173 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1407
  apply criticalBallCertificate_not_mem (P := ⟨1169486680785038153351168, -2035524421557554182619136, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

end Submission.Obl.characteristic_ray_cover_lower_half
