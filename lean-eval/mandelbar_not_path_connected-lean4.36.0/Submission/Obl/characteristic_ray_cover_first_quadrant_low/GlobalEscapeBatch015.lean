import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.CriticalBallCertificate
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalEscapeData015

open Complex Set Filter Topology Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.characteristic_ray_cover_first_quadrant_low

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalEscape1920 : ∀ c : ℂ, ‖c - (⟨((651 / 2048) : ℚ), ((1781 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1920
  apply criticalBallCertificate_not_mem (P := ⟨384282572543517379264512, 1051316838248854765699072, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1921 : ∀ c : ℂ, ‖c - (⟨((651 / 2048) : ℚ), ((1783 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1921
  apply criticalBallCertificate_not_mem (P := ⟨384282572543517379264512, 1052497429869572177002496, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1922 : ∀ c : ℂ, ‖c - (⟨((649 / 2048) : ℚ), ((893 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((659970779397695177407 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1922
  apply criticalBallCertificate_not_mem (P := ⟨383101980922799967961088, 1054268317300648293957632, 1319941558795390354814⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1923 : ∀ c : ℂ, ‖c - (⟨((651 / 2048) : ℚ), ((893 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((659970779397695177407 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1923
  apply criticalBallCertificate_not_mem (P := ⟨384282572543517379264512, 1054268317300648293957632, 1319941558795390354814⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1924 : ∀ c : ℂ, ‖c - (⟨((325 / 1024) : ℚ), ((895 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1924
  apply criticalBallCertificate_not_mem (P := ⟨383692276733158673612800, 1056629500542083116564480, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1925 : ∀ c : ℂ, ‖c - (⟨((33 / 128) : ℚ), ((113 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1925
  apply criticalBallCertificate_not_mem (P := ⟨311676187869396584103936, 1067254825128539818295296, 13356869453140768985447⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1926 : ∀ c : ℂ, ‖c - (⟨((33 / 128) : ℚ), ((115 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1926
  apply criticalBallCertificate_not_mem (P := ⟨311676187869396584103936, 1086144291060018399150080, 13356869453140768985447⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1927 : ∀ c : ℂ, ‖c - (⟨((69 / 256) : ℚ), ((113 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((10559532470363122838505 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1927
  apply criticalBallCertificate_not_mem (P := ⟨325843287318005519745024, 1067254825128539818295296, 10559532470363122838505⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1928 : ∀ c : ℂ, ‖c - (⟨((71 / 256) : ℚ), ((225 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1928
  apply criticalBallCertificate_not_mem (P := ⟨335288020283744810172416, 1062532458645670173081600, 6678434726570384492724⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1929 : ∀ c : ℂ, ‖c - (⟨((71 / 256) : ℚ), ((227 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1929
  apply criticalBallCertificate_not_mem (P := ⟨335288020283744810172416, 1071977191611409463508992, 6678434726570384492724⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1930 : ∀ c : ℂ, ‖c - (⟨((35 / 128) : ℚ), ((115 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1930
  apply criticalBallCertificate_not_mem (P := ⟨330565653800875164958720, 1086144291060018399150080, 13356869453140768985447⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1931 : ∀ c : ℂ, ‖c - (⟨((33 / 128) : ℚ), ((117 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1931
  apply criticalBallCertificate_not_mem (P := ⟨311676187869396584103936, 1105033756991496980004864, 13356869453140768985447⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1932 : ∀ c : ℂ, ‖c - (⟨((33 / 128) : ℚ), ((119 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1932
  apply criticalBallCertificate_not_mem (P := ⟨311676187869396584103936, 1123923222922975560859648, 13356869453140768985447⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1933 : ∀ c : ℂ, ‖c - (⟨((35 / 128) : ℚ), ((117 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1933
  apply criticalBallCertificate_not_mem (P := ⟨330565653800875164958720, 1105033756991496980004864, 13356869453140768985447⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1934 : ∀ c : ℂ, ‖c - (⟨((35 / 128) : ℚ), ((119 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1934
  apply criticalBallCertificate_not_mem (P := ⟨330565653800875164958720, 1123923222922975560859648, 13356869453140768985447⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1935 : ∀ c : ℂ, ‖c - (⟨((73 / 256) : ℚ), ((225 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1935
  apply criticalBallCertificate_not_mem (P := ⟨344732753249484100599808, 1062532458645670173081600, 6678434726570384492724⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1936 : ∀ c : ℂ, ‖c - (⟨((73 / 256) : ℚ), ((227 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1936
  apply criticalBallCertificate_not_mem (P := ⟨344732753249484100599808, 1071977191611409463508992, 6678434726570384492724⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1937 : ∀ c : ℂ, ‖c - (⟨((75 / 256) : ℚ), ((225 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1937
  apply criticalBallCertificate_not_mem (P := ⟨354177486215223391027200, 1062532458645670173081600, 6678434726570384492724⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1938 : ∀ c : ℂ, ‖c - (⟨((75 / 256) : ℚ), ((227 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1938
  apply criticalBallCertificate_not_mem (P := ⟨354177486215223391027200, 1071977191611409463508992, 6678434726570384492724⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1939 : ∀ c : ℂ, ‖c - (⟨((73 / 256) : ℚ), ((229 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1939
  apply criticalBallCertificate_not_mem (P := ⟨344732753249484100599808, 1081421924577148753936384, 6678434726570384492724⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1940 : ∀ c : ℂ, ‖c - (⟨((73 / 256) : ℚ), ((231 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1940
  apply criticalBallCertificate_not_mem (P := ⟨344732753249484100599808, 1090866657542888044363776, 6678434726570384492724⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1941 : ∀ c : ℂ, ‖c - (⟨((75 / 256) : ℚ), ((229 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1941
  apply criticalBallCertificate_not_mem (P := ⟨354177486215223391027200, 1081421924577148753936384, 6678434726570384492724⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1942 : ∀ c : ℂ, ‖c - (⟨((75 / 256) : ℚ), ((231 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1942
  apply criticalBallCertificate_not_mem (P := ⟨354177486215223391027200, 1090866657542888044363776, 6678434726570384492724⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1943 : ∀ c : ℂ, ‖c - (⟨((153 / 512) : ℚ), ((449 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1943
  apply criticalBallCertificate_not_mem (P := ⟨361261035939527858847744, 1060171275404235350474752, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1944 : ∀ c : ℂ, ‖c - (⟨((153 / 512) : ℚ), ((451 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1944
  apply criticalBallCertificate_not_mem (P := ⟨361261035939527858847744, 1064893641887104995688448, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1945 : ∀ c : ℂ, ‖c - (⟨((155 / 512) : ℚ), ((449 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1945
  apply criticalBallCertificate_not_mem (P := ⟨365983402422397504061440, 1060171275404235350474752, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1946 : ∀ c : ℂ, ‖c - (⟨((155 / 512) : ℚ), ((451 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1946
  apply criticalBallCertificate_not_mem (P := ⟨365983402422397504061440, 1064893641887104995688448, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1947 : ∀ c : ℂ, ‖c - (⟨((153 / 512) : ℚ), ((227 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((5279766235181561419253 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1947
  apply criticalBallCertificate_not_mem (P := ⟨361261035939527858847744, 1071977191611409463508992, 5279766235181561419253⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1948 : ∀ c : ℂ, ‖c - (⟨((155 / 512) : ℚ), ((227 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((5279766235181561419253 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1948
  apply criticalBallCertificate_not_mem (P := ⟨365983402422397504061440, 1071977191611409463508992, 5279766235181561419253⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1949 : ∀ c : ℂ, ‖c - (⟨((157 / 512) : ℚ), ((449 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1949
  apply criticalBallCertificate_not_mem (P := ⟨370705768905267149275136, 1060171275404235350474752, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1950 : ∀ c : ℂ, ‖c - (⟨((157 / 512) : ℚ), ((451 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1950
  apply criticalBallCertificate_not_mem (P := ⟨370705768905267149275136, 1064893641887104995688448, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1951 : ∀ c : ℂ, ‖c - (⟨((159 / 512) : ℚ), ((449 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1951
  apply criticalBallCertificate_not_mem (P := ⟨375428135388136794488832, 1060171275404235350474752, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1952 : ∀ c : ℂ, ‖c - (⟨((159 / 512) : ℚ), ((451 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1952
  apply criticalBallCertificate_not_mem (P := ⟨375428135388136794488832, 1064893641887104995688448, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1953 : ∀ c : ℂ, ‖c - (⟨((157 / 512) : ℚ), ((453 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1953
  apply criticalBallCertificate_not_mem (P := ⟨370705768905267149275136, 1069616008369974640902144, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1954 : ∀ c : ℂ, ‖c - (⟨((157 / 512) : ℚ), ((455 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1954
  apply criticalBallCertificate_not_mem (P := ⟨370705768905267149275136, 1074338374852844286115840, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1955 : ∀ c : ℂ, ‖c - (⟨((159 / 512) : ℚ), ((453 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1955
  apply criticalBallCertificate_not_mem (P := ⟨375428135388136794488832, 1069616008369974640902144, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1956 : ∀ c : ℂ, ‖c - (⟨((159 / 512) : ℚ), ((455 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1956
  apply criticalBallCertificate_not_mem (P := ⟨375428135388136794488832, 1074338374852844286115840, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1957 : ∀ c : ℂ, ‖c - (⟨((77 / 256) : ℚ), ((229 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1957
  apply criticalBallCertificate_not_mem (P := ⟨363622219180962681454592, 1081421924577148753936384, 6678434726570384492724⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1958 : ∀ c : ℂ, ‖c - (⟨((77 / 256) : ℚ), ((231 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1958
  apply criticalBallCertificate_not_mem (P := ⟨363622219180962681454592, 1090866657542888044363776, 6678434726570384492724⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1959 : ∀ c : ℂ, ‖c - (⟨((157 / 512) : ℚ), ((229 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((5279766235181561419253 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1959
  apply criticalBallCertificate_not_mem (P := ⟨370705768905267149275136, 1081421924577148753936384, 5279766235181561419253⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1960 : ∀ c : ℂ, ‖c - (⟨((159 / 512) : ℚ), ((229 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((5279766235181561419253 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1960
  apply criticalBallCertificate_not_mem (P := ⟨375428135388136794488832, 1081421924577148753936384, 5279766235181561419253⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1961 : ∀ c : ℂ, ‖c - (⟨((79 / 256) : ℚ), ((231 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1961
  apply criticalBallCertificate_not_mem (P := ⟨373066952146701971881984, 1090866657542888044363776, 6678434726570384492724⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1962 : ∀ c : ℂ, ‖c - (⟨((37 / 128) : ℚ), ((119 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1962
  apply criticalBallCertificate_not_mem (P := ⟨349455119732353745813504, 1123923222922975560859648, 13356869453140768985447⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1963 : ∀ c : ℂ, ‖c - (⟨((77 / 256) : ℚ), ((233 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1963
  apply criticalBallCertificate_not_mem (P := ⟨363622219180962681454592, 1100311390508627334791168, 6678434726570384492724⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1964 : ∀ c : ℂ, ‖c - (⟨((77 / 256) : ℚ), ((235 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1964
  apply criticalBallCertificate_not_mem (P := ⟨363622219180962681454592, 1109756123474366625218560, 6678434726570384492724⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1965 : ∀ c : ℂ, ‖c - (⟨((79 / 256) : ℚ), ((233 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1965
  apply criticalBallCertificate_not_mem (P := ⟨373066952146701971881984, 1100311390508627334791168, 6678434726570384492724⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1966 : ∀ c : ℂ, ‖c - (⟨((79 / 256) : ℚ), ((235 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1966
  apply criticalBallCertificate_not_mem (P := ⟨373066952146701971881984, 1109756123474366625218560, 6678434726570384492724⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1967 : ∀ c : ℂ, ‖c - (⟨((321 / 1024) : ℚ), ((449 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((2639883117590780709627 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1967
  apply criticalBallCertificate_not_mem (P := ⟨378969910250289028399104, 1060171275404235350474752, 2639883117590780709627⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1968 : ∀ c : ℂ, ‖c - (⟨((323 / 1024) : ℚ), ((897 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1968
  apply criticalBallCertificate_not_mem (P := ⟨381331093491723851005952, 1058990683783517939171328, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1969 : ∀ c : ℂ, ‖c - (⟨((323 / 1024) : ℚ), ((899 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1969
  apply criticalBallCertificate_not_mem (P := ⟨381331093491723851005952, 1061351867024952761778176, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1970 : ∀ c : ℂ, ‖c - (⟨((161 / 512) : ℚ), ((451 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1970
  apply criticalBallCertificate_not_mem (P := ⟨380150501871006439702528, 1064893641887104995688448, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1971 : ∀ c : ℂ, ‖c - (⟨((325 / 1024) : ℚ), ((897 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1971
  apply criticalBallCertificate_not_mem (P := ⟨383692276733158673612800, 1058990683783517939171328, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1972 : ∀ c : ℂ, ‖c - (⟨((325 / 1024) : ℚ), ((899 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1972
  apply criticalBallCertificate_not_mem (P := ⟨383692276733158673612800, 1061351867024952761778176, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1973 : ∀ c : ℂ, ‖c - (⟨((327 / 1024) : ℚ), ((897 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1973
  apply criticalBallCertificate_not_mem (P := ⟨386053459974593496219648, 1058990683783517939171328, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1974 : ∀ c : ℂ, ‖c - (⟨((327 / 1024) : ℚ), ((899 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1974
  apply criticalBallCertificate_not_mem (P := ⟨386053459974593496219648, 1061351867024952761778176, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1975 : ∀ c : ℂ, ‖c - (⟨((325 / 1024) : ℚ), ((451 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((2639883117590780709627 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1975
  apply criticalBallCertificate_not_mem (P := ⟨383692276733158673612800, 1064893641887104995688448, 2639883117590780709627⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1976 : ∀ c : ℂ, ‖c - (⟨((327 / 1024) : ℚ), ((451 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((2639883117590780709627 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1976
  apply criticalBallCertificate_not_mem (P := ⟨386053459974593496219648, 1064893641887104995688448, 2639883117590780709627⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1977 : ∀ c : ℂ, ‖c - (⟨((161 / 512) : ℚ), ((453 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1977
  apply criticalBallCertificate_not_mem (P := ⟨380150501871006439702528, 1069616008369974640902144, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1978 : ∀ c : ℂ, ‖c - (⟨((161 / 512) : ℚ), ((455 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1978
  apply criticalBallCertificate_not_mem (P := ⟨380150501871006439702528, 1074338374852844286115840, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1979 : ∀ c : ℂ, ‖c - (⟨((163 / 512) : ℚ), ((453 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1979
  apply criticalBallCertificate_not_mem (P := ⟨384872868353876084916224, 1069616008369974640902144, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1980 : ∀ c : ℂ, ‖c - (⟨((163 / 512) : ℚ), ((455 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1980
  apply criticalBallCertificate_not_mem (P := ⟨384872868353876084916224, 1074338374852844286115840, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1981 : ∀ c : ℂ, ‖c - (⟨((329 / 1024) : ℚ), ((899 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1981
  apply criticalBallCertificate_not_mem (P := ⟨388414643216028318826496, 1061351867024952761778176, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1982 : ∀ c : ℂ, ‖c - (⟨((331 / 1024) : ℚ), ((899 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1982
  apply criticalBallCertificate_not_mem (P := ⟨390775826457463141433344, 1061351867024952761778176, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1983 : ∀ c : ℂ, ‖c - (⟨((329 / 1024) : ℚ), ((901 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1983
  apply criticalBallCertificate_not_mem (P := ⟨388414643216028318826496, 1063713050266387584385024, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1984 : ∀ c : ℂ, ‖c - (⟨((329 / 1024) : ℚ), ((903 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1984
  apply criticalBallCertificate_not_mem (P := ⟨388414643216028318826496, 1066074233507822406991872, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1985 : ∀ c : ℂ, ‖c - (⟨((331 / 1024) : ℚ), ((901 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1985
  apply criticalBallCertificate_not_mem (P := ⟨390775826457463141433344, 1063713050266387584385024, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1986 : ∀ c : ℂ, ‖c - (⟨((331 / 1024) : ℚ), ((903 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1986
  apply criticalBallCertificate_not_mem (P := ⟨390775826457463141433344, 1066074233507822406991872, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1987 : ∀ c : ℂ, ‖c - (⟨((161 / 512) : ℚ), ((457 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1987
  apply criticalBallCertificate_not_mem (P := ⟨380150501871006439702528, 1079060741335713931329536, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1988 : ∀ c : ℂ, ‖c - (⟨((161 / 512) : ℚ), ((459 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1988
  apply criticalBallCertificate_not_mem (P := ⟨380150501871006439702528, 1083783107818583576543232, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1989 : ∀ c : ℂ, ‖c - (⟨((163 / 512) : ℚ), ((457 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1989
  apply criticalBallCertificate_not_mem (P := ⟨384872868353876084916224, 1079060741335713931329536, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1990 : ∀ c : ℂ, ‖c - (⟨((163 / 512) : ℚ), ((459 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1990
  apply criticalBallCertificate_not_mem (P := ⟨384872868353876084916224, 1083783107818583576543232, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1991 : ∀ c : ℂ, ‖c - (⟨((165 / 512) : ℚ), ((457 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1991
  apply criticalBallCertificate_not_mem (P := ⟨389595234836745730129920, 1079060741335713931329536, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1992 : ∀ c : ℂ, ‖c - (⟨((165 / 512) : ℚ), ((459 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1992
  apply criticalBallCertificate_not_mem (P := ⟨389595234836745730129920, 1083783107818583576543232, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1993 : ∀ c : ℂ, ‖c - (⟨((167 / 512) : ℚ), ((459 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1993
  apply criticalBallCertificate_not_mem (P := ⟨394317601319615375343616, 1083783107818583576543232, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1994 : ∀ c : ℂ, ‖c - (⟨((81 / 256) : ℚ), ((235 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1994
  apply criticalBallCertificate_not_mem (P := ⟨382511685112441262309376, 1109756123474366625218560, 6678434726570384492724⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

end Submission.Obl.characteristic_ray_cover_first_quadrant_low
