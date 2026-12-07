import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_first_quadrant_high.RegionCoverGlue007

namespace Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalParameterCover

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalCoverNode08969 : (⟨(471 / 1024), (59 / 128), (591 / 512), (1183 / 1024)⟩ : Rectangle).Covered :=
  globalBox4492 globalEscape2229

theorem globalCoverNode08970 : (⟨(471 / 1024), (59 / 128), (1183 / 1024), (37 / 32)⟩ : Rectangle).Covered :=
  globalBox4493 globalEscape2230

theorem globalCoverNode08971 : (⟨(471 / 1024), (59 / 128), (591 / 512), (37 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1183 / 1024) globalCoverNode08969 globalCoverNode08970

theorem globalCoverNode08972 : (⟨(235 / 512), (59 / 128), (591 / 512), (37 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (471 / 1024) globalCoverNode08968 globalCoverNode08971

theorem globalCoverNode08973 : (⟨(235 / 512), (59 / 128), (295 / 256), (37 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (591 / 512) globalCoverNode08965 globalCoverNode08972

theorem globalCoverNode08974 : (⟨(117 / 256), (59 / 128), (295 / 256), (37 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (235 / 512) globalCoverNode08956 globalCoverNode08973

theorem globalCoverNode08975 : (⟨(117 / 256), (59 / 128), (147 / 128), (37 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (295 / 256) globalCoverNode08931 globalCoverNode08974

theorem globalCoverNode08976 : (⟨(29 / 64), (59 / 128), (147 / 128), (37 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (117 / 256) globalCoverNode08888 globalCoverNode08975

theorem globalCoverNode08977 : (⟨(29 / 64), (59 / 128), (73 / 64), (37 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (147 / 128) globalCoverNode08545 globalCoverNode08976

theorem globalCoverNode08978 : (⟨(59 / 128), (15 / 32), (73 / 64), (147 / 128)⟩ : Rectangle).Covered :=
  globalBox4494 globalRepelling2117

theorem globalCoverNode08979 : (⟨(59 / 128), (237 / 512), (147 / 128), (589 / 512)⟩ : Rectangle).Covered :=
  globalBox4495 globalRepelling2118

theorem globalCoverNode08980 : (⟨(59 / 128), (237 / 512), (589 / 512), (295 / 256)⟩ : Rectangle).Covered :=
  globalBox4496 globalRepelling2119

theorem globalCoverNode08981 : (⟨(59 / 128), (237 / 512), (147 / 128), (295 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (589 / 512) globalCoverNode08979 globalCoverNode08980

theorem globalCoverNode08982 : (⟨(237 / 512), (119 / 256), (147 / 128), (589 / 512)⟩ : Rectangle).Covered :=
  globalBox4497 globalEscape2231

theorem globalCoverNode08983 : (⟨(237 / 512), (119 / 256), (589 / 512), (295 / 256)⟩ : Rectangle).Covered :=
  globalBox4498 globalEscape2232

theorem globalCoverNode08984 : (⟨(237 / 512), (119 / 256), (147 / 128), (295 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (589 / 512) globalCoverNode08982 globalCoverNode08983

theorem globalCoverNode08985 : (⟨(59 / 128), (119 / 256), (147 / 128), (295 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (237 / 512) globalCoverNode08981 globalCoverNode08984

theorem globalCoverNode08986 : (⟨(59 / 128), (473 / 1024), (295 / 256), (1181 / 1024)⟩ : Rectangle).Covered :=
  globalBox4499 globalEscape2233

theorem globalCoverNode08987 : (⟨(59 / 128), (473 / 1024), (1181 / 1024), (591 / 512)⟩ : Rectangle).Covered :=
  globalBox4500 globalEscape2234

theorem globalCoverNode08988 : (⟨(59 / 128), (473 / 1024), (295 / 256), (591 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1181 / 1024) globalCoverNode08986 globalCoverNode08987

theorem globalCoverNode08989 : (⟨(473 / 1024), (237 / 512), (295 / 256), (591 / 512)⟩ : Rectangle).Covered :=
  globalBox4501 globalEscape2235

theorem globalCoverNode08990 : (⟨(59 / 128), (237 / 512), (295 / 256), (591 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (473 / 1024) globalCoverNode08988 globalCoverNode08989

theorem globalCoverNode08991 : (⟨(59 / 128), (473 / 1024), (591 / 512), (1183 / 1024)⟩ : Rectangle).Covered :=
  globalBox4502 globalEscape2236

theorem globalCoverNode08992 : (⟨(59 / 128), (473 / 1024), (1183 / 1024), (37 / 32)⟩ : Rectangle).Covered :=
  globalBox4503 globalEscape2237

theorem globalCoverNode08993 : (⟨(59 / 128), (473 / 1024), (591 / 512), (37 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1183 / 1024) globalCoverNode08991 globalCoverNode08992

theorem globalCoverNode08994 : (⟨(473 / 1024), (237 / 512), (591 / 512), (37 / 32)⟩ : Rectangle).Covered :=
  globalBox4504 globalEscape2238

theorem globalCoverNode08995 : (⟨(59 / 128), (237 / 512), (591 / 512), (37 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (473 / 1024) globalCoverNode08993 globalCoverNode08994

theorem globalCoverNode08996 : (⟨(59 / 128), (237 / 512), (295 / 256), (37 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (591 / 512) globalCoverNode08990 globalCoverNode08995

theorem globalCoverNode08997 : (⟨(237 / 512), (119 / 256), (295 / 256), (591 / 512)⟩ : Rectangle).Covered :=
  globalBox4505 globalRepelling2120

theorem globalCoverNode08998 : (⟨(237 / 512), (475 / 1024), (591 / 512), (37 / 32)⟩ : Rectangle).Covered :=
  globalBox4506 globalEscape2239

theorem globalCoverNode08999 : (⟨(475 / 1024), (119 / 256), (591 / 512), (37 / 32)⟩ : Rectangle).Covered :=
  globalBox4507 globalEscape2240

theorem globalCoverNode09000 : (⟨(237 / 512), (119 / 256), (591 / 512), (37 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (475 / 1024) globalCoverNode08998 globalCoverNode08999

theorem globalCoverNode09001 : (⟨(237 / 512), (119 / 256), (295 / 256), (37 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (591 / 512) globalCoverNode08997 globalCoverNode09000

theorem globalCoverNode09002 : (⟨(59 / 128), (119 / 256), (295 / 256), (37 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (237 / 512) globalCoverNode08996 globalCoverNode09001

theorem globalCoverNode09003 : (⟨(59 / 128), (119 / 256), (147 / 128), (37 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (295 / 256) globalCoverNode08985 globalCoverNode09002

theorem globalCoverNode09004 : (⟨(119 / 256), (15 / 32), (147 / 128), (295 / 256)⟩ : Rectangle).Covered :=
  globalBox4508 globalRepelling2121

theorem globalCoverNode09005 : (⟨(119 / 256), (239 / 512), (295 / 256), (591 / 512)⟩ : Rectangle).Covered :=
  globalBox4509 globalEscape2241

theorem globalCoverNode09006 : (⟨(119 / 256), (239 / 512), (591 / 512), (37 / 32)⟩ : Rectangle).Covered :=
  globalBox4510 globalEscape2242

theorem globalCoverNode09007 : (⟨(119 / 256), (239 / 512), (295 / 256), (37 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (591 / 512) globalCoverNode09005 globalCoverNode09006

theorem globalCoverNode09008 : (⟨(239 / 512), (15 / 32), (295 / 256), (37 / 32)⟩ : Rectangle).Covered :=
  globalBox4511 globalEscape2243

theorem globalCoverNode09009 : (⟨(119 / 256), (15 / 32), (295 / 256), (37 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (239 / 512) globalCoverNode09007 globalCoverNode09008

theorem globalCoverNode09010 : (⟨(119 / 256), (15 / 32), (147 / 128), (37 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (295 / 256) globalCoverNode09004 globalCoverNode09009

theorem globalCoverNode09011 : (⟨(59 / 128), (15 / 32), (147 / 128), (37 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (119 / 256) globalCoverNode09003 globalCoverNode09010

theorem globalCoverNode09012 : (⟨(59 / 128), (15 / 32), (73 / 64), (37 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (147 / 128) globalCoverNode08978 globalCoverNode09011

theorem globalCoverNode09013 : (⟨(29 / 64), (15 / 32), (73 / 64), (37 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (59 / 128) globalCoverNode08977 globalCoverNode09012

theorem globalCoverNode09014 : (⟨(29 / 64), (15 / 32), (9 / 8), (37 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (73 / 64) globalCoverNode08526 globalCoverNode09013

theorem globalCoverNode09015 : (⟨(7 / 16), (15 / 32), (9 / 8), (37 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (29 / 64) globalCoverNode08519 globalCoverNode09014

theorem globalCoverNode09016 : (⟨(7 / 16), (57 / 128), (37 / 32), (149 / 128)⟩ : Rectangle).Covered :=
  globalBox4512 globalRepelling2122

theorem globalCoverNode09017 : (⟨(7 / 16), (57 / 128), (149 / 128), (75 / 64)⟩ : Rectangle).Covered :=
  globalBox4513 globalRepelling2123

theorem globalCoverNode09018 : (⟨(7 / 16), (57 / 128), (37 / 32), (75 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (149 / 128) globalCoverNode09016 globalCoverNode09017

theorem globalCoverNode09019 : (⟨(57 / 128), (29 / 64), (37 / 32), (149 / 128)⟩ : Rectangle).Covered :=
  globalBox4514 globalRepelling2124

theorem globalCoverNode09020 : (⟨(57 / 128), (29 / 64), (149 / 128), (75 / 64)⟩ : Rectangle).Covered :=
  globalBox4515 globalRepelling2125

theorem globalCoverNode09021 : (⟨(57 / 128), (29 / 64), (37 / 32), (75 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (149 / 128) globalCoverNode09019 globalCoverNode09020

theorem globalCoverNode09022 : (⟨(7 / 16), (29 / 64), (37 / 32), (75 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (57 / 128) globalCoverNode09018 globalCoverNode09021

theorem globalCoverNode09023 : (⟨(7 / 16), (29 / 64), (75 / 64), (19 / 16)⟩ : Rectangle).Covered :=
  globalBox4516 globalRepelling2126

theorem globalCoverNode09024 : (⟨(7 / 16), (29 / 64), (37 / 32), (19 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (75 / 64) globalCoverNode09022 globalCoverNode09023

theorem globalCoverNode09025 : (⟨(29 / 64), (117 / 256), (37 / 32), (297 / 256)⟩ : Rectangle).Covered :=
  globalBox4517 globalRepelling2127

theorem globalCoverNode09026 : (⟨(29 / 64), (117 / 256), (297 / 256), (149 / 128)⟩ : Rectangle).Covered :=
  globalBox4518 globalRepelling2128

theorem globalCoverNode09027 : (⟨(29 / 64), (117 / 256), (37 / 32), (149 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (297 / 256) globalCoverNode09025 globalCoverNode09026

theorem globalCoverNode09028 : (⟨(117 / 256), (235 / 512), (37 / 32), (593 / 512)⟩ : Rectangle).Covered :=
  globalBox4519 globalRepelling2129

theorem globalCoverNode09029 : (⟨(117 / 256), (235 / 512), (593 / 512), (297 / 256)⟩ : Rectangle).Covered :=
  globalBox4520 globalRepelling2130

theorem globalCoverNode09030 : (⟨(117 / 256), (235 / 512), (37 / 32), (297 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (593 / 512) globalCoverNode09028 globalCoverNode09029

theorem globalCoverNode09031 : (⟨(235 / 512), (59 / 128), (37 / 32), (593 / 512)⟩ : Rectangle).Covered :=
  globalBox4521 globalRepelling2131

theorem globalCoverNode09032 : (⟨(235 / 512), (59 / 128), (593 / 512), (297 / 256)⟩ : Rectangle).Covered :=
  globalBox4522 globalRepelling2132

theorem globalCoverNode09033 : (⟨(235 / 512), (59 / 128), (37 / 32), (297 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (593 / 512) globalCoverNode09031 globalCoverNode09032

theorem globalCoverNode09034 : (⟨(117 / 256), (59 / 128), (37 / 32), (297 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (235 / 512) globalCoverNode09030 globalCoverNode09033

theorem globalCoverNode09035 : (⟨(117 / 256), (59 / 128), (297 / 256), (149 / 128)⟩ : Rectangle).Covered :=
  globalBox4523 globalRepelling2133

theorem globalCoverNode09036 : (⟨(117 / 256), (59 / 128), (37 / 32), (149 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (297 / 256) globalCoverNode09034 globalCoverNode09035

theorem globalCoverNode09037 : (⟨(29 / 64), (59 / 128), (37 / 32), (149 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (117 / 256) globalCoverNode09027 globalCoverNode09036

theorem globalCoverNode09038 : (⟨(29 / 64), (59 / 128), (149 / 128), (75 / 64)⟩ : Rectangle).Covered :=
  globalBox4524 globalRepelling2134

theorem globalCoverNode09039 : (⟨(29 / 64), (59 / 128), (37 / 32), (75 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (149 / 128) globalCoverNode09037 globalCoverNode09038

theorem globalCoverNode09040 : (⟨(59 / 128), (473 / 1024), (37 / 32), (1185 / 1024)⟩ : Rectangle).Covered :=
  globalBox4525 globalEscape2244

theorem globalCoverNode09041 : (⟨(59 / 128), (473 / 1024), (1185 / 1024), (593 / 512)⟩ : Rectangle).Covered :=
  globalBox4526 globalEscape2245

theorem globalCoverNode09042 : (⟨(59 / 128), (473 / 1024), (37 / 32), (593 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1185 / 1024) globalCoverNode09040 globalCoverNode09041

theorem globalCoverNode09043 : (⟨(473 / 1024), (237 / 512), (37 / 32), (593 / 512)⟩ : Rectangle).Covered :=
  globalBox4527 globalEscape2246

theorem globalCoverNode09044 : (⟨(59 / 128), (237 / 512), (37 / 32), (593 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (473 / 1024) globalCoverNode09042 globalCoverNode09043

theorem globalCoverNode09045 : (⟨(59 / 128), (237 / 512), (593 / 512), (297 / 256)⟩ : Rectangle).Covered :=
  globalBox4528 globalRepelling2135

theorem globalCoverNode09046 : (⟨(59 / 128), (237 / 512), (37 / 32), (297 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (593 / 512) globalCoverNode09044 globalCoverNode09045

theorem globalCoverNode09047 : (⟨(237 / 512), (119 / 256), (37 / 32), (593 / 512)⟩ : Rectangle).Covered :=
  globalBox4529 globalEscape2247

theorem globalCoverNode09048 : (⟨(237 / 512), (119 / 256), (593 / 512), (297 / 256)⟩ : Rectangle).Covered :=
  globalBox4530 globalEscape2248

theorem globalCoverNode09049 : (⟨(237 / 512), (119 / 256), (37 / 32), (297 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (593 / 512) globalCoverNode09047 globalCoverNode09048

theorem globalCoverNode09050 : (⟨(59 / 128), (119 / 256), (37 / 32), (297 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (237 / 512) globalCoverNode09046 globalCoverNode09049

theorem globalCoverNode09051 : (⟨(59 / 128), (237 / 512), (297 / 256), (595 / 512)⟩ : Rectangle).Covered :=
  globalBox4531 globalEscape2249

theorem globalCoverNode09052 : (⟨(59 / 128), (237 / 512), (595 / 512), (149 / 128)⟩ : Rectangle).Covered :=
  globalBox4532 globalEscape2250

theorem globalCoverNode09053 : (⟨(59 / 128), (237 / 512), (297 / 256), (149 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (595 / 512) globalCoverNode09051 globalCoverNode09052

theorem globalCoverNode09054 : (⟨(237 / 512), (119 / 256), (297 / 256), (595 / 512)⟩ : Rectangle).Covered :=
  globalBox4533 globalEscape2251

theorem globalCoverNode09055 : (⟨(237 / 512), (119 / 256), (595 / 512), (149 / 128)⟩ : Rectangle).Covered :=
  globalBox4534 globalEscape2252

theorem globalCoverNode09056 : (⟨(237 / 512), (119 / 256), (297 / 256), (149 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (595 / 512) globalCoverNode09054 globalCoverNode09055

theorem globalCoverNode09057 : (⟨(59 / 128), (119 / 256), (297 / 256), (149 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (237 / 512) globalCoverNode09053 globalCoverNode09056

theorem globalCoverNode09058 : (⟨(59 / 128), (119 / 256), (37 / 32), (149 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (297 / 256) globalCoverNode09050 globalCoverNode09057

theorem globalCoverNode09059 : (⟨(119 / 256), (239 / 512), (37 / 32), (593 / 512)⟩ : Rectangle).Covered :=
  globalBox4535 globalEscape2253

theorem globalCoverNode09060 : (⟨(119 / 256), (239 / 512), (593 / 512), (297 / 256)⟩ : Rectangle).Covered :=
  globalBox4536 globalEscape2254

theorem globalCoverNode09061 : (⟨(119 / 256), (239 / 512), (37 / 32), (297 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (593 / 512) globalCoverNode09059 globalCoverNode09060

theorem globalCoverNode09062 : (⟨(239 / 512), (15 / 32), (37 / 32), (593 / 512)⟩ : Rectangle).Covered :=
  globalBox4537 globalEscape2255

theorem globalCoverNode09063 : (⟨(239 / 512), (15 / 32), (593 / 512), (297 / 256)⟩ : Rectangle).Covered :=
  globalBox4538 globalEscape2256

theorem globalCoverNode09064 : (⟨(239 / 512), (15 / 32), (37 / 32), (297 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (593 / 512) globalCoverNode09062 globalCoverNode09063

theorem globalCoverNode09065 : (⟨(119 / 256), (15 / 32), (37 / 32), (297 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (239 / 512) globalCoverNode09061 globalCoverNode09064

theorem globalCoverNode09066 : (⟨(119 / 256), (239 / 512), (297 / 256), (595 / 512)⟩ : Rectangle).Covered :=
  globalBox4539 globalEscape2257

theorem globalCoverNode09067 : (⟨(119 / 256), (239 / 512), (595 / 512), (149 / 128)⟩ : Rectangle).Covered :=
  globalBox4540 globalEscape2258

theorem globalCoverNode09068 : (⟨(119 / 256), (239 / 512), (297 / 256), (149 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (595 / 512) globalCoverNode09066 globalCoverNode09067

theorem globalCoverNode09069 : (⟨(239 / 512), (15 / 32), (297 / 256), (149 / 128)⟩ : Rectangle).Covered :=
  globalBox4541 globalEscape2259

theorem globalCoverNode09070 : (⟨(119 / 256), (15 / 32), (297 / 256), (149 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (239 / 512) globalCoverNode09068 globalCoverNode09069

theorem globalCoverNode09071 : (⟨(119 / 256), (15 / 32), (37 / 32), (149 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (297 / 256) globalCoverNode09065 globalCoverNode09070

theorem globalCoverNode09072 : (⟨(59 / 128), (15 / 32), (37 / 32), (149 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (119 / 256) globalCoverNode09058 globalCoverNode09071

theorem globalCoverNode09073 : (⟨(59 / 128), (119 / 256), (149 / 128), (299 / 256)⟩ : Rectangle).Covered :=
  globalBox4542 globalRepelling2136

theorem globalCoverNode09074 : (⟨(59 / 128), (119 / 256), (299 / 256), (75 / 64)⟩ : Rectangle).Covered :=
  globalBox4543 globalEscape2260

theorem globalCoverNode09075 : (⟨(59 / 128), (119 / 256), (149 / 128), (75 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (299 / 256) globalCoverNode09073 globalCoverNode09074

theorem globalCoverNode09076 : (⟨(119 / 256), (239 / 512), (149 / 128), (299 / 256)⟩ : Rectangle).Covered :=
  globalBox4544 globalEscape2261

theorem globalCoverNode09077 : (⟨(239 / 512), (15 / 32), (149 / 128), (299 / 256)⟩ : Rectangle).Covered :=
  globalBox4545 globalEscape2262

theorem globalCoverNode09078 : (⟨(119 / 256), (15 / 32), (149 / 128), (299 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (239 / 512) globalCoverNode09076 globalCoverNode09077

theorem globalCoverNode09079 : (⟨(119 / 256), (15 / 32), (299 / 256), (75 / 64)⟩ : Rectangle).Covered :=
  globalBox4546 globalEscape2263

theorem globalCoverNode09080 : (⟨(119 / 256), (15 / 32), (149 / 128), (75 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (299 / 256) globalCoverNode09078 globalCoverNode09079

theorem globalCoverNode09081 : (⟨(59 / 128), (15 / 32), (149 / 128), (75 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (119 / 256) globalCoverNode09075 globalCoverNode09080

theorem globalCoverNode09082 : (⟨(59 / 128), (15 / 32), (37 / 32), (75 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (149 / 128) globalCoverNode09072 globalCoverNode09081

theorem globalCoverNode09083 : (⟨(29 / 64), (15 / 32), (37 / 32), (75 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (59 / 128) globalCoverNode09039 globalCoverNode09082

theorem globalCoverNode09084 : (⟨(29 / 64), (59 / 128), (75 / 64), (151 / 128)⟩ : Rectangle).Covered :=
  globalBox4547 globalRepelling2137

theorem globalCoverNode09085 : (⟨(29 / 64), (59 / 128), (151 / 128), (19 / 16)⟩ : Rectangle).Covered :=
  globalBox4548 globalRepelling2138

theorem globalCoverNode09086 : (⟨(29 / 64), (59 / 128), (75 / 64), (19 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (151 / 128) globalCoverNode09084 globalCoverNode09085

theorem globalCoverNode09087 : (⟨(59 / 128), (15 / 32), (75 / 64), (151 / 128)⟩ : Rectangle).Covered :=
  globalBox4549 globalRepelling2139

theorem globalCoverNode09088 : (⟨(59 / 128), (15 / 32), (151 / 128), (19 / 16)⟩ : Rectangle).Covered :=
  globalBox4550 globalRepelling2140

theorem globalCoverNode09089 : (⟨(59 / 128), (15 / 32), (75 / 64), (19 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (151 / 128) globalCoverNode09087 globalCoverNode09088

theorem globalCoverNode09090 : (⟨(29 / 64), (15 / 32), (75 / 64), (19 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (59 / 128) globalCoverNode09086 globalCoverNode09089

theorem globalCoverNode09091 : (⟨(29 / 64), (15 / 32), (37 / 32), (19 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (75 / 64) globalCoverNode09083 globalCoverNode09090

theorem globalCoverNode09092 : (⟨(7 / 16), (15 / 32), (37 / 32), (19 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (29 / 64) globalCoverNode09024 globalCoverNode09091

theorem globalCoverNode09093 : (⟨(7 / 16), (15 / 32), (9 / 8), (19 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (37 / 32) globalCoverNode09015 globalCoverNode09092

theorem globalCoverNode09094 : (⟨(15 / 32), (31 / 64), (9 / 8), (73 / 64)⟩ : Rectangle).Covered :=
  globalBox4551 globalRepelling2141

theorem globalCoverNode09095 : (⟨(15 / 32), (61 / 128), (73 / 64), (147 / 128)⟩ : Rectangle).Covered :=
  globalBox4552 globalRepelling2142

theorem globalCoverNode09096 : (⟨(15 / 32), (61 / 128), (147 / 128), (37 / 32)⟩ : Rectangle).Covered :=
  globalBox4553 globalRepelling2143

end Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalParameterCover
