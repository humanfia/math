import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalBoxBatch019
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalBoxBatch020
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalEscapeBatch010
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalRepellingBatch0137
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalRepellingBatch0138
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalRepellingBatch0139
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalRepellingBatch0140
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalRepellingBatch0141
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalRepellingBatch0142
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalRepellingBatch0143
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalRepellingBatch0144

open Submission.Obl.attachment_periodic_access_height

namespace Submission.Obl.characteristic_ray_cover_lower_half.GlobalParameterCover

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalCoverNode04911 : (⟨0, (1 / 4), -2, (-7 / 4)⟩ : Rectangle).Covered :=
  globalBox2456 globalEscape1289

theorem globalCoverNode04912 : (⟨0, (1 / 4), (-7 / 4), (-3 / 2)⟩ : Rectangle).Covered :=
  globalBox2457 globalEscape1290

theorem globalCoverNode04913 : (⟨0, (1 / 4), -2, (-3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-7 / 4) globalCoverNode04911 globalCoverNode04912

theorem globalCoverNode04914 : (⟨(1 / 4), (1 / 2), -2, (-7 / 4)⟩ : Rectangle).Covered :=
  globalBox2458 globalEscape1291

theorem globalCoverNode04915 : (⟨(1 / 4), (1 / 2), (-7 / 4), (-3 / 2)⟩ : Rectangle).Covered :=
  globalBox2459 globalRepelling1101

theorem globalCoverNode04916 : (⟨(1 / 4), (1 / 2), -2, (-3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-7 / 4) globalCoverNode04914 globalCoverNode04915

theorem globalCoverNode04917 : (⟨0, (1 / 2), -2, (-3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1 / 4) globalCoverNode04913 globalCoverNode04916

theorem globalCoverNode04918 : (⟨0, (1 / 4), (-3 / 2), (-5 / 4)⟩ : Rectangle).Covered :=
  globalBox2460 globalRepelling1102

theorem globalCoverNode04919 : (⟨0, (1 / 4), (-5 / 4), -1⟩ : Rectangle).Covered :=
  globalBox2461 globalRepelling1103

theorem globalCoverNode04920 : (⟨0, (1 / 4), (-3 / 2), -1⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-5 / 4) globalCoverNode04918 globalCoverNode04919

theorem globalCoverNode04921 : (⟨(1 / 4), (1 / 2), (-3 / 2), (-5 / 4)⟩ : Rectangle).Covered :=
  globalBox2462 globalRepelling1104

theorem globalCoverNode04922 : (⟨(1 / 4), (1 / 2), (-5 / 4), -1⟩ : Rectangle).Covered :=
  globalBox2463 globalRepelling1105

theorem globalCoverNode04923 : (⟨(1 / 4), (1 / 2), (-3 / 2), -1⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-5 / 4) globalCoverNode04921 globalCoverNode04922

theorem globalCoverNode04924 : (⟨0, (1 / 2), (-3 / 2), -1⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1 / 4) globalCoverNode04920 globalCoverNode04923

theorem globalCoverNode04925 : (⟨0, (1 / 2), -2, -1⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-3 / 2) globalCoverNode04917 globalCoverNode04924

theorem globalCoverNode04926 : (⟨(1 / 2), (3 / 4), -2, (-7 / 4)⟩ : Rectangle).Covered :=
  globalBox2464 globalRepelling1106

theorem globalCoverNode04927 : (⟨(1 / 2), (3 / 4), (-7 / 4), (-3 / 2)⟩ : Rectangle).Covered :=
  globalBox2465 globalRepelling1107

theorem globalCoverNode04928 : (⟨(1 / 2), (3 / 4), -2, (-3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-7 / 4) globalCoverNode04926 globalCoverNode04927

theorem globalCoverNode04929 : (⟨(3 / 4), (7 / 8), -2, (-15 / 8)⟩ : Rectangle).Covered :=
  globalBox2466

theorem globalCoverNode04930 : (⟨(3 / 4), (7 / 8), (-15 / 8), (-7 / 4)⟩ : Rectangle).Covered :=
  globalBox2467 globalRepelling1108

theorem globalCoverNode04931 : (⟨(3 / 4), (7 / 8), -2, (-7 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-15 / 8) globalCoverNode04929 globalCoverNode04930

theorem globalCoverNode04932 : (⟨(7 / 8), 1, -2, (-15 / 8)⟩ : Rectangle).Covered :=
  globalBox2468

theorem globalCoverNode04933 : (⟨(7 / 8), (15 / 16), (-15 / 8), (-29 / 16)⟩ : Rectangle).Covered :=
  globalBox2469

theorem globalCoverNode04934 : (⟨(7 / 8), (29 / 32), (-29 / 16), (-7 / 4)⟩ : Rectangle).Covered :=
  globalBox2470 globalEscape1292

theorem globalCoverNode04935 : (⟨(29 / 32), (15 / 16), (-29 / 16), (-7 / 4)⟩ : Rectangle).Covered :=
  globalBox2471 globalEscape1293

theorem globalCoverNode04936 : (⟨(7 / 8), (15 / 16), (-29 / 16), (-7 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (29 / 32) globalCoverNode04934 globalCoverNode04935

theorem globalCoverNode04937 : (⟨(7 / 8), (15 / 16), (-15 / 8), (-7 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-29 / 16) globalCoverNode04933 globalCoverNode04936

theorem globalCoverNode04938 : (⟨(15 / 16), 1, (-15 / 8), (-29 / 16)⟩ : Rectangle).Covered :=
  globalBox2472

theorem globalCoverNode04939 : (⟨(15 / 16), (31 / 32), (-29 / 16), (-57 / 32)⟩ : Rectangle).Covered :=
  globalBox2473

theorem globalCoverNode04940 : (⟨(15 / 16), (61 / 64), (-57 / 32), (-7 / 4)⟩ : Rectangle).Covered :=
  globalBox2474 globalEscape1294

theorem globalCoverNode04941 : (⟨(61 / 64), (31 / 32), (-57 / 32), (-7 / 4)⟩ : Rectangle).Covered :=
  globalBox2475 globalEscape1295

theorem globalCoverNode04942 : (⟨(15 / 16), (31 / 32), (-57 / 32), (-7 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (61 / 64) globalCoverNode04940 globalCoverNode04941

theorem globalCoverNode04943 : (⟨(15 / 16), (31 / 32), (-29 / 16), (-7 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-57 / 32) globalCoverNode04939 globalCoverNode04942

theorem globalCoverNode04944 : (⟨(31 / 32), 1, (-29 / 16), (-7 / 4)⟩ : Rectangle).Covered :=
  globalBox2476

theorem globalCoverNode04945 : (⟨(15 / 16), 1, (-29 / 16), (-7 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (31 / 32) globalCoverNode04943 globalCoverNode04944

theorem globalCoverNode04946 : (⟨(15 / 16), 1, (-15 / 8), (-7 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-29 / 16) globalCoverNode04938 globalCoverNode04945

theorem globalCoverNode04947 : (⟨(7 / 8), 1, (-15 / 8), (-7 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (15 / 16) globalCoverNode04937 globalCoverNode04946

theorem globalCoverNode04948 : (⟨(7 / 8), 1, -2, (-7 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-15 / 8) globalCoverNode04932 globalCoverNode04947

theorem globalCoverNode04949 : (⟨(3 / 4), 1, -2, (-7 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (7 / 8) globalCoverNode04931 globalCoverNode04948

theorem globalCoverNode04950 : (⟨(3 / 4), (7 / 8), (-7 / 4), (-13 / 8)⟩ : Rectangle).Covered :=
  globalBox2477 globalRepelling1109

theorem globalCoverNode04951 : (⟨(3 / 4), (7 / 8), (-13 / 8), (-3 / 2)⟩ : Rectangle).Covered :=
  globalBox2478 globalRepelling1110

theorem globalCoverNode04952 : (⟨(3 / 4), (7 / 8), (-7 / 4), (-3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-13 / 8) globalCoverNode04950 globalCoverNode04951

theorem globalCoverNode04953 : (⟨(7 / 8), (29 / 32), (-7 / 4), (-55 / 32)⟩ : Rectangle).Covered :=
  globalBox2479 globalEscape1296

theorem globalCoverNode04954 : (⟨(7 / 8), (29 / 32), (-55 / 32), (-27 / 16)⟩ : Rectangle).Covered :=
  globalBox2480 globalEscape1297

theorem globalCoverNode04955 : (⟨(7 / 8), (29 / 32), (-7 / 4), (-27 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-55 / 32) globalCoverNode04953 globalCoverNode04954

theorem globalCoverNode04956 : (⟨(29 / 32), (59 / 64), (-7 / 4), (-55 / 32)⟩ : Rectangle).Covered :=
  globalBox2481 globalEscape1298

theorem globalCoverNode04957 : (⟨(59 / 64), (15 / 16), (-7 / 4), (-55 / 32)⟩ : Rectangle).Covered :=
  globalBox2482 globalEscape1299

theorem globalCoverNode04958 : (⟨(29 / 32), (15 / 16), (-7 / 4), (-55 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (59 / 64) globalCoverNode04956 globalCoverNode04957

theorem globalCoverNode04959 : (⟨(29 / 32), (59 / 64), (-55 / 32), (-109 / 64)⟩ : Rectangle).Covered :=
  globalBox2483 globalEscape1300

theorem globalCoverNode04960 : (⟨(29 / 32), (59 / 64), (-109 / 64), (-27 / 16)⟩ : Rectangle).Covered :=
  globalBox2484 globalEscape1301

theorem globalCoverNode04961 : (⟨(29 / 32), (59 / 64), (-55 / 32), (-27 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-109 / 64) globalCoverNode04959 globalCoverNode04960

theorem globalCoverNode04962 : (⟨(59 / 64), (15 / 16), (-55 / 32), (-109 / 64)⟩ : Rectangle).Covered :=
  globalBox2485 globalEscape1302

theorem globalCoverNode04963 : (⟨(59 / 64), (15 / 16), (-109 / 64), (-27 / 16)⟩ : Rectangle).Covered :=
  globalBox2486 globalEscape1303

theorem globalCoverNode04964 : (⟨(59 / 64), (15 / 16), (-55 / 32), (-27 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-109 / 64) globalCoverNode04962 globalCoverNode04963

theorem globalCoverNode04965 : (⟨(29 / 32), (15 / 16), (-55 / 32), (-27 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (59 / 64) globalCoverNode04961 globalCoverNode04964

theorem globalCoverNode04966 : (⟨(29 / 32), (15 / 16), (-7 / 4), (-27 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-55 / 32) globalCoverNode04958 globalCoverNode04965

theorem globalCoverNode04967 : (⟨(7 / 8), (15 / 16), (-7 / 4), (-27 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (29 / 32) globalCoverNode04955 globalCoverNode04966

theorem globalCoverNode04968 : (⟨(7 / 8), (29 / 32), (-27 / 16), (-53 / 32)⟩ : Rectangle).Covered :=
  globalBox2487 globalRepelling1111

theorem globalCoverNode04969 : (⟨(7 / 8), (29 / 32), (-53 / 32), (-13 / 8)⟩ : Rectangle).Covered :=
  globalBox2488 globalRepelling1112

theorem globalCoverNode04970 : (⟨(7 / 8), (29 / 32), (-27 / 16), (-13 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-53 / 32) globalCoverNode04968 globalCoverNode04969

theorem globalCoverNode04971 : (⟨(29 / 32), (59 / 64), (-27 / 16), (-107 / 64)⟩ : Rectangle).Covered :=
  globalBox2489 globalEscape1304

theorem globalCoverNode04972 : (⟨(29 / 32), (59 / 64), (-107 / 64), (-53 / 32)⟩ : Rectangle).Covered :=
  globalBox2490 globalRepelling1113

theorem globalCoverNode04973 : (⟨(29 / 32), (59 / 64), (-27 / 16), (-53 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-107 / 64) globalCoverNode04971 globalCoverNode04972

theorem globalCoverNode04974 : (⟨(59 / 64), (15 / 16), (-27 / 16), (-107 / 64)⟩ : Rectangle).Covered :=
  globalBox2491 globalRepelling1114

theorem globalCoverNode04975 : (⟨(59 / 64), (15 / 16), (-107 / 64), (-53 / 32)⟩ : Rectangle).Covered :=
  globalBox2492 globalRepelling1115

theorem globalCoverNode04976 : (⟨(59 / 64), (15 / 16), (-27 / 16), (-53 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-107 / 64) globalCoverNode04974 globalCoverNode04975

theorem globalCoverNode04977 : (⟨(29 / 32), (15 / 16), (-27 / 16), (-53 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (59 / 64) globalCoverNode04973 globalCoverNode04976

theorem globalCoverNode04978 : (⟨(29 / 32), (15 / 16), (-53 / 32), (-13 / 8)⟩ : Rectangle).Covered :=
  globalBox2493 globalRepelling1116

theorem globalCoverNode04979 : (⟨(29 / 32), (15 / 16), (-27 / 16), (-13 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-53 / 32) globalCoverNode04977 globalCoverNode04978

theorem globalCoverNode04980 : (⟨(7 / 8), (15 / 16), (-27 / 16), (-13 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (29 / 32) globalCoverNode04970 globalCoverNode04979

theorem globalCoverNode04981 : (⟨(7 / 8), (15 / 16), (-7 / 4), (-13 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-27 / 16) globalCoverNode04967 globalCoverNode04980

theorem globalCoverNode04982 : (⟨(15 / 16), (61 / 64), (-7 / 4), (-111 / 64)⟩ : Rectangle).Covered :=
  globalBox2494 globalEscape1305

theorem globalCoverNode04983 : (⟨(15 / 16), (61 / 64), (-111 / 64), (-55 / 32)⟩ : Rectangle).Covered :=
  globalBox2495 globalEscape1306

theorem globalCoverNode04984 : (⟨(15 / 16), (61 / 64), (-7 / 4), (-55 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-111 / 64) globalCoverNode04982 globalCoverNode04983

theorem globalCoverNode04985 : (⟨(61 / 64), (31 / 32), (-7 / 4), (-111 / 64)⟩ : Rectangle).Covered :=
  globalBox2496 globalEscape1307

theorem globalCoverNode04986 : (⟨(61 / 64), (123 / 128), (-111 / 64), (-55 / 32)⟩ : Rectangle).Covered :=
  globalBox2497 globalEscape1308

theorem globalCoverNode04987 : (⟨(123 / 128), (31 / 32), (-111 / 64), (-55 / 32)⟩ : Rectangle).Covered :=
  globalBox2498 globalEscape1309

theorem globalCoverNode04988 : (⟨(61 / 64), (31 / 32), (-111 / 64), (-55 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (123 / 128) globalCoverNode04986 globalCoverNode04987

theorem globalCoverNode04989 : (⟨(61 / 64), (31 / 32), (-7 / 4), (-55 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-111 / 64) globalCoverNode04985 globalCoverNode04988

theorem globalCoverNode04990 : (⟨(15 / 16), (31 / 32), (-7 / 4), (-55 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (61 / 64) globalCoverNode04984 globalCoverNode04989

theorem globalCoverNode04991 : (⟨(15 / 16), (61 / 64), (-55 / 32), (-109 / 64)⟩ : Rectangle).Covered :=
  globalBox2499 globalEscape1310

theorem globalCoverNode04992 : (⟨(15 / 16), (121 / 128), (-109 / 64), (-27 / 16)⟩ : Rectangle).Covered :=
  globalBox2500 globalEscape1311

theorem globalCoverNode04993 : (⟨(121 / 128), (61 / 64), (-109 / 64), (-217 / 128)⟩ : Rectangle).Covered :=
  globalBox2501 globalEscape1312

theorem globalCoverNode04994 : (⟨(121 / 128), (61 / 64), (-217 / 128), (-27 / 16)⟩ : Rectangle).Covered :=
  globalBox2502 globalEscape1313

theorem globalCoverNode04995 : (⟨(121 / 128), (61 / 64), (-109 / 64), (-27 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-217 / 128) globalCoverNode04993 globalCoverNode04994

theorem globalCoverNode04996 : (⟨(15 / 16), (61 / 64), (-109 / 64), (-27 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (121 / 128) globalCoverNode04992 globalCoverNode04995

theorem globalCoverNode04997 : (⟨(15 / 16), (61 / 64), (-55 / 32), (-27 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-109 / 64) globalCoverNode04991 globalCoverNode04996

theorem globalCoverNode04998 : (⟨(61 / 64), (123 / 128), (-55 / 32), (-219 / 128)⟩ : Rectangle).Covered :=
  globalBox2503 globalEscape1314

theorem globalCoverNode04999 : (⟨(61 / 64), (123 / 128), (-219 / 128), (-109 / 64)⟩ : Rectangle).Covered :=
  globalBox2504 globalEscape1315

theorem globalCoverNode05000 : (⟨(61 / 64), (123 / 128), (-55 / 32), (-109 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-219 / 128) globalCoverNode04998 globalCoverNode04999

theorem globalCoverNode05001 : (⟨(123 / 128), (31 / 32), (-55 / 32), (-219 / 128)⟩ : Rectangle).Covered :=
  globalBox2505 globalEscape1316

theorem globalCoverNode05002 : (⟨(123 / 128), (247 / 256), (-219 / 128), (-109 / 64)⟩ : Rectangle).Covered :=
  globalBox2506 globalEscape1317

theorem globalCoverNode05003 : (⟨(247 / 256), (31 / 32), (-219 / 128), (-109 / 64)⟩ : Rectangle).Covered :=
  globalBox2507 globalEscape1318

theorem globalCoverNode05004 : (⟨(123 / 128), (31 / 32), (-219 / 128), (-109 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (247 / 256) globalCoverNode05002 globalCoverNode05003

theorem globalCoverNode05005 : (⟨(123 / 128), (31 / 32), (-55 / 32), (-109 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-219 / 128) globalCoverNode05001 globalCoverNode05004

theorem globalCoverNode05006 : (⟨(61 / 64), (31 / 32), (-55 / 32), (-109 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (123 / 128) globalCoverNode05000 globalCoverNode05005

theorem globalCoverNode05007 : (⟨(61 / 64), (123 / 128), (-109 / 64), (-217 / 128)⟩ : Rectangle).Covered :=
  globalBox2508 globalEscape1319

theorem globalCoverNode05008 : (⟨(61 / 64), (245 / 256), (-217 / 128), (-27 / 16)⟩ : Rectangle).Covered :=
  globalBox2509 globalEscape1320

theorem globalCoverNode05009 : (⟨(245 / 256), (123 / 128), (-217 / 128), (-27 / 16)⟩ : Rectangle).Covered :=
  globalBox2510 globalEscape1321

theorem globalCoverNode05010 : (⟨(61 / 64), (123 / 128), (-217 / 128), (-27 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (245 / 256) globalCoverNode05008 globalCoverNode05009

theorem globalCoverNode05011 : (⟨(61 / 64), (123 / 128), (-109 / 64), (-27 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-217 / 128) globalCoverNode05007 globalCoverNode05010

theorem globalCoverNode05012 : (⟨(123 / 128), (247 / 256), (-109 / 64), (-217 / 128)⟩ : Rectangle).Covered :=
  globalBox2511 globalEscape1322

theorem globalCoverNode05013 : (⟨(247 / 256), (31 / 32), (-109 / 64), (-435 / 256)⟩ : Rectangle).Covered :=
  globalBox2512 globalEscape1323

theorem globalCoverNode05014 : (⟨(247 / 256), (31 / 32), (-435 / 256), (-217 / 128)⟩ : Rectangle).Covered :=
  globalBox2513 globalEscape1324

theorem globalCoverNode05015 : (⟨(247 / 256), (31 / 32), (-109 / 64), (-217 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-435 / 256) globalCoverNode05013 globalCoverNode05014

theorem globalCoverNode05016 : (⟨(123 / 128), (31 / 32), (-109 / 64), (-217 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (247 / 256) globalCoverNode05012 globalCoverNode05015

theorem globalCoverNode05017 : (⟨(123 / 128), (247 / 256), (-217 / 128), (-433 / 256)⟩ : Rectangle).Covered :=
  globalBox2514 globalEscape1325

theorem globalCoverNode05018 : (⟨(123 / 128), (247 / 256), (-433 / 256), (-27 / 16)⟩ : Rectangle).Covered :=
  globalBox2515 globalEscape1326

theorem globalCoverNode05019 : (⟨(123 / 128), (247 / 256), (-217 / 128), (-27 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-433 / 256) globalCoverNode05017 globalCoverNode05018

theorem globalCoverNode05020 : (⟨(247 / 256), (495 / 512), (-217 / 128), (-433 / 256)⟩ : Rectangle).Covered :=
  globalBox2516 globalEscape1327

theorem globalCoverNode05021 : (⟨(495 / 512), (31 / 32), (-217 / 128), (-867 / 512)⟩ : Rectangle).Covered :=
  globalBox2517 globalEscape1328

theorem globalCoverNode05022 : (⟨(495 / 512), (31 / 32), (-867 / 512), (-433 / 256)⟩ : Rectangle).Covered :=
  globalBox2518 globalEscape1329

theorem globalCoverNode05023 : (⟨(495 / 512), (31 / 32), (-217 / 128), (-433 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-867 / 512) globalCoverNode05021 globalCoverNode05022

theorem globalCoverNode05024 : (⟨(247 / 256), (31 / 32), (-217 / 128), (-433 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (495 / 512) globalCoverNode05020 globalCoverNode05023

theorem globalCoverNode05025 : (⟨(247 / 256), (495 / 512), (-433 / 256), (-865 / 512)⟩ : Rectangle).Covered :=
  globalBox2519 globalEscape1330

theorem globalCoverNode05026 : (⟨(247 / 256), (495 / 512), (-865 / 512), (-27 / 16)⟩ : Rectangle).Covered :=
  globalBox2520 globalEscape1331

theorem globalCoverNode05027 : (⟨(247 / 256), (495 / 512), (-433 / 256), (-27 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-865 / 512) globalCoverNode05025 globalCoverNode05026

theorem globalCoverNode05028 : (⟨(495 / 512), (31 / 32), (-433 / 256), (-865 / 512)⟩ : Rectangle).Covered :=
  globalBox2521 globalEscape1332

theorem globalCoverNode05029 : (⟨(495 / 512), (991 / 1024), (-865 / 512), (-27 / 16)⟩ : Rectangle).Covered :=
  globalBox2522 globalEscape1333

theorem globalCoverNode05030 : (⟨(991 / 1024), (31 / 32), (-865 / 512), (-1729 / 1024)⟩ : Rectangle).Covered :=
  globalBox2523 globalEscape1334

theorem globalCoverNode05031 : (⟨(991 / 1024), (31 / 32), (-1729 / 1024), (-27 / 16)⟩ : Rectangle).Covered :=
  globalBox2524 globalEscape1335

theorem globalCoverNode05032 : (⟨(991 / 1024), (31 / 32), (-865 / 512), (-27 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1729 / 1024) globalCoverNode05030 globalCoverNode05031

theorem globalCoverNode05033 : (⟨(495 / 512), (31 / 32), (-865 / 512), (-27 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (991 / 1024) globalCoverNode05029 globalCoverNode05032

theorem globalCoverNode05034 : (⟨(495 / 512), (31 / 32), (-433 / 256), (-27 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-865 / 512) globalCoverNode05028 globalCoverNode05033

theorem globalCoverNode05035 : (⟨(247 / 256), (31 / 32), (-433 / 256), (-27 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (495 / 512) globalCoverNode05027 globalCoverNode05034

theorem globalCoverNode05036 : (⟨(247 / 256), (31 / 32), (-217 / 128), (-27 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-433 / 256) globalCoverNode05024 globalCoverNode05035

theorem globalCoverNode05037 : (⟨(123 / 128), (31 / 32), (-217 / 128), (-27 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (247 / 256) globalCoverNode05019 globalCoverNode05036

theorem globalCoverNode05038 : (⟨(123 / 128), (31 / 32), (-109 / 64), (-27 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-217 / 128) globalCoverNode05016 globalCoverNode05037

theorem globalCoverNode05039 : (⟨(61 / 64), (31 / 32), (-109 / 64), (-27 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (123 / 128) globalCoverNode05011 globalCoverNode05038

theorem globalCoverNode05040 : (⟨(61 / 64), (31 / 32), (-55 / 32), (-27 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-109 / 64) globalCoverNode05006 globalCoverNode05039

theorem globalCoverNode05041 : (⟨(15 / 16), (31 / 32), (-55 / 32), (-27 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (61 / 64) globalCoverNode04997 globalCoverNode05040

theorem globalCoverNode05042 : (⟨(15 / 16), (31 / 32), (-7 / 4), (-27 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-55 / 32) globalCoverNode04990 globalCoverNode05041

theorem globalCoverNode05043 : (⟨(31 / 32), (63 / 64), (-7 / 4), (-111 / 64)⟩ : Rectangle).Covered :=
  globalBox2525 globalRepelling1117

theorem globalCoverNode05044 : (⟨(31 / 32), (63 / 64), (-111 / 64), (-55 / 32)⟩ : Rectangle).Covered :=
  globalBox2526 globalRepelling1118

theorem globalCoverNode05045 : (⟨(31 / 32), (63 / 64), (-7 / 4), (-55 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-111 / 64) globalCoverNode05043 globalCoverNode05044

theorem globalCoverNode05046 : (⟨(63 / 64), (127 / 128), (-7 / 4), (-223 / 128)⟩ : Rectangle).Covered :=
  globalBox2527

theorem globalCoverNode05047 : (⟨(63 / 64), (127 / 128), (-223 / 128), (-111 / 64)⟩ : Rectangle).Covered :=
  globalBox2528 globalRepelling1119

theorem globalCoverNode05048 : (⟨(63 / 64), (127 / 128), (-7 / 4), (-111 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-223 / 128) globalCoverNode05046 globalCoverNode05047

theorem globalCoverNode05049 : (⟨(127 / 128), 1, (-7 / 4), (-223 / 128)⟩ : Rectangle).Covered :=
  globalBox2529

theorem globalCoverNode05050 : (⟨(127 / 128), 1, (-223 / 128), (-111 / 64)⟩ : Rectangle).Covered :=
  globalBox2530 globalRepelling1120

theorem globalCoverNode05051 : (⟨(127 / 128), 1, (-7 / 4), (-111 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-223 / 128) globalCoverNode05049 globalCoverNode05050

theorem globalCoverNode05052 : (⟨(63 / 64), 1, (-7 / 4), (-111 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (127 / 128) globalCoverNode05048 globalCoverNode05051

theorem globalCoverNode05053 : (⟨(63 / 64), (127 / 128), (-111 / 64), (-221 / 128)⟩ : Rectangle).Covered :=
  globalBox2531 globalRepelling1121

theorem globalCoverNode05054 : (⟨(63 / 64), (127 / 128), (-221 / 128), (-55 / 32)⟩ : Rectangle).Covered :=
  globalBox2532 globalRepelling1122

theorem globalCoverNode05055 : (⟨(63 / 64), (127 / 128), (-111 / 64), (-55 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-221 / 128) globalCoverNode05053 globalCoverNode05054

theorem globalCoverNode05056 : (⟨(127 / 128), (255 / 256), (-111 / 64), (-443 / 256)⟩ : Rectangle).Covered :=
  globalBox2533 globalRepelling1123

theorem globalCoverNode05057 : (⟨(127 / 128), (255 / 256), (-443 / 256), (-221 / 128)⟩ : Rectangle).Covered :=
  globalBox2534 globalRepelling1124

theorem globalCoverNode05058 : (⟨(127 / 128), (255 / 256), (-111 / 64), (-221 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-443 / 256) globalCoverNode05056 globalCoverNode05057

theorem globalCoverNode05059 : (⟨(255 / 256), (511 / 512), (-111 / 64), (-887 / 512)⟩ : Rectangle).Covered :=
  globalBox2535 globalRepelling1125

theorem globalCoverNode05060 : (⟨(255 / 256), (511 / 512), (-887 / 512), (-443 / 256)⟩ : Rectangle).Covered :=
  globalBox2536 globalRepelling1126

theorem globalCoverNode05061 : (⟨(255 / 256), (511 / 512), (-111 / 64), (-443 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-887 / 512) globalCoverNode05059 globalCoverNode05060

theorem globalCoverNode05062 : (⟨(511 / 512), 1, (-111 / 64), (-887 / 512)⟩ : Rectangle).Covered :=
  globalBox2537 globalRepelling1127

theorem globalCoverNode05063 : (⟨(511 / 512), (1023 / 1024), (-887 / 512), (-1773 / 1024)⟩ : Rectangle).Covered :=
  globalBox2538 globalRepelling1128

theorem globalCoverNode05064 : (⟨(511 / 512), (1023 / 1024), (-1773 / 1024), (-443 / 256)⟩ : Rectangle).Covered :=
  globalBox2539 globalRepelling1129

theorem globalCoverNode05065 : (⟨(511 / 512), (1023 / 1024), (-887 / 512), (-443 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1773 / 1024) globalCoverNode05063 globalCoverNode05064

theorem globalCoverNode05066 : (⟨(1023 / 1024), 1, (-887 / 512), (-1773 / 1024)⟩ : Rectangle).Covered :=
  globalBox2540 globalRepelling1130

theorem globalCoverNode05067 : (⟨(1023 / 1024), 1, (-1773 / 1024), (-443 / 256)⟩ : Rectangle).Covered :=
  globalBox2541 globalRepelling1131

theorem globalCoverNode05068 : (⟨(1023 / 1024), 1, (-887 / 512), (-443 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1773 / 1024) globalCoverNode05066 globalCoverNode05067

theorem globalCoverNode05069 : (⟨(511 / 512), 1, (-887 / 512), (-443 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1023 / 1024) globalCoverNode05065 globalCoverNode05068

theorem globalCoverNode05070 : (⟨(511 / 512), 1, (-111 / 64), (-443 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-887 / 512) globalCoverNode05062 globalCoverNode05069

theorem globalCoverNode05071 : (⟨(255 / 256), 1, (-111 / 64), (-443 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (511 / 512) globalCoverNode05061 globalCoverNode05070

theorem globalCoverNode05072 : (⟨(255 / 256), (1021 / 1024), (-443 / 256), (-1771 / 1024)⟩ : Rectangle).Covered :=
  globalBox2542 globalRepelling1132

theorem globalCoverNode05073 : (⟨(255 / 256), (1021 / 1024), (-1771 / 1024), (-885 / 512)⟩ : Rectangle).Covered :=
  globalBox2543 globalRepelling1133

theorem globalCoverNode05074 : (⟨(255 / 256), (1021 / 1024), (-443 / 256), (-885 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1771 / 1024) globalCoverNode05072 globalCoverNode05073

theorem globalCoverNode05075 : (⟨(1021 / 1024), (511 / 512), (-443 / 256), (-1771 / 1024)⟩ : Rectangle).Covered :=
  globalBox2544 globalRepelling1134

theorem globalCoverNode05076 : (⟨(1021 / 1024), (2043 / 2048), (-1771 / 1024), (-3541 / 2048)⟩ : Rectangle).Covered :=
  globalBox2545 globalRepelling1135

theorem globalCoverNode05077 : (⟨(1021 / 1024), (2043 / 2048), (-3541 / 2048), (-885 / 512)⟩ : Rectangle).Covered :=
  globalBox2546 globalRepelling1136

theorem globalCoverNode05078 : (⟨(1021 / 1024), (2043 / 2048), (-1771 / 1024), (-885 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-3541 / 2048) globalCoverNode05076 globalCoverNode05077

theorem globalCoverNode05079 : (⟨(2043 / 2048), (511 / 512), (-1771 / 1024), (-3541 / 2048)⟩ : Rectangle).Covered :=
  globalBox2547 globalRepelling1137

theorem globalCoverNode05080 : (⟨(2043 / 2048), (511 / 512), (-3541 / 2048), (-885 / 512)⟩ : Rectangle).Covered :=
  globalBox2548 globalRepelling1138

theorem globalCoverNode05081 : (⟨(2043 / 2048), (511 / 512), (-1771 / 1024), (-885 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-3541 / 2048) globalCoverNode05079 globalCoverNode05080

theorem globalCoverNode05082 : (⟨(1021 / 1024), (511 / 512), (-1771 / 1024), (-885 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (2043 / 2048) globalCoverNode05078 globalCoverNode05081

theorem globalCoverNode05083 : (⟨(1021 / 1024), (511 / 512), (-443 / 256), (-885 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1771 / 1024) globalCoverNode05075 globalCoverNode05082

theorem globalCoverNode05084 : (⟨(255 / 256), (511 / 512), (-443 / 256), (-885 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1021 / 1024) globalCoverNode05074 globalCoverNode05083

theorem globalCoverNode05085 : (⟨(255 / 256), (1021 / 1024), (-885 / 512), (-1769 / 1024)⟩ : Rectangle).Covered :=
  globalBox2549 globalRepelling1139

theorem globalCoverNode05086 : (⟨(255 / 256), (1021 / 1024), (-1769 / 1024), (-221 / 128)⟩ : Rectangle).Covered :=
  globalBox2550 globalRepelling1140

theorem globalCoverNode05087 : (⟨(255 / 256), (1021 / 1024), (-885 / 512), (-221 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1769 / 1024) globalCoverNode05085 globalCoverNode05086

theorem globalCoverNode05088 : (⟨(1021 / 1024), (511 / 512), (-885 / 512), (-1769 / 1024)⟩ : Rectangle).Covered :=
  globalBox2551 globalRepelling1141

theorem globalCoverNode05089 : (⟨(1021 / 1024), (511 / 512), (-1769 / 1024), (-221 / 128)⟩ : Rectangle).Covered :=
  globalBox2552 globalRepelling1142

theorem globalCoverNode05090 : (⟨(1021 / 1024), (511 / 512), (-885 / 512), (-221 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1769 / 1024) globalCoverNode05088 globalCoverNode05089

theorem globalCoverNode05091 : (⟨(255 / 256), (511 / 512), (-885 / 512), (-221 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1021 / 1024) globalCoverNode05087 globalCoverNode05090

theorem globalCoverNode05092 : (⟨(255 / 256), (511 / 512), (-443 / 256), (-221 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-885 / 512) globalCoverNode05084 globalCoverNode05091

theorem globalCoverNode05093 : (⟨(511 / 512), (2045 / 2048), (-443 / 256), (-3543 / 2048)⟩ : Rectangle).Covered :=
  globalBox2553 globalRepelling1143

theorem globalCoverNode05094 : (⟨(511 / 512), (4089 / 4096), (-3543 / 2048), (-7085 / 4096)⟩ : Rectangle).Covered :=
  globalBox2554 globalRepelling1144

theorem globalCoverNode05095 : (⟨(511 / 512), (4089 / 4096), (-7085 / 4096), (-1771 / 1024)⟩ : Rectangle).Covered :=
  globalBox2555 globalRepelling1145

theorem globalCoverNode05096 : (⟨(511 / 512), (4089 / 4096), (-3543 / 2048), (-1771 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-7085 / 4096) globalCoverNode05094 globalCoverNode05095

theorem globalCoverNode05097 : (⟨(4089 / 4096), (2045 / 2048), (-3543 / 2048), (-7085 / 4096)⟩ : Rectangle).Covered :=
  globalBox2556 globalRepelling1146

theorem globalCoverNode05098 : (⟨(4089 / 4096), (2045 / 2048), (-7085 / 4096), (-1771 / 1024)⟩ : Rectangle).Covered :=
  globalBox2557 globalRepelling1147

theorem globalCoverNode05099 : (⟨(4089 / 4096), (2045 / 2048), (-3543 / 2048), (-1771 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-7085 / 4096) globalCoverNode05097 globalCoverNode05098

theorem globalCoverNode05100 : (⟨(511 / 512), (2045 / 2048), (-3543 / 2048), (-1771 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (4089 / 4096) globalCoverNode05096 globalCoverNode05099

theorem globalCoverNode05101 : (⟨(511 / 512), (2045 / 2048), (-443 / 256), (-1771 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-3543 / 2048) globalCoverNode05093 globalCoverNode05100

theorem globalCoverNode05102 : (⟨(2045 / 2048), (1023 / 1024), (-443 / 256), (-3543 / 2048)⟩ : Rectangle).Covered :=
  globalBox2558 globalRepelling1148

theorem globalCoverNode05103 : (⟨(2045 / 2048), (4091 / 4096), (-3543 / 2048), (-7085 / 4096)⟩ : Rectangle).Covered :=
  globalBox2559 globalRepelling1149

theorem globalCoverNode05104 : (⟨(2045 / 2048), (4091 / 4096), (-7085 / 4096), (-1771 / 1024)⟩ : Rectangle).Covered :=
  globalBox2560 globalRepelling1150

theorem globalCoverNode05105 : (⟨(2045 / 2048), (4091 / 4096), (-3543 / 2048), (-1771 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-7085 / 4096) globalCoverNode05103 globalCoverNode05104

theorem globalCoverNode05106 : (⟨(4091 / 4096), (1023 / 1024), (-3543 / 2048), (-7085 / 4096)⟩ : Rectangle).Covered :=
  globalBox2561 globalRepelling1151

theorem globalCoverNode05107 : (⟨(4091 / 4096), (1023 / 1024), (-7085 / 4096), (-1771 / 1024)⟩ : Rectangle).Covered :=
  globalBox2562 globalRepelling1152

theorem globalCoverNode05108 : (⟨(4091 / 4096), (1023 / 1024), (-3543 / 2048), (-1771 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-7085 / 4096) globalCoverNode05106 globalCoverNode05107

theorem globalCoverNode05109 : (⟨(2045 / 2048), (1023 / 1024), (-3543 / 2048), (-1771 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (4091 / 4096) globalCoverNode05105 globalCoverNode05108

theorem globalCoverNode05110 : (⟨(2045 / 2048), (1023 / 1024), (-443 / 256), (-1771 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-3543 / 2048) globalCoverNode05102 globalCoverNode05109

theorem globalCoverNode05111 : (⟨(511 / 512), (1023 / 1024), (-443 / 256), (-1771 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (2045 / 2048) globalCoverNode05101 globalCoverNode05110

theorem globalCoverNode05112 : (⟨(511 / 512), (4089 / 4096), (-1771 / 1024), (-7083 / 4096)⟩ : Rectangle).Covered :=
  globalBox2563 globalRepelling1153

theorem globalCoverNode05113 : (⟨(511 / 512), (8177 / 8192), (-7083 / 4096), (-14165 / 8192)⟩ : Rectangle).Covered :=
  globalBox2564 globalRepelling1154

theorem globalCoverNode05114 : (⟨(511 / 512), (8177 / 8192), (-14165 / 8192), (-3541 / 2048)⟩ : Rectangle).Covered :=
  globalBox2565 globalRepelling1155

theorem globalCoverNode05115 : (⟨(511 / 512), (8177 / 8192), (-7083 / 4096), (-3541 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-14165 / 8192) globalCoverNode05113 globalCoverNode05114

theorem globalCoverNode05116 : (⟨(8177 / 8192), (4089 / 4096), (-7083 / 4096), (-14165 / 8192)⟩ : Rectangle).Covered :=
  globalBox2566 globalRepelling1156

theorem globalCoverNode05117 : (⟨(8177 / 8192), (4089 / 4096), (-14165 / 8192), (-3541 / 2048)⟩ : Rectangle).Covered :=
  globalBox2567 globalRepelling1157

theorem globalCoverNode05118 : (⟨(8177 / 8192), (4089 / 4096), (-7083 / 4096), (-3541 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-14165 / 8192) globalCoverNode05116 globalCoverNode05117

theorem globalCoverNode05119 : (⟨(511 / 512), (4089 / 4096), (-7083 / 4096), (-3541 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (8177 / 8192) globalCoverNode05115 globalCoverNode05118

end Submission.Obl.characteristic_ray_cover_lower_half.GlobalParameterCover
