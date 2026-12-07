import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_second_quadrant.GlobalCoverGlue017

open Submission.Obl.relative_characteristic_wake
open Submission.Obl.localized_attachment_neutral_data

namespace Submission.Obl.characteristic_ray_cover_second_quadrant.GlobalParameterCover

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalCoverNode04608 : (⟨(-143 / 128), (-71 / 64), (7 / 32), (15 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (29 / 128) globalCoverNode04606 globalCoverNode04607

theorem globalCoverNode04609 : (⟨(-9 / 8), (-71 / 64), (7 / 32), (15 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-143 / 128) globalCoverNode04605 globalCoverNode04608

theorem globalCoverNode04610 : (⟨(-9 / 8), (-143 / 128), (15 / 64), (1 / 4)⟩ : Rectangle).Covered :=
  globalBox2309 globalEscape1202

theorem globalCoverNode04611 : (⟨(-143 / 128), (-71 / 64), (15 / 64), (1 / 4)⟩ : Rectangle).Covered :=
  globalBox2310 globalEscape1203

theorem globalCoverNode04612 : (⟨(-9 / 8), (-71 / 64), (15 / 64), (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-143 / 128) globalCoverNode04610 globalCoverNode04611

theorem globalCoverNode04613 : (⟨(-9 / 8), (-71 / 64), (7 / 32), (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (15 / 64) globalCoverNode04609 globalCoverNode04612

theorem globalCoverNode04614 : (⟨(-71 / 64), (-141 / 128), (7 / 32), (29 / 128)⟩ : Rectangle).Covered :=
  globalBox2311 globalEscape1204

theorem globalCoverNode04615 : (⟨(-71 / 64), (-141 / 128), (29 / 128), (15 / 64)⟩ : Rectangle).Covered :=
  globalBox2312 globalEscape1205

theorem globalCoverNode04616 : (⟨(-71 / 64), (-141 / 128), (7 / 32), (15 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (29 / 128) globalCoverNode04614 globalCoverNode04615

theorem globalCoverNode04617 : (⟨(-141 / 128), (-35 / 32), (7 / 32), (15 / 64)⟩ : Rectangle).Covered :=
  globalBox2313 globalEscape1206

theorem globalCoverNode04618 : (⟨(-71 / 64), (-35 / 32), (7 / 32), (15 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-141 / 128) globalCoverNode04616 globalCoverNode04617

theorem globalCoverNode04619 : (⟨(-71 / 64), (-35 / 32), (15 / 64), (1 / 4)⟩ : Rectangle).Covered :=
  globalBox2314 globalEscape1207

theorem globalCoverNode04620 : (⟨(-71 / 64), (-35 / 32), (7 / 32), (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (15 / 64) globalCoverNode04618 globalCoverNode04619

theorem globalCoverNode04621 : (⟨(-9 / 8), (-35 / 32), (7 / 32), (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-71 / 64) globalCoverNode04613 globalCoverNode04620

theorem globalCoverNode04622 : (⟨(-9 / 8), (-35 / 32), (3 / 16), (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7 / 32) globalCoverNode04602 globalCoverNode04621

theorem globalCoverNode04623 : (⟨(-35 / 32), (-69 / 64), (3 / 16), (13 / 64)⟩ : Rectangle).Covered :=
  globalBox2315 globalRepelling1041

theorem globalCoverNode04624 : (⟨(-35 / 32), (-139 / 128), (13 / 64), (27 / 128)⟩ : Rectangle).Covered :=
  globalBox2316 globalRepelling1042

theorem globalCoverNode04625 : (⟨(-35 / 32), (-139 / 128), (27 / 128), (7 / 32)⟩ : Rectangle).Covered :=
  globalBox2317 globalEscape1208

theorem globalCoverNode04626 : (⟨(-35 / 32), (-139 / 128), (13 / 64), (7 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (27 / 128) globalCoverNode04624 globalCoverNode04625

theorem globalCoverNode04627 : (⟨(-139 / 128), (-69 / 64), (13 / 64), (27 / 128)⟩ : Rectangle).Covered :=
  globalBox2318 globalEscape1209

theorem globalCoverNode04628 : (⟨(-139 / 128), (-69 / 64), (27 / 128), (7 / 32)⟩ : Rectangle).Covered :=
  globalBox2319 globalEscape1210

theorem globalCoverNode04629 : (⟨(-139 / 128), (-69 / 64), (13 / 64), (7 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (27 / 128) globalCoverNode04627 globalCoverNode04628

theorem globalCoverNode04630 : (⟨(-35 / 32), (-69 / 64), (13 / 64), (7 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-139 / 128) globalCoverNode04626 globalCoverNode04629

theorem globalCoverNode04631 : (⟨(-35 / 32), (-69 / 64), (3 / 16), (7 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (13 / 64) globalCoverNode04623 globalCoverNode04630

theorem globalCoverNode04632 : (⟨(-69 / 64), (-17 / 16), (3 / 16), (13 / 64)⟩ : Rectangle).Covered :=
  globalBox2320 globalRepelling1043

theorem globalCoverNode04633 : (⟨(-69 / 64), (-17 / 16), (13 / 64), (7 / 32)⟩ : Rectangle).Covered :=
  globalBox2321 globalRepelling1044

theorem globalCoverNode04634 : (⟨(-69 / 64), (-17 / 16), (3 / 16), (7 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (13 / 64) globalCoverNode04632 globalCoverNode04633

theorem globalCoverNode04635 : (⟨(-35 / 32), (-17 / 16), (3 / 16), (7 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-69 / 64) globalCoverNode04631 globalCoverNode04634

theorem globalCoverNode04636 : (⟨(-35 / 32), (-139 / 128), (7 / 32), (15 / 64)⟩ : Rectangle).Covered :=
  globalBox2322 globalEscape1211

theorem globalCoverNode04637 : (⟨(-139 / 128), (-69 / 64), (7 / 32), (15 / 64)⟩ : Rectangle).Covered :=
  globalBox2323 globalEscape1212

theorem globalCoverNode04638 : (⟨(-35 / 32), (-69 / 64), (7 / 32), (15 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-139 / 128) globalCoverNode04636 globalCoverNode04637

theorem globalCoverNode04639 : (⟨(-35 / 32), (-69 / 64), (15 / 64), (1 / 4)⟩ : Rectangle).Covered :=
  globalBox2324 globalEscape1213

theorem globalCoverNode04640 : (⟨(-35 / 32), (-69 / 64), (7 / 32), (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (15 / 64) globalCoverNode04638 globalCoverNode04639

theorem globalCoverNode04641 : (⟨(-69 / 64), (-137 / 128), (7 / 32), (15 / 64)⟩ : Rectangle).Covered :=
  globalBox2325 globalEscape1214

theorem globalCoverNode04642 : (⟨(-137 / 128), (-17 / 16), (7 / 32), (15 / 64)⟩ : Rectangle).Covered :=
  globalBox2326 globalEscape1215

theorem globalCoverNode04643 : (⟨(-69 / 64), (-17 / 16), (7 / 32), (15 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-137 / 128) globalCoverNode04641 globalCoverNode04642

theorem globalCoverNode04644 : (⟨(-69 / 64), (-17 / 16), (15 / 64), (1 / 4)⟩ : Rectangle).Covered :=
  globalBox2327 globalEscape1216

theorem globalCoverNode04645 : (⟨(-69 / 64), (-17 / 16), (7 / 32), (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (15 / 64) globalCoverNode04643 globalCoverNode04644

theorem globalCoverNode04646 : (⟨(-35 / 32), (-17 / 16), (7 / 32), (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-69 / 64) globalCoverNode04640 globalCoverNode04645

theorem globalCoverNode04647 : (⟨(-35 / 32), (-17 / 16), (3 / 16), (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7 / 32) globalCoverNode04635 globalCoverNode04646

theorem globalCoverNode04648 : (⟨(-9 / 8), (-17 / 16), (3 / 16), (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-35 / 32) globalCoverNode04622 globalCoverNode04647

theorem globalCoverNode04649 : (⟨(-9 / 8), (-17 / 16), (1 / 8), (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 16) globalCoverNode04555 globalCoverNode04648

theorem globalCoverNode04650 : (⟨(-17 / 16), (-33 / 32), (1 / 8), (5 / 32)⟩ : Rectangle).Covered :=
  globalBox2328 globalRepelling1045

theorem globalCoverNode04651 : (⟨(-17 / 16), (-33 / 32), (5 / 32), (3 / 16)⟩ : Rectangle).Covered :=
  globalBox2329 globalRepelling1046

theorem globalCoverNode04652 : (⟨(-17 / 16), (-33 / 32), (1 / 8), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (5 / 32) globalCoverNode04650 globalCoverNode04651

theorem globalCoverNode04653 : (⟨(-33 / 32), -1, (1 / 8), (5 / 32)⟩ : Rectangle).Covered :=
  globalBox2330 globalRepelling1047

theorem globalCoverNode04654 : (⟨(-33 / 32), -1, (5 / 32), (3 / 16)⟩ : Rectangle).Covered :=
  globalBox2331 globalRepelling1048

theorem globalCoverNode04655 : (⟨(-33 / 32), -1, (1 / 8), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (5 / 32) globalCoverNode04653 globalCoverNode04654

theorem globalCoverNode04656 : (⟨(-17 / 16), -1, (1 / 8), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-33 / 32) globalCoverNode04652 globalCoverNode04655

theorem globalCoverNode04657 : (⟨(-17 / 16), (-33 / 32), (3 / 16), (7 / 32)⟩ : Rectangle).Covered :=
  globalBox2332 globalRepelling1049

theorem globalCoverNode04658 : (⟨(-17 / 16), (-67 / 64), (7 / 32), (15 / 64)⟩ : Rectangle).Covered :=
  globalBox2333 globalEscape1217

theorem globalCoverNode04659 : (⟨(-17 / 16), (-67 / 64), (15 / 64), (1 / 4)⟩ : Rectangle).Covered :=
  globalBox2334 globalEscape1218

theorem globalCoverNode04660 : (⟨(-17 / 16), (-67 / 64), (7 / 32), (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (15 / 64) globalCoverNode04658 globalCoverNode04659

theorem globalCoverNode04661 : (⟨(-67 / 64), (-33 / 32), (7 / 32), (15 / 64)⟩ : Rectangle).Covered :=
  globalBox2335 globalEscape1219

theorem globalCoverNode04662 : (⟨(-67 / 64), (-33 / 32), (15 / 64), (1 / 4)⟩ : Rectangle).Covered :=
  globalBox2336 globalEscape1220

theorem globalCoverNode04663 : (⟨(-67 / 64), (-33 / 32), (7 / 32), (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (15 / 64) globalCoverNode04661 globalCoverNode04662

theorem globalCoverNode04664 : (⟨(-17 / 16), (-33 / 32), (7 / 32), (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-67 / 64) globalCoverNode04660 globalCoverNode04663

theorem globalCoverNode04665 : (⟨(-17 / 16), (-33 / 32), (3 / 16), (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7 / 32) globalCoverNode04657 globalCoverNode04664

theorem globalCoverNode04666 : (⟨(-33 / 32), -1, (3 / 16), (7 / 32)⟩ : Rectangle).Covered :=
  globalBox2337 globalRepelling1050

theorem globalCoverNode04667 : (⟨(-33 / 32), -1, (7 / 32), (1 / 4)⟩ : Rectangle).Covered :=
  globalBox2338 globalRepelling1051

theorem globalCoverNode04668 : (⟨(-33 / 32), -1, (3 / 16), (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7 / 32) globalCoverNode04666 globalCoverNode04667

theorem globalCoverNode04669 : (⟨(-17 / 16), -1, (3 / 16), (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-33 / 32) globalCoverNode04665 globalCoverNode04668

theorem globalCoverNode04670 : (⟨(-17 / 16), -1, (1 / 8), (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 16) globalCoverNode04656 globalCoverNode04669

theorem globalCoverNode04671 : (⟨(-9 / 8), -1, (1 / 8), (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-17 / 16) globalCoverNode04649 globalCoverNode04670

theorem globalCoverNode04672 : (⟨(-9 / 8), -1, 0, (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 8) globalCoverNode04536 globalCoverNode04671

theorem globalCoverNode04673 : (⟨(-5 / 4), -1, 0, (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-9 / 8) globalCoverNode04529 globalCoverNode04672

theorem globalCoverNode04674 : (⟨(-5 / 4), (-19 / 16), (1 / 4), (5 / 16)⟩ : Rectangle).Covered :=
  globalBox2339 globalRepelling1052

theorem globalCoverNode04675 : (⟨(-5 / 4), (-19 / 16), (5 / 16), (3 / 8)⟩ : Rectangle).Covered :=
  globalBox2340 globalEscape1221

theorem globalCoverNode04676 : (⟨(-5 / 4), (-19 / 16), (1 / 4), (3 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (5 / 16) globalCoverNode04674 globalCoverNode04675

theorem globalCoverNode04677 : (⟨(-19 / 16), (-37 / 32), (1 / 4), (9 / 32)⟩ : Rectangle).Covered :=
  globalBox2341 globalRepelling1053

theorem globalCoverNode04678 : (⟨(-19 / 16), (-37 / 32), (9 / 32), (5 / 16)⟩ : Rectangle).Covered :=
  globalBox2342 globalEscape1222

theorem globalCoverNode04679 : (⟨(-19 / 16), (-37 / 32), (1 / 4), (5 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (9 / 32) globalCoverNode04677 globalCoverNode04678

theorem globalCoverNode04680 : (⟨(-37 / 32), (-73 / 64), (1 / 4), (9 / 32)⟩ : Rectangle).Covered :=
  globalBox2343 globalEscape1223

theorem globalCoverNode04681 : (⟨(-73 / 64), (-9 / 8), (1 / 4), (9 / 32)⟩ : Rectangle).Covered :=
  globalBox2344 globalEscape1224

theorem globalCoverNode04682 : (⟨(-37 / 32), (-9 / 8), (1 / 4), (9 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-73 / 64) globalCoverNode04680 globalCoverNode04681

theorem globalCoverNode04683 : (⟨(-37 / 32), (-9 / 8), (9 / 32), (5 / 16)⟩ : Rectangle).Covered :=
  globalBox2345 globalEscape1225

theorem globalCoverNode04684 : (⟨(-37 / 32), (-9 / 8), (1 / 4), (5 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (9 / 32) globalCoverNode04682 globalCoverNode04683

theorem globalCoverNode04685 : (⟨(-19 / 16), (-9 / 8), (1 / 4), (5 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-37 / 32) globalCoverNode04679 globalCoverNode04684

theorem globalCoverNode04686 : (⟨(-19 / 16), (-9 / 8), (5 / 16), (3 / 8)⟩ : Rectangle).Covered :=
  globalBox2346 globalEscape1226

theorem globalCoverNode04687 : (⟨(-19 / 16), (-9 / 8), (1 / 4), (3 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (5 / 16) globalCoverNode04685 globalCoverNode04686

theorem globalCoverNode04688 : (⟨(-5 / 4), (-9 / 8), (1 / 4), (3 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-19 / 16) globalCoverNode04676 globalCoverNode04687

theorem globalCoverNode04689 : (⟨(-5 / 4), (-9 / 8), (3 / 8), (1 / 2)⟩ : Rectangle).Covered :=
  globalBox2347 globalEscape1227

theorem globalCoverNode04690 : (⟨(-5 / 4), (-9 / 8), (1 / 4), (1 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 8) globalCoverNode04688 globalCoverNode04689

theorem globalCoverNode04691 : (⟨(-9 / 8), (-71 / 64), (1 / 4), (9 / 32)⟩ : Rectangle).Covered :=
  globalBox2348 globalEscape1228

theorem globalCoverNode04692 : (⟨(-71 / 64), (-35 / 32), (1 / 4), (9 / 32)⟩ : Rectangle).Covered :=
  globalBox2349 globalEscape1229

theorem globalCoverNode04693 : (⟨(-9 / 8), (-35 / 32), (1 / 4), (9 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-71 / 64) globalCoverNode04691 globalCoverNode04692

theorem globalCoverNode04694 : (⟨(-9 / 8), (-35 / 32), (9 / 32), (5 / 16)⟩ : Rectangle).Covered :=
  globalBox2350 globalEscape1230

theorem globalCoverNode04695 : (⟨(-9 / 8), (-35 / 32), (1 / 4), (5 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (9 / 32) globalCoverNode04693 globalCoverNode04694

theorem globalCoverNode04696 : (⟨(-35 / 32), (-69 / 64), (1 / 4), (9 / 32)⟩ : Rectangle).Covered :=
  globalBox2351 globalEscape1231

theorem globalCoverNode04697 : (⟨(-69 / 64), (-17 / 16), (1 / 4), (9 / 32)⟩ : Rectangle).Covered :=
  globalBox2352 globalEscape1232

theorem globalCoverNode04698 : (⟨(-35 / 32), (-17 / 16), (1 / 4), (9 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-69 / 64) globalCoverNode04696 globalCoverNode04697

theorem globalCoverNode04699 : (⟨(-35 / 32), (-17 / 16), (9 / 32), (5 / 16)⟩ : Rectangle).Covered :=
  globalBox2353 globalEscape1233

theorem globalCoverNode04700 : (⟨(-35 / 32), (-17 / 16), (1 / 4), (5 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (9 / 32) globalCoverNode04698 globalCoverNode04699

theorem globalCoverNode04701 : (⟨(-9 / 8), (-17 / 16), (1 / 4), (5 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-35 / 32) globalCoverNode04695 globalCoverNode04700

theorem globalCoverNode04702 : (⟨(-9 / 8), (-17 / 16), (5 / 16), (3 / 8)⟩ : Rectangle).Covered :=
  globalBox2354 globalEscape1234

theorem globalCoverNode04703 : (⟨(-9 / 8), (-17 / 16), (1 / 4), (3 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (5 / 16) globalCoverNode04701 globalCoverNode04702

theorem globalCoverNode04704 : (⟨(-17 / 16), (-67 / 64), (1 / 4), (9 / 32)⟩ : Rectangle).Covered :=
  globalBox2355 globalEscape1235

theorem globalCoverNode04705 : (⟨(-67 / 64), (-33 / 32), (1 / 4), (9 / 32)⟩ : Rectangle).Covered :=
  globalBox2356 globalEscape1236

theorem globalCoverNode04706 : (⟨(-17 / 16), (-33 / 32), (1 / 4), (9 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-67 / 64) globalCoverNode04704 globalCoverNode04705

theorem globalCoverNode04707 : (⟨(-17 / 16), (-33 / 32), (9 / 32), (5 / 16)⟩ : Rectangle).Covered :=
  globalBox2357 globalEscape1237

theorem globalCoverNode04708 : (⟨(-17 / 16), (-33 / 32), (1 / 4), (5 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (9 / 32) globalCoverNode04706 globalCoverNode04707

theorem globalCoverNode04709 : (⟨(-33 / 32), (-65 / 64), (1 / 4), (9 / 32)⟩ : Rectangle).Covered :=
  globalBox2358 globalEscape1238

theorem globalCoverNode04710 : (⟨(-65 / 64), -1, (1 / 4), (9 / 32)⟩ : Rectangle).Covered :=
  globalBox2359 globalEscape1239

theorem globalCoverNode04711 : (⟨(-33 / 32), -1, (1 / 4), (9 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-65 / 64) globalCoverNode04709 globalCoverNode04710

theorem globalCoverNode04712 : (⟨(-33 / 32), -1, (9 / 32), (5 / 16)⟩ : Rectangle).Covered :=
  globalBox2360 globalEscape1240

theorem globalCoverNode04713 : (⟨(-33 / 32), -1, (1 / 4), (5 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (9 / 32) globalCoverNode04711 globalCoverNode04712

theorem globalCoverNode04714 : (⟨(-17 / 16), -1, (1 / 4), (5 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-33 / 32) globalCoverNode04708 globalCoverNode04713

theorem globalCoverNode04715 : (⟨(-17 / 16), -1, (5 / 16), (3 / 8)⟩ : Rectangle).Covered :=
  globalBox2361 globalEscape1241

theorem globalCoverNode04716 : (⟨(-17 / 16), -1, (1 / 4), (3 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (5 / 16) globalCoverNode04714 globalCoverNode04715

theorem globalCoverNode04717 : (⟨(-9 / 8), -1, (1 / 4), (3 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-17 / 16) globalCoverNode04703 globalCoverNode04716

theorem globalCoverNode04718 : (⟨(-9 / 8), -1, (3 / 8), (1 / 2)⟩ : Rectangle).Covered :=
  globalBox2362 globalEscape1242

theorem globalCoverNode04719 : (⟨(-9 / 8), -1, (1 / 4), (1 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 8) globalCoverNode04717 globalCoverNode04718

theorem globalCoverNode04720 : (⟨(-5 / 4), -1, (1 / 4), (1 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-9 / 8) globalCoverNode04690 globalCoverNode04719

theorem globalCoverNode04721 : (⟨(-5 / 4), -1, 0, (1 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 4) globalCoverNode04673 globalCoverNode04720

theorem globalCoverNode04722 : (⟨(-3 / 2), -1, 0, (1 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-5 / 4) globalCoverNode02496 globalCoverNode04721

theorem globalCoverNode04723 : (⟨(-3 / 2), (-5 / 4), (1 / 2), (3 / 4)⟩ : Rectangle).Covered :=
  globalBox2363 globalEscape1243

theorem globalCoverNode04724 : (⟨(-3 / 2), (-5 / 4), (3 / 4), 1⟩ : Rectangle).Covered :=
  globalBox2364 globalEscape1244

theorem globalCoverNode04725 : (⟨(-3 / 2), (-5 / 4), (1 / 2), 1⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 4) globalCoverNode04723 globalCoverNode04724

theorem globalCoverNode04726 : (⟨(-5 / 4), -1, (1 / 2), (3 / 4)⟩ : Rectangle).Covered :=
  globalBox2365 globalEscape1245

theorem globalCoverNode04727 : (⟨(-5 / 4), -1, (3 / 4), 1⟩ : Rectangle).Covered :=
  globalBox2366 globalEscape1246

theorem globalCoverNode04728 : (⟨(-5 / 4), -1, (1 / 2), 1⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 4) globalCoverNode04726 globalCoverNode04727

theorem globalCoverNode04729 : (⟨(-3 / 2), -1, (1 / 2), 1⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-5 / 4) globalCoverNode04725 globalCoverNode04728

theorem globalCoverNode04730 : (⟨(-3 / 2), -1, 0, 1⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 2) globalCoverNode04722 globalCoverNode04729

theorem globalCoverNode04731 : (⟨-2, -1, 0, 1⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-3 / 2) globalCoverNode02237 globalCoverNode04730

theorem globalCoverNode04732 : (⟨-2, (-3 / 2), 1, 2⟩ : Rectangle).Covered :=
  globalBox2367 globalEscape1247

theorem globalCoverNode04733 : (⟨(-3 / 2), -1, 1, 2⟩ : Rectangle).Covered :=
  globalBox2368 globalEscape1248

theorem globalCoverNode04734 : (⟨-2, -1, 1, 2⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-3 / 2) globalCoverNode04732 globalCoverNode04733

theorem globalCoverNode04735 : (⟨-2, -1, 0, 2⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true 1 globalCoverNode04731 globalCoverNode04734

theorem globalCoverNode04736 : (⟨-1, (-7 / 8), 0, (1 / 8)⟩ : Rectangle).Covered :=
  globalBox2369 globalRepelling1054

theorem globalCoverNode04737 : (⟨-1, (-15 / 16), (1 / 8), (3 / 16)⟩ : Rectangle).Covered :=
  globalBox2370 globalRepelling1055

theorem globalCoverNode04738 : (⟨-1, (-31 / 32), (3 / 16), (7 / 32)⟩ : Rectangle).Covered :=
  globalBox2371 globalRepelling1056

theorem globalCoverNode04739 : (⟨-1, (-31 / 32), (7 / 32), (1 / 4)⟩ : Rectangle).Covered :=
  globalBox2372 globalRepelling1057

theorem globalCoverNode04740 : (⟨-1, (-31 / 32), (3 / 16), (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7 / 32) globalCoverNode04738 globalCoverNode04739

theorem globalCoverNode04741 : (⟨(-31 / 32), (-15 / 16), (3 / 16), (7 / 32)⟩ : Rectangle).Covered :=
  globalBox2373 globalRepelling1058

theorem globalCoverNode04742 : (⟨(-31 / 32), (-15 / 16), (7 / 32), (1 / 4)⟩ : Rectangle).Covered :=
  globalBox2374 globalRepelling1059

theorem globalCoverNode04743 : (⟨(-31 / 32), (-15 / 16), (3 / 16), (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7 / 32) globalCoverNode04741 globalCoverNode04742

theorem globalCoverNode04744 : (⟨-1, (-15 / 16), (3 / 16), (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-31 / 32) globalCoverNode04740 globalCoverNode04743

theorem globalCoverNode04745 : (⟨-1, (-15 / 16), (1 / 8), (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 16) globalCoverNode04737 globalCoverNode04744

theorem globalCoverNode04746 : (⟨(-15 / 16), (-7 / 8), (1 / 8), (3 / 16)⟩ : Rectangle).Covered :=
  globalBox2375 globalRepelling1060

theorem globalCoverNode04747 : (⟨(-15 / 16), (-7 / 8), (3 / 16), (1 / 4)⟩ : Rectangle).Covered :=
  globalBox2376 globalRepelling1061

theorem globalCoverNode04748 : (⟨(-15 / 16), (-7 / 8), (1 / 8), (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 16) globalCoverNode04746 globalCoverNode04747

theorem globalCoverNode04749 : (⟨-1, (-7 / 8), (1 / 8), (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-15 / 16) globalCoverNode04745 globalCoverNode04748

theorem globalCoverNode04750 : (⟨-1, (-7 / 8), 0, (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 8) globalCoverNode04736 globalCoverNode04749

theorem globalCoverNode04751 : (⟨(-7 / 8), (-3 / 4), 0, (1 / 8)⟩ : Rectangle).Covered :=
  globalBox2377 globalRepelling1062

theorem globalCoverNode04752 : (⟨(-7 / 8), (-13 / 16), (1 / 8), (3 / 16)⟩ : Rectangle).Covered :=
  globalBox2378 globalRepelling1063

theorem globalCoverNode04753 : (⟨(-7 / 8), (-13 / 16), (3 / 16), (1 / 4)⟩ : Rectangle).Covered :=
  globalBox2379 globalRepelling1064

theorem globalCoverNode04754 : (⟨(-7 / 8), (-13 / 16), (1 / 8), (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 16) globalCoverNode04752 globalCoverNode04753

theorem globalCoverNode04755 : (⟨(-13 / 16), (-3 / 4), (1 / 8), (3 / 16)⟩ : Rectangle).Covered :=
  globalBox2380 globalRepelling1065

theorem globalCoverNode04756 : (⟨(-13 / 16), (-3 / 4), (3 / 16), (1 / 4)⟩ : Rectangle).Covered :=
  globalBox2381 globalRepelling1066

theorem globalCoverNode04757 : (⟨(-13 / 16), (-3 / 4), (1 / 8), (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 16) globalCoverNode04755 globalCoverNode04756

theorem globalCoverNode04758 : (⟨(-7 / 8), (-3 / 4), (1 / 8), (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-13 / 16) globalCoverNode04754 globalCoverNode04757

theorem globalCoverNode04759 : (⟨(-7 / 8), (-3 / 4), 0, (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 8) globalCoverNode04751 globalCoverNode04758

theorem globalCoverNode04760 : (⟨-1, (-3 / 4), 0, (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-7 / 8) globalCoverNode04750 globalCoverNode04759

theorem globalCoverNode04761 : (⟨-1, (-31 / 32), (1 / 4), (9 / 32)⟩ : Rectangle).Covered :=
  globalBox2382 globalEscape1249

theorem globalCoverNode04762 : (⟨-1, (-31 / 32), (9 / 32), (5 / 16)⟩ : Rectangle).Covered :=
  globalBox2383 globalEscape1250

theorem globalCoverNode04763 : (⟨-1, (-31 / 32), (1 / 4), (5 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (9 / 32) globalCoverNode04761 globalCoverNode04762

theorem globalCoverNode04764 : (⟨(-31 / 32), (-15 / 16), (1 / 4), (9 / 32)⟩ : Rectangle).Covered :=
  globalBox2384 globalEscape1251

theorem globalCoverNode04765 : (⟨(-31 / 32), (-15 / 16), (9 / 32), (5 / 16)⟩ : Rectangle).Covered :=
  globalBox2385 globalEscape1252

theorem globalCoverNode04766 : (⟨(-31 / 32), (-15 / 16), (1 / 4), (5 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (9 / 32) globalCoverNode04764 globalCoverNode04765

theorem globalCoverNode04767 : (⟨-1, (-15 / 16), (1 / 4), (5 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-31 / 32) globalCoverNode04763 globalCoverNode04766

theorem globalCoverNode04768 : (⟨-1, (-15 / 16), (5 / 16), (3 / 8)⟩ : Rectangle).Covered :=
  globalBox2386 globalEscape1253

theorem globalCoverNode04769 : (⟨-1, (-15 / 16), (1 / 4), (3 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (5 / 16) globalCoverNode04767 globalCoverNode04768

theorem globalCoverNode04770 : (⟨(-15 / 16), (-7 / 8), (1 / 4), (5 / 16)⟩ : Rectangle).Covered :=
  globalBox2387 globalRepelling1067

theorem globalCoverNode04771 : (⟨(-15 / 16), (-7 / 8), (5 / 16), (3 / 8)⟩ : Rectangle).Covered :=
  globalBox2388 globalEscape1254

theorem globalCoverNode04772 : (⟨(-15 / 16), (-7 / 8), (1 / 4), (3 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (5 / 16) globalCoverNode04770 globalCoverNode04771

theorem globalCoverNode04773 : (⟨-1, (-7 / 8), (1 / 4), (3 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-15 / 16) globalCoverNode04769 globalCoverNode04772

theorem globalCoverNode04774 : (⟨-1, (-15 / 16), (3 / 8), (1 / 2)⟩ : Rectangle).Covered :=
  globalBox2389 globalEscape1255

theorem globalCoverNode04775 : (⟨(-15 / 16), (-7 / 8), (3 / 8), (1 / 2)⟩ : Rectangle).Covered :=
  globalBox2390 globalEscape1256

theorem globalCoverNode04776 : (⟨-1, (-7 / 8), (3 / 8), (1 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-15 / 16) globalCoverNode04774 globalCoverNode04775

theorem globalCoverNode04777 : (⟨-1, (-7 / 8), (1 / 4), (1 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 8) globalCoverNode04773 globalCoverNode04776

theorem globalCoverNode04778 : (⟨(-7 / 8), (-13 / 16), (1 / 4), (5 / 16)⟩ : Rectangle).Covered :=
  globalBox2391 globalRepelling1068

theorem globalCoverNode04779 : (⟨(-7 / 8), (-13 / 16), (5 / 16), (3 / 8)⟩ : Rectangle).Covered :=
  globalBox2392 globalRepelling1069

theorem globalCoverNode04780 : (⟨(-7 / 8), (-13 / 16), (1 / 4), (3 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (5 / 16) globalCoverNode04778 globalCoverNode04779

theorem globalCoverNode04781 : (⟨(-13 / 16), (-3 / 4), (1 / 4), (5 / 16)⟩ : Rectangle).Covered :=
  globalBox2393 globalRepelling1070

theorem globalCoverNode04782 : (⟨(-13 / 16), (-3 / 4), (5 / 16), (3 / 8)⟩ : Rectangle).Covered :=
  globalBox2394 globalRepelling1071

theorem globalCoverNode04783 : (⟨(-13 / 16), (-3 / 4), (1 / 4), (3 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (5 / 16) globalCoverNode04781 globalCoverNode04782

theorem globalCoverNode04784 : (⟨(-7 / 8), (-3 / 4), (1 / 4), (3 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-13 / 16) globalCoverNode04780 globalCoverNode04783

theorem globalCoverNode04785 : (⟨(-7 / 8), (-13 / 16), (3 / 8), (1 / 2)⟩ : Rectangle).Covered :=
  globalBox2395 globalEscape1257

theorem globalCoverNode04786 : (⟨(-13 / 16), (-3 / 4), (3 / 8), (1 / 2)⟩ : Rectangle).Covered :=
  globalBox2396 globalEscape1258

theorem globalCoverNode04787 : (⟨(-7 / 8), (-3 / 4), (3 / 8), (1 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-13 / 16) globalCoverNode04785 globalCoverNode04786

theorem globalCoverNode04788 : (⟨(-7 / 8), (-3 / 4), (1 / 4), (1 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 8) globalCoverNode04784 globalCoverNode04787

theorem globalCoverNode04789 : (⟨-1, (-3 / 4), (1 / 4), (1 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-7 / 8) globalCoverNode04777 globalCoverNode04788

theorem globalCoverNode04790 : (⟨-1, (-3 / 4), 0, (1 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 4) globalCoverNode04760 globalCoverNode04789

theorem globalCoverNode04791 : (⟨(-3 / 4), (-5 / 8), 0, (1 / 8)⟩ : Rectangle).Covered :=
  globalBox2397 globalRepelling1072

theorem globalCoverNode04792 : (⟨(-3 / 4), (-5 / 8), (1 / 8), (1 / 4)⟩ : Rectangle).Covered :=
  globalBox2398 globalRepelling1073

theorem globalCoverNode04793 : (⟨(-3 / 4), (-5 / 8), 0, (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 8) globalCoverNode04791 globalCoverNode04792

theorem globalCoverNode04794 : (⟨(-5 / 8), (-1 / 2), 0, (1 / 8)⟩ : Rectangle).Covered :=
  globalBox2399 globalRepelling1074

theorem globalCoverNode04795 : (⟨(-5 / 8), (-1 / 2), (1 / 8), (1 / 4)⟩ : Rectangle).Covered :=
  globalBox2400 globalRepelling1075

theorem globalCoverNode04796 : (⟨(-5 / 8), (-1 / 2), 0, (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 8) globalCoverNode04794 globalCoverNode04795

theorem globalCoverNode04797 : (⟨(-3 / 4), (-1 / 2), 0, (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-5 / 8) globalCoverNode04793 globalCoverNode04796

theorem globalCoverNode04798 : (⟨(-3 / 4), (-5 / 8), (1 / 4), (3 / 8)⟩ : Rectangle).Covered :=
  globalBox2401 globalRepelling1076

theorem globalCoverNode04799 : (⟨(-3 / 4), (-5 / 8), (3 / 8), (1 / 2)⟩ : Rectangle).Covered :=
  globalBox2402 globalRepelling1077

theorem globalCoverNode04800 : (⟨(-3 / 4), (-5 / 8), (1 / 4), (1 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 8) globalCoverNode04798 globalCoverNode04799

theorem globalCoverNode04801 : (⟨(-5 / 8), (-1 / 2), (1 / 4), (3 / 8)⟩ : Rectangle).Covered :=
  globalBox2403 globalRepelling1078

theorem globalCoverNode04802 : (⟨(-5 / 8), (-1 / 2), (3 / 8), (1 / 2)⟩ : Rectangle).Covered :=
  globalBox2404 globalRepelling1079

theorem globalCoverNode04803 : (⟨(-5 / 8), (-1 / 2), (1 / 4), (1 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 8) globalCoverNode04801 globalCoverNode04802

theorem globalCoverNode04804 : (⟨(-3 / 4), (-1 / 2), (1 / 4), (1 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-5 / 8) globalCoverNode04800 globalCoverNode04803

theorem globalCoverNode04805 : (⟨(-3 / 4), (-1 / 2), 0, (1 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 4) globalCoverNode04797 globalCoverNode04804

theorem globalCoverNode04806 : (⟨-1, (-1 / 2), 0, (1 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-3 / 4) globalCoverNode04790 globalCoverNode04805

theorem globalCoverNode04807 : (⟨-1, (-7 / 8), (1 / 2), (3 / 4)⟩ : Rectangle).Covered :=
  globalBox2405 globalEscape1259

theorem globalCoverNode04808 : (⟨(-7 / 8), (-3 / 4), (1 / 2), (3 / 4)⟩ : Rectangle).Covered :=
  globalBox2406 globalEscape1260

theorem globalCoverNode04809 : (⟨-1, (-3 / 4), (1 / 2), (3 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-7 / 8) globalCoverNode04807 globalCoverNode04808

theorem globalCoverNode04810 : (⟨-1, (-3 / 4), (3 / 4), 1⟩ : Rectangle).Covered :=
  globalBox2407 globalEscape1261

theorem globalCoverNode04811 : (⟨-1, (-3 / 4), (1 / 2), 1⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 4) globalCoverNode04809 globalCoverNode04810

theorem globalCoverNode04812 : (⟨(-3 / 4), (-5 / 8), (1 / 2), (5 / 8)⟩ : Rectangle).Covered :=
  globalBox2408 globalEscape1262

theorem globalCoverNode04813 : (⟨(-3 / 4), (-5 / 8), (5 / 8), (3 / 4)⟩ : Rectangle).Covered :=
  globalBox2409 globalEscape1263

theorem globalCoverNode04814 : (⟨(-3 / 4), (-5 / 8), (1 / 2), (3 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (5 / 8) globalCoverNode04812 globalCoverNode04813

theorem globalCoverNode04815 : (⟨(-5 / 8), (-1 / 2), (1 / 2), (5 / 8)⟩ : Rectangle).Covered :=
  globalBox2410 globalEscape1264

theorem globalCoverNode04816 : (⟨(-5 / 8), (-1 / 2), (5 / 8), (3 / 4)⟩ : Rectangle).Covered :=
  globalBox2411 globalEscape1265

theorem globalCoverNode04817 : (⟨(-5 / 8), (-1 / 2), (1 / 2), (3 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (5 / 8) globalCoverNode04815 globalCoverNode04816

theorem globalCoverNode04818 : (⟨(-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-5 / 8) globalCoverNode04814 globalCoverNode04817

theorem globalCoverNode04819 : (⟨(-3 / 4), (-1 / 2), (3 / 4), 1⟩ : Rectangle).Covered :=
  globalBox2412 globalEscape1266

theorem globalCoverNode04820 : (⟨(-3 / 4), (-1 / 2), (1 / 2), 1⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 4) globalCoverNode04818 globalCoverNode04819

theorem globalCoverNode04821 : (⟨-1, (-1 / 2), (1 / 2), 1⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-3 / 4) globalCoverNode04811 globalCoverNode04820

theorem globalCoverNode04822 : (⟨-1, (-1 / 2), 0, 1⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 2) globalCoverNode04806 globalCoverNode04821

theorem globalCoverNode04823 : (⟨(-1 / 2), (-3 / 8), 0, (1 / 8)⟩ : Rectangle).Covered :=
  globalBox2413 globalRepelling1080

theorem globalCoverNode04824 : (⟨(-1 / 2), (-3 / 8), (1 / 8), (1 / 4)⟩ : Rectangle).Covered :=
  globalBox2414 globalRepelling1081

theorem globalCoverNode04825 : (⟨(-1 / 2), (-3 / 8), 0, (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 8) globalCoverNode04823 globalCoverNode04824

theorem globalCoverNode04826 : (⟨(-3 / 8), (-1 / 4), 0, (1 / 8)⟩ : Rectangle).Covered :=
  globalBox2415 globalRepelling1082

theorem globalCoverNode04827 : (⟨(-3 / 8), (-1 / 4), (1 / 8), (1 / 4)⟩ : Rectangle).Covered :=
  globalBox2416 globalRepelling1083

theorem globalCoverNode04828 : (⟨(-3 / 8), (-1 / 4), 0, (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 8) globalCoverNode04826 globalCoverNode04827

theorem globalCoverNode04829 : (⟨(-1 / 2), (-1 / 4), 0, (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-3 / 8) globalCoverNode04825 globalCoverNode04828

theorem globalCoverNode04830 : (⟨(-1 / 2), (-3 / 8), (1 / 4), (3 / 8)⟩ : Rectangle).Covered :=
  globalBox2417 globalRepelling1084

theorem globalCoverNode04831 : (⟨(-1 / 2), (-3 / 8), (3 / 8), (1 / 2)⟩ : Rectangle).Covered :=
  globalBox2418 globalRepelling1085

theorem globalCoverNode04832 : (⟨(-1 / 2), (-3 / 8), (1 / 4), (1 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 8) globalCoverNode04830 globalCoverNode04831

theorem globalCoverNode04833 : (⟨(-3 / 8), (-1 / 4), (1 / 4), (3 / 8)⟩ : Rectangle).Covered :=
  globalBox2419 globalRepelling1086

theorem globalCoverNode04834 : (⟨(-3 / 8), (-1 / 4), (3 / 8), (1 / 2)⟩ : Rectangle).Covered :=
  globalBox2420 globalRepelling1087

theorem globalCoverNode04835 : (⟨(-3 / 8), (-1 / 4), (1 / 4), (1 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 8) globalCoverNode04833 globalCoverNode04834

theorem globalCoverNode04836 : (⟨(-1 / 2), (-1 / 4), (1 / 4), (1 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-3 / 8) globalCoverNode04832 globalCoverNode04835

theorem globalCoverNode04837 : (⟨(-1 / 2), (-1 / 4), 0, (1 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 4) globalCoverNode04829 globalCoverNode04836

theorem globalCoverNode04838 : (⟨(-1 / 4), 0, 0, (1 / 4)⟩ : Rectangle).Covered :=
  globalBox2421 globalRepelling1088

theorem globalCoverNode04839 : (⟨(-1 / 4), (-1 / 8), (1 / 4), (3 / 8)⟩ : Rectangle).Covered :=
  globalBox2422 globalRepelling1089

theorem globalCoverNode04840 : (⟨(-1 / 4), (-1 / 8), (3 / 8), (1 / 2)⟩ : Rectangle).Covered :=
  globalBox2423 globalRepelling1090

theorem globalCoverNode04841 : (⟨(-1 / 4), (-1 / 8), (1 / 4), (1 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 8) globalCoverNode04839 globalCoverNode04840

theorem globalCoverNode04842 : (⟨(-1 / 8), 0, (1 / 4), (3 / 8)⟩ : Rectangle).Covered :=
  globalBox2424 globalRepelling1091

theorem globalCoverNode04843 : (⟨(-1 / 8), 0, (3 / 8), (1 / 2)⟩ : Rectangle).Covered :=
  globalBox2425 globalRepelling1092

theorem globalCoverNode04844 : (⟨(-1 / 8), 0, (1 / 4), (1 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 8) globalCoverNode04842 globalCoverNode04843

theorem globalCoverNode04845 : (⟨(-1 / 4), 0, (1 / 4), (1 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1 / 8) globalCoverNode04841 globalCoverNode04844

theorem globalCoverNode04846 : (⟨(-1 / 4), 0, 0, (1 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 4) globalCoverNode04838 globalCoverNode04845

theorem globalCoverNode04847 : (⟨(-1 / 2), 0, 0, (1 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1 / 4) globalCoverNode04837 globalCoverNode04846

theorem globalCoverNode04848 : (⟨(-1 / 2), (-3 / 8), (1 / 2), (5 / 8)⟩ : Rectangle).Covered :=
  globalBox2426 globalRepelling1093

theorem globalCoverNode04849 : (⟨(-1 / 2), (-3 / 8), (5 / 8), (3 / 4)⟩ : Rectangle).Covered :=
  globalBox2427 globalEscape1267

theorem globalCoverNode04850 : (⟨(-1 / 2), (-3 / 8), (1 / 2), (3 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (5 / 8) globalCoverNode04848 globalCoverNode04849

theorem globalCoverNode04851 : (⟨(-3 / 8), (-1 / 4), (1 / 2), (5 / 8)⟩ : Rectangle).Covered :=
  globalBox2428 globalRepelling1094

theorem globalCoverNode04852 : (⟨(-3 / 8), (-1 / 4), (5 / 8), (3 / 4)⟩ : Rectangle).Covered :=
  globalBox2429 globalEscape1268

theorem globalCoverNode04853 : (⟨(-3 / 8), (-1 / 4), (1 / 2), (3 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (5 / 8) globalCoverNode04851 globalCoverNode04852

theorem globalCoverNode04854 : (⟨(-1 / 2), (-1 / 4), (1 / 2), (3 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-3 / 8) globalCoverNode04850 globalCoverNode04853

theorem globalCoverNode04855 : (⟨(-1 / 2), (-3 / 8), (3 / 4), 1⟩ : Rectangle).Covered :=
  globalBox2430 globalEscape1269

theorem globalCoverNode04856 : (⟨(-3 / 8), (-1 / 4), (3 / 4), 1⟩ : Rectangle).Covered :=
  globalBox2431 globalEscape1270

theorem globalCoverNode04857 : (⟨(-1 / 2), (-1 / 4), (3 / 4), 1⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-3 / 8) globalCoverNode04855 globalCoverNode04856

theorem globalCoverNode04858 : (⟨(-1 / 2), (-1 / 4), (1 / 2), 1⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 4) globalCoverNode04854 globalCoverNode04857

theorem globalCoverNode04859 : (⟨(-1 / 4), (-1 / 8), (1 / 2), (5 / 8)⟩ : Rectangle).Covered :=
  globalBox2432 globalRepelling1095

theorem globalCoverNode04860 : (⟨(-1 / 4), (-3 / 16), (5 / 8), (3 / 4)⟩ : Rectangle).Covered :=
  globalBox2433 globalEscape1271

theorem globalCoverNode04861 : (⟨(-3 / 16), (-1 / 8), (5 / 8), (3 / 4)⟩ : Rectangle).Covered :=
  globalBox2434 globalEscape1272

theorem globalCoverNode04862 : (⟨(-1 / 4), (-1 / 8), (5 / 8), (3 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-3 / 16) globalCoverNode04860 globalCoverNode04861

theorem globalCoverNode04863 : (⟨(-1 / 4), (-1 / 8), (1 / 2), (3 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (5 / 8) globalCoverNode04859 globalCoverNode04862

end Submission.Obl.characteristic_ray_cover_second_quadrant.GlobalParameterCover
