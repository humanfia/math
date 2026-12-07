import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_second_quadrant.GlobalCoverGlue009

open Submission.Obl.relative_characteristic_wake
open Submission.Obl.localized_attachment_neutral_data

namespace Submission.Obl.characteristic_ray_cover_second_quadrant.GlobalParameterCover

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalCoverNode02560 : (⟨(-5 / 4), (-159 / 128), (21 / 128), (11 / 64)⟩ : Rectangle).Covered :=
  globalBox1283 globalRepelling0616

theorem globalCoverNode02561 : (⟨(-5 / 4), (-159 / 128), (5 / 32), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (21 / 128) globalCoverNode02559 globalCoverNode02560

theorem globalCoverNode02562 : (⟨(-159 / 128), (-317 / 256), (5 / 32), (41 / 256)⟩ : Rectangle).Covered :=
  globalBox1284 globalEscape0630

theorem globalCoverNode02563 : (⟨(-159 / 128), (-317 / 256), (41 / 256), (21 / 128)⟩ : Rectangle).Covered :=
  globalBox1285 globalEscape0631

theorem globalCoverNode02564 : (⟨(-159 / 128), (-317 / 256), (5 / 32), (21 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (41 / 256) globalCoverNode02562 globalCoverNode02563

theorem globalCoverNode02565 : (⟨(-317 / 256), (-79 / 64), (5 / 32), (41 / 256)⟩ : Rectangle).Covered :=
  globalBox1286 globalEscape0632

theorem globalCoverNode02566 : (⟨(-317 / 256), (-79 / 64), (41 / 256), (21 / 128)⟩ : Rectangle).Covered :=
  globalBox1287 globalEscape0633

theorem globalCoverNode02567 : (⟨(-317 / 256), (-79 / 64), (5 / 32), (21 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (41 / 256) globalCoverNode02565 globalCoverNode02566

theorem globalCoverNode02568 : (⟨(-159 / 128), (-79 / 64), (5 / 32), (21 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-317 / 256) globalCoverNode02564 globalCoverNode02567

theorem globalCoverNode02569 : (⟨(-159 / 128), (-79 / 64), (21 / 128), (11 / 64)⟩ : Rectangle).Covered :=
  globalBox1288 globalRepelling0617

theorem globalCoverNode02570 : (⟨(-159 / 128), (-79 / 64), (5 / 32), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (21 / 128) globalCoverNode02568 globalCoverNode02569

theorem globalCoverNode02571 : (⟨(-5 / 4), (-79 / 64), (5 / 32), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-159 / 128) globalCoverNode02561 globalCoverNode02570

theorem globalCoverNode02572 : (⟨(-5 / 4), (-79 / 64), (11 / 64), (3 / 16)⟩ : Rectangle).Covered :=
  globalBox1289 globalRepelling0618

theorem globalCoverNode02573 : (⟨(-5 / 4), (-79 / 64), (5 / 32), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (11 / 64) globalCoverNode02571 globalCoverNode02572

theorem globalCoverNode02574 : (⟨(-79 / 64), (-315 / 256), (5 / 32), (41 / 256)⟩ : Rectangle).Covered :=
  globalBox1290 globalEscape0634

theorem globalCoverNode02575 : (⟨(-79 / 64), (-315 / 256), (41 / 256), (21 / 128)⟩ : Rectangle).Covered :=
  globalBox1291 globalEscape0635

theorem globalCoverNode02576 : (⟨(-79 / 64), (-315 / 256), (5 / 32), (21 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (41 / 256) globalCoverNode02574 globalCoverNode02575

theorem globalCoverNode02577 : (⟨(-315 / 256), (-157 / 128), (5 / 32), (41 / 256)⟩ : Rectangle).Covered :=
  globalBox1292 globalEscape0636

theorem globalCoverNode02578 : (⟨(-315 / 256), (-157 / 128), (41 / 256), (21 / 128)⟩ : Rectangle).Covered :=
  globalBox1293 globalEscape0637

theorem globalCoverNode02579 : (⟨(-315 / 256), (-157 / 128), (5 / 32), (21 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (41 / 256) globalCoverNode02577 globalCoverNode02578

theorem globalCoverNode02580 : (⟨(-79 / 64), (-157 / 128), (5 / 32), (21 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-315 / 256) globalCoverNode02576 globalCoverNode02579

theorem globalCoverNode02581 : (⟨(-79 / 64), (-157 / 128), (21 / 128), (11 / 64)⟩ : Rectangle).Covered :=
  globalBox1294 globalRepelling0619

theorem globalCoverNode02582 : (⟨(-79 / 64), (-157 / 128), (5 / 32), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (21 / 128) globalCoverNode02580 globalCoverNode02581

theorem globalCoverNode02583 : (⟨(-157 / 128), (-313 / 256), (5 / 32), (41 / 256)⟩ : Rectangle).Covered :=
  globalBox1295 globalEscape0638

theorem globalCoverNode02584 : (⟨(-157 / 128), (-313 / 256), (41 / 256), (21 / 128)⟩ : Rectangle).Covered :=
  globalBox1296 globalEscape0639

theorem globalCoverNode02585 : (⟨(-157 / 128), (-313 / 256), (5 / 32), (21 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (41 / 256) globalCoverNode02583 globalCoverNode02584

theorem globalCoverNode02586 : (⟨(-313 / 256), (-39 / 32), (5 / 32), (41 / 256)⟩ : Rectangle).Covered :=
  globalBox1297 globalEscape0640

theorem globalCoverNode02587 : (⟨(-313 / 256), (-39 / 32), (41 / 256), (21 / 128)⟩ : Rectangle).Covered :=
  globalBox1298 globalEscape0641

theorem globalCoverNode02588 : (⟨(-313 / 256), (-39 / 32), (5 / 32), (21 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (41 / 256) globalCoverNode02586 globalCoverNode02587

theorem globalCoverNode02589 : (⟨(-157 / 128), (-39 / 32), (5 / 32), (21 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-313 / 256) globalCoverNode02585 globalCoverNode02588

theorem globalCoverNode02590 : (⟨(-157 / 128), (-39 / 32), (21 / 128), (11 / 64)⟩ : Rectangle).Covered :=
  globalBox1299 globalRepelling0620

theorem globalCoverNode02591 : (⟨(-157 / 128), (-39 / 32), (5 / 32), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (21 / 128) globalCoverNode02589 globalCoverNode02590

theorem globalCoverNode02592 : (⟨(-79 / 64), (-39 / 32), (5 / 32), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-157 / 128) globalCoverNode02582 globalCoverNode02591

theorem globalCoverNode02593 : (⟨(-79 / 64), (-39 / 32), (11 / 64), (3 / 16)⟩ : Rectangle).Covered :=
  globalBox1300 globalRepelling0621

theorem globalCoverNode02594 : (⟨(-79 / 64), (-39 / 32), (5 / 32), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (11 / 64) globalCoverNode02592 globalCoverNode02593

theorem globalCoverNode02595 : (⟨(-5 / 4), (-39 / 32), (5 / 32), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-79 / 64) globalCoverNode02573 globalCoverNode02594

theorem globalCoverNode02596 : (⟨(-5 / 4), (-39 / 32), (1 / 8), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (5 / 32) globalCoverNode02552 globalCoverNode02595

theorem globalCoverNode02597 : (⟨(-39 / 32), (-77 / 64), (1 / 8), (9 / 64)⟩ : Rectangle).Covered :=
  globalBox1301 globalRepelling0622

theorem globalCoverNode02598 : (⟨(-39 / 32), (-155 / 128), (9 / 64), (19 / 128)⟩ : Rectangle).Covered :=
  globalBox1302 globalRepelling0623

theorem globalCoverNode02599 : (⟨(-39 / 32), (-311 / 256), (19 / 128), (39 / 256)⟩ : Rectangle).Covered :=
  globalBox1303 globalEscape0642

theorem globalCoverNode02600 : (⟨(-39 / 32), (-311 / 256), (39 / 256), (5 / 32)⟩ : Rectangle).Covered :=
  globalBox1304 globalEscape0643

theorem globalCoverNode02601 : (⟨(-39 / 32), (-311 / 256), (19 / 128), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (39 / 256) globalCoverNode02599 globalCoverNode02600

theorem globalCoverNode02602 : (⟨(-311 / 256), (-155 / 128), (19 / 128), (39 / 256)⟩ : Rectangle).Covered :=
  globalBox1305 globalEscape0644

theorem globalCoverNode02603 : (⟨(-311 / 256), (-155 / 128), (39 / 256), (5 / 32)⟩ : Rectangle).Covered :=
  globalBox1306 globalEscape0645

theorem globalCoverNode02604 : (⟨(-311 / 256), (-155 / 128), (19 / 128), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (39 / 256) globalCoverNode02602 globalCoverNode02603

theorem globalCoverNode02605 : (⟨(-39 / 32), (-155 / 128), (19 / 128), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-311 / 256) globalCoverNode02601 globalCoverNode02604

theorem globalCoverNode02606 : (⟨(-39 / 32), (-155 / 128), (9 / 64), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (19 / 128) globalCoverNode02598 globalCoverNode02605

theorem globalCoverNode02607 : (⟨(-155 / 128), (-77 / 64), (9 / 64), (19 / 128)⟩ : Rectangle).Covered :=
  globalBox1307 globalRepelling0624

theorem globalCoverNode02608 : (⟨(-155 / 128), (-309 / 256), (19 / 128), (39 / 256)⟩ : Rectangle).Covered :=
  globalBox1308 globalEscape0646

theorem globalCoverNode02609 : (⟨(-155 / 128), (-309 / 256), (39 / 256), (5 / 32)⟩ : Rectangle).Covered :=
  globalBox1309 globalEscape0647

theorem globalCoverNode02610 : (⟨(-155 / 128), (-309 / 256), (19 / 128), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (39 / 256) globalCoverNode02608 globalCoverNode02609

theorem globalCoverNode02611 : (⟨(-309 / 256), (-77 / 64), (19 / 128), (39 / 256)⟩ : Rectangle).Covered :=
  globalBox1310 globalEscape0648

theorem globalCoverNode02612 : (⟨(-309 / 256), (-77 / 64), (39 / 256), (5 / 32)⟩ : Rectangle).Covered :=
  globalBox1311 globalEscape0649

theorem globalCoverNode02613 : (⟨(-309 / 256), (-77 / 64), (19 / 128), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (39 / 256) globalCoverNode02611 globalCoverNode02612

theorem globalCoverNode02614 : (⟨(-155 / 128), (-77 / 64), (19 / 128), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-309 / 256) globalCoverNode02610 globalCoverNode02613

theorem globalCoverNode02615 : (⟨(-155 / 128), (-77 / 64), (9 / 64), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (19 / 128) globalCoverNode02607 globalCoverNode02614

theorem globalCoverNode02616 : (⟨(-39 / 32), (-77 / 64), (9 / 64), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-155 / 128) globalCoverNode02606 globalCoverNode02615

theorem globalCoverNode02617 : (⟨(-39 / 32), (-77 / 64), (1 / 8), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (9 / 64) globalCoverNode02597 globalCoverNode02616

theorem globalCoverNode02618 : (⟨(-77 / 64), (-19 / 16), (1 / 8), (9 / 64)⟩ : Rectangle).Covered :=
  globalBox1312 globalRepelling0625

theorem globalCoverNode02619 : (⟨(-77 / 64), (-153 / 128), (9 / 64), (19 / 128)⟩ : Rectangle).Covered :=
  globalBox1313 globalRepelling0626

theorem globalCoverNode02620 : (⟨(-77 / 64), (-307 / 256), (19 / 128), (39 / 256)⟩ : Rectangle).Covered :=
  globalBox1314 globalEscape0650

theorem globalCoverNode02621 : (⟨(-77 / 64), (-615 / 512), (39 / 256), (5 / 32)⟩ : Rectangle).Covered :=
  globalBox1315 globalEscape0651

theorem globalCoverNode02622 : (⟨(-615 / 512), (-307 / 256), (39 / 256), (5 / 32)⟩ : Rectangle).Covered :=
  globalBox1316 globalEscape0652

theorem globalCoverNode02623 : (⟨(-77 / 64), (-307 / 256), (39 / 256), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-615 / 512) globalCoverNode02621 globalCoverNode02622

theorem globalCoverNode02624 : (⟨(-77 / 64), (-307 / 256), (19 / 128), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (39 / 256) globalCoverNode02620 globalCoverNode02623

theorem globalCoverNode02625 : (⟨(-307 / 256), (-153 / 128), (19 / 128), (39 / 256)⟩ : Rectangle).Covered :=
  globalBox1317 globalRepelling0627

theorem globalCoverNode02626 : (⟨(-307 / 256), (-153 / 128), (39 / 256), (5 / 32)⟩ : Rectangle).Covered :=
  globalBox1318 globalRepelling0628

theorem globalCoverNode02627 : (⟨(-307 / 256), (-153 / 128), (19 / 128), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (39 / 256) globalCoverNode02625 globalCoverNode02626

theorem globalCoverNode02628 : (⟨(-77 / 64), (-153 / 128), (19 / 128), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-307 / 256) globalCoverNode02624 globalCoverNode02627

theorem globalCoverNode02629 : (⟨(-77 / 64), (-153 / 128), (9 / 64), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (19 / 128) globalCoverNode02619 globalCoverNode02628

theorem globalCoverNode02630 : (⟨(-153 / 128), (-19 / 16), (9 / 64), (19 / 128)⟩ : Rectangle).Covered :=
  globalBox1319 globalRepelling0629

theorem globalCoverNode02631 : (⟨(-153 / 128), (-305 / 256), (19 / 128), (39 / 256)⟩ : Rectangle).Covered :=
  globalBox1320 globalRepelling0630

theorem globalCoverNode02632 : (⟨(-153 / 128), (-305 / 256), (39 / 256), (5 / 32)⟩ : Rectangle).Covered :=
  globalBox1321 globalRepelling0631

theorem globalCoverNode02633 : (⟨(-153 / 128), (-305 / 256), (19 / 128), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (39 / 256) globalCoverNode02631 globalCoverNode02632

theorem globalCoverNode02634 : (⟨(-305 / 256), (-19 / 16), (19 / 128), (39 / 256)⟩ : Rectangle).Covered :=
  globalBox1322 globalRepelling0632

theorem globalCoverNode02635 : (⟨(-305 / 256), (-19 / 16), (39 / 256), (5 / 32)⟩ : Rectangle).Covered :=
  globalBox1323 globalRepelling0633

theorem globalCoverNode02636 : (⟨(-305 / 256), (-19 / 16), (19 / 128), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (39 / 256) globalCoverNode02634 globalCoverNode02635

theorem globalCoverNode02637 : (⟨(-153 / 128), (-19 / 16), (19 / 128), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-305 / 256) globalCoverNode02633 globalCoverNode02636

theorem globalCoverNode02638 : (⟨(-153 / 128), (-19 / 16), (9 / 64), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (19 / 128) globalCoverNode02630 globalCoverNode02637

theorem globalCoverNode02639 : (⟨(-77 / 64), (-19 / 16), (9 / 64), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-153 / 128) globalCoverNode02629 globalCoverNode02638

theorem globalCoverNode02640 : (⟨(-77 / 64), (-19 / 16), (1 / 8), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (9 / 64) globalCoverNode02618 globalCoverNode02639

theorem globalCoverNode02641 : (⟨(-39 / 32), (-19 / 16), (1 / 8), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-77 / 64) globalCoverNode02617 globalCoverNode02640

theorem globalCoverNode02642 : (⟨(-39 / 32), (-311 / 256), (5 / 32), (41 / 256)⟩ : Rectangle).Covered :=
  globalBox1324 globalEscape0653

theorem globalCoverNode02643 : (⟨(-39 / 32), (-311 / 256), (41 / 256), (21 / 128)⟩ : Rectangle).Covered :=
  globalBox1325 globalEscape0654

theorem globalCoverNode02644 : (⟨(-39 / 32), (-311 / 256), (5 / 32), (21 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (41 / 256) globalCoverNode02642 globalCoverNode02643

theorem globalCoverNode02645 : (⟨(-311 / 256), (-155 / 128), (5 / 32), (41 / 256)⟩ : Rectangle).Covered :=
  globalBox1326 globalEscape0655

theorem globalCoverNode02646 : (⟨(-311 / 256), (-155 / 128), (41 / 256), (21 / 128)⟩ : Rectangle).Covered :=
  globalBox1327 globalRepelling0634

theorem globalCoverNode02647 : (⟨(-311 / 256), (-155 / 128), (5 / 32), (21 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (41 / 256) globalCoverNode02645 globalCoverNode02646

theorem globalCoverNode02648 : (⟨(-39 / 32), (-155 / 128), (5 / 32), (21 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-311 / 256) globalCoverNode02644 globalCoverNode02647

theorem globalCoverNode02649 : (⟨(-39 / 32), (-155 / 128), (21 / 128), (11 / 64)⟩ : Rectangle).Covered :=
  globalBox1328 globalRepelling0635

theorem globalCoverNode02650 : (⟨(-39 / 32), (-155 / 128), (5 / 32), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (21 / 128) globalCoverNode02648 globalCoverNode02649

theorem globalCoverNode02651 : (⟨(-155 / 128), (-619 / 512), (5 / 32), (41 / 256)⟩ : Rectangle).Covered :=
  globalBox1329 globalEscape0656

theorem globalCoverNode02652 : (⟨(-619 / 512), (-309 / 256), (5 / 32), (41 / 256)⟩ : Rectangle).Covered :=
  globalBox1330 globalEscape0657

theorem globalCoverNode02653 : (⟨(-155 / 128), (-309 / 256), (5 / 32), (41 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-619 / 512) globalCoverNode02651 globalCoverNode02652

theorem globalCoverNode02654 : (⟨(-155 / 128), (-309 / 256), (41 / 256), (21 / 128)⟩ : Rectangle).Covered :=
  globalBox1331 globalRepelling0636

theorem globalCoverNode02655 : (⟨(-155 / 128), (-309 / 256), (5 / 32), (21 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (41 / 256) globalCoverNode02653 globalCoverNode02654

theorem globalCoverNode02656 : (⟨(-309 / 256), (-617 / 512), (5 / 32), (41 / 256)⟩ : Rectangle).Covered :=
  globalBox1332 globalEscape0658

theorem globalCoverNode02657 : (⟨(-617 / 512), (-77 / 64), (5 / 32), (41 / 256)⟩ : Rectangle).Covered :=
  globalBox1333 globalEscape0659

theorem globalCoverNode02658 : (⟨(-309 / 256), (-77 / 64), (5 / 32), (41 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-617 / 512) globalCoverNode02656 globalCoverNode02657

theorem globalCoverNode02659 : (⟨(-309 / 256), (-617 / 512), (41 / 256), (21 / 128)⟩ : Rectangle).Covered :=
  globalBox1334 globalEscape0660

theorem globalCoverNode02660 : (⟨(-617 / 512), (-77 / 64), (41 / 256), (21 / 128)⟩ : Rectangle).Covered :=
  globalBox1335 globalEscape0661

theorem globalCoverNode02661 : (⟨(-309 / 256), (-77 / 64), (41 / 256), (21 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-617 / 512) globalCoverNode02659 globalCoverNode02660

theorem globalCoverNode02662 : (⟨(-309 / 256), (-77 / 64), (5 / 32), (21 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (41 / 256) globalCoverNode02658 globalCoverNode02661

theorem globalCoverNode02663 : (⟨(-155 / 128), (-77 / 64), (5 / 32), (21 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-309 / 256) globalCoverNode02655 globalCoverNode02662

theorem globalCoverNode02664 : (⟨(-155 / 128), (-77 / 64), (21 / 128), (11 / 64)⟩ : Rectangle).Covered :=
  globalBox1336 globalRepelling0637

theorem globalCoverNode02665 : (⟨(-155 / 128), (-77 / 64), (5 / 32), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (21 / 128) globalCoverNode02663 globalCoverNode02664

theorem globalCoverNode02666 : (⟨(-39 / 32), (-77 / 64), (5 / 32), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-155 / 128) globalCoverNode02650 globalCoverNode02665

theorem globalCoverNode02667 : (⟨(-39 / 32), (-155 / 128), (11 / 64), (23 / 128)⟩ : Rectangle).Covered :=
  globalBox1337 globalRepelling0638

theorem globalCoverNode02668 : (⟨(-39 / 32), (-155 / 128), (23 / 128), (3 / 16)⟩ : Rectangle).Covered :=
  globalBox1338 globalRepelling0639

theorem globalCoverNode02669 : (⟨(-39 / 32), (-155 / 128), (11 / 64), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (23 / 128) globalCoverNode02667 globalCoverNode02668

theorem globalCoverNode02670 : (⟨(-155 / 128), (-77 / 64), (11 / 64), (23 / 128)⟩ : Rectangle).Covered :=
  globalBox1339 globalRepelling0640

theorem globalCoverNode02671 : (⟨(-155 / 128), (-77 / 64), (23 / 128), (3 / 16)⟩ : Rectangle).Covered :=
  globalBox1340 globalRepelling0641

theorem globalCoverNode02672 : (⟨(-155 / 128), (-77 / 64), (11 / 64), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (23 / 128) globalCoverNode02670 globalCoverNode02671

theorem globalCoverNode02673 : (⟨(-39 / 32), (-77 / 64), (11 / 64), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-155 / 128) globalCoverNode02669 globalCoverNode02672

theorem globalCoverNode02674 : (⟨(-39 / 32), (-77 / 64), (5 / 32), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (11 / 64) globalCoverNode02666 globalCoverNode02673

theorem globalCoverNode02675 : (⟨(-77 / 64), (-615 / 512), (5 / 32), (41 / 256)⟩ : Rectangle).Covered :=
  globalBox1341 globalEscape0662

theorem globalCoverNode02676 : (⟨(-615 / 512), (-307 / 256), (5 / 32), (41 / 256)⟩ : Rectangle).Covered :=
  globalBox1342 globalEscape0663

theorem globalCoverNode02677 : (⟨(-77 / 64), (-307 / 256), (5 / 32), (41 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-615 / 512) globalCoverNode02675 globalCoverNode02676

theorem globalCoverNode02678 : (⟨(-77 / 64), (-615 / 512), (41 / 256), (83 / 512)⟩ : Rectangle).Covered :=
  globalBox1343 globalEscape0664

theorem globalCoverNode02679 : (⟨(-77 / 64), (-615 / 512), (83 / 512), (21 / 128)⟩ : Rectangle).Covered :=
  globalBox1344 globalEscape0665

theorem globalCoverNode02680 : (⟨(-77 / 64), (-615 / 512), (41 / 256), (21 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (83 / 512) globalCoverNode02678 globalCoverNode02679

theorem globalCoverNode02681 : (⟨(-615 / 512), (-307 / 256), (41 / 256), (83 / 512)⟩ : Rectangle).Covered :=
  globalBox1345 globalEscape0666

theorem globalCoverNode02682 : (⟨(-615 / 512), (-307 / 256), (83 / 512), (21 / 128)⟩ : Rectangle).Covered :=
  globalBox1346 globalEscape0667

theorem globalCoverNode02683 : (⟨(-615 / 512), (-307 / 256), (41 / 256), (21 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (83 / 512) globalCoverNode02681 globalCoverNode02682

theorem globalCoverNode02684 : (⟨(-77 / 64), (-307 / 256), (41 / 256), (21 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-615 / 512) globalCoverNode02680 globalCoverNode02683

theorem globalCoverNode02685 : (⟨(-77 / 64), (-307 / 256), (5 / 32), (21 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (41 / 256) globalCoverNode02677 globalCoverNode02684

theorem globalCoverNode02686 : (⟨(-307 / 256), (-613 / 512), (5 / 32), (81 / 512)⟩ : Rectangle).Covered :=
  globalBox1347 globalEscape0668

theorem globalCoverNode02687 : (⟨(-307 / 256), (-613 / 512), (81 / 512), (41 / 256)⟩ : Rectangle).Covered :=
  globalBox1348 globalEscape0669

theorem globalCoverNode02688 : (⟨(-307 / 256), (-613 / 512), (5 / 32), (41 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (81 / 512) globalCoverNode02686 globalCoverNode02687

theorem globalCoverNode02689 : (⟨(-613 / 512), (-153 / 128), (5 / 32), (81 / 512)⟩ : Rectangle).Covered :=
  globalBox1349 globalEscape0670

theorem globalCoverNode02690 : (⟨(-613 / 512), (-153 / 128), (81 / 512), (41 / 256)⟩ : Rectangle).Covered :=
  globalBox1350 globalEscape0671

theorem globalCoverNode02691 : (⟨(-613 / 512), (-153 / 128), (5 / 32), (41 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (81 / 512) globalCoverNode02689 globalCoverNode02690

theorem globalCoverNode02692 : (⟨(-307 / 256), (-153 / 128), (5 / 32), (41 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-613 / 512) globalCoverNode02688 globalCoverNode02691

theorem globalCoverNode02693 : (⟨(-307 / 256), (-613 / 512), (41 / 256), (83 / 512)⟩ : Rectangle).Covered :=
  globalBox1351 globalEscape0672

theorem globalCoverNode02694 : (⟨(-307 / 256), (-613 / 512), (83 / 512), (21 / 128)⟩ : Rectangle).Covered :=
  globalBox1352 globalEscape0673

theorem globalCoverNode02695 : (⟨(-307 / 256), (-613 / 512), (41 / 256), (21 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (83 / 512) globalCoverNode02693 globalCoverNode02694

theorem globalCoverNode02696 : (⟨(-613 / 512), (-153 / 128), (41 / 256), (83 / 512)⟩ : Rectangle).Covered :=
  globalBox1353 globalEscape0674

theorem globalCoverNode02697 : (⟨(-613 / 512), (-153 / 128), (83 / 512), (21 / 128)⟩ : Rectangle).Covered :=
  globalBox1354 globalEscape0675

theorem globalCoverNode02698 : (⟨(-613 / 512), (-153 / 128), (41 / 256), (21 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (83 / 512) globalCoverNode02696 globalCoverNode02697

theorem globalCoverNode02699 : (⟨(-307 / 256), (-153 / 128), (41 / 256), (21 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-613 / 512) globalCoverNode02695 globalCoverNode02698

theorem globalCoverNode02700 : (⟨(-307 / 256), (-153 / 128), (5 / 32), (21 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (41 / 256) globalCoverNode02692 globalCoverNode02699

theorem globalCoverNode02701 : (⟨(-77 / 64), (-153 / 128), (5 / 32), (21 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-307 / 256) globalCoverNode02685 globalCoverNode02700

theorem globalCoverNode02702 : (⟨(-77 / 64), (-307 / 256), (21 / 128), (43 / 256)⟩ : Rectangle).Covered :=
  globalBox1355 globalRepelling0642

theorem globalCoverNode02703 : (⟨(-77 / 64), (-307 / 256), (43 / 256), (11 / 64)⟩ : Rectangle).Covered :=
  globalBox1356 globalRepelling0643

theorem globalCoverNode02704 : (⟨(-77 / 64), (-307 / 256), (21 / 128), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (43 / 256) globalCoverNode02702 globalCoverNode02703

theorem globalCoverNode02705 : (⟨(-307 / 256), (-153 / 128), (21 / 128), (43 / 256)⟩ : Rectangle).Covered :=
  globalBox1357 globalRepelling0644

theorem globalCoverNode02706 : (⟨(-307 / 256), (-153 / 128), (43 / 256), (11 / 64)⟩ : Rectangle).Covered :=
  globalBox1358 globalRepelling0645

theorem globalCoverNode02707 : (⟨(-307 / 256), (-153 / 128), (21 / 128), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (43 / 256) globalCoverNode02705 globalCoverNode02706

theorem globalCoverNode02708 : (⟨(-77 / 64), (-153 / 128), (21 / 128), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-307 / 256) globalCoverNode02704 globalCoverNode02707

theorem globalCoverNode02709 : (⟨(-77 / 64), (-153 / 128), (5 / 32), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (21 / 128) globalCoverNode02701 globalCoverNode02708

theorem globalCoverNode02710 : (⟨(-153 / 128), (-611 / 512), (5 / 32), (81 / 512)⟩ : Rectangle).Covered :=
  globalBox1359 globalEscape0676

theorem globalCoverNode02711 : (⟨(-153 / 128), (-611 / 512), (81 / 512), (41 / 256)⟩ : Rectangle).Covered :=
  globalBox1360 globalEscape0677

theorem globalCoverNode02712 : (⟨(-153 / 128), (-611 / 512), (5 / 32), (41 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (81 / 512) globalCoverNode02710 globalCoverNode02711

theorem globalCoverNode02713 : (⟨(-611 / 512), (-305 / 256), (5 / 32), (81 / 512)⟩ : Rectangle).Covered :=
  globalBox1361 globalEscape0678

theorem globalCoverNode02714 : (⟨(-611 / 512), (-305 / 256), (81 / 512), (41 / 256)⟩ : Rectangle).Covered :=
  globalBox1362 globalEscape0679

theorem globalCoverNode02715 : (⟨(-611 / 512), (-305 / 256), (5 / 32), (41 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (81 / 512) globalCoverNode02713 globalCoverNode02714

theorem globalCoverNode02716 : (⟨(-153 / 128), (-305 / 256), (5 / 32), (41 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-611 / 512) globalCoverNode02712 globalCoverNode02715

theorem globalCoverNode02717 : (⟨(-153 / 128), (-611 / 512), (41 / 256), (83 / 512)⟩ : Rectangle).Covered :=
  globalBox1363 globalEscape0680

theorem globalCoverNode02718 : (⟨(-153 / 128), (-611 / 512), (83 / 512), (21 / 128)⟩ : Rectangle).Covered :=
  globalBox1364 globalEscape0681

theorem globalCoverNode02719 : (⟨(-153 / 128), (-611 / 512), (41 / 256), (21 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (83 / 512) globalCoverNode02717 globalCoverNode02718

theorem globalCoverNode02720 : (⟨(-611 / 512), (-305 / 256), (41 / 256), (83 / 512)⟩ : Rectangle).Covered :=
  globalBox1365 globalEscape0682

theorem globalCoverNode02721 : (⟨(-611 / 512), (-1221 / 1024), (83 / 512), (21 / 128)⟩ : Rectangle).Covered :=
  globalBox1366 globalEscape0683

theorem globalCoverNode02722 : (⟨(-1221 / 1024), (-305 / 256), (83 / 512), (21 / 128)⟩ : Rectangle).Covered :=
  globalBox1367 globalEscape0684

theorem globalCoverNode02723 : (⟨(-611 / 512), (-305 / 256), (83 / 512), (21 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1221 / 1024) globalCoverNode02721 globalCoverNode02722

theorem globalCoverNode02724 : (⟨(-611 / 512), (-305 / 256), (41 / 256), (21 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (83 / 512) globalCoverNode02720 globalCoverNode02723

theorem globalCoverNode02725 : (⟨(-153 / 128), (-305 / 256), (41 / 256), (21 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-611 / 512) globalCoverNode02719 globalCoverNode02724

theorem globalCoverNode02726 : (⟨(-153 / 128), (-305 / 256), (5 / 32), (21 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (41 / 256) globalCoverNode02716 globalCoverNode02725

theorem globalCoverNode02727 : (⟨(-305 / 256), (-609 / 512), (5 / 32), (81 / 512)⟩ : Rectangle).Covered :=
  globalBox1368 globalEscape0685

theorem globalCoverNode02728 : (⟨(-305 / 256), (-609 / 512), (81 / 512), (41 / 256)⟩ : Rectangle).Covered :=
  globalBox1369 globalEscape0686

theorem globalCoverNode02729 : (⟨(-305 / 256), (-609 / 512), (5 / 32), (41 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (81 / 512) globalCoverNode02727 globalCoverNode02728

theorem globalCoverNode02730 : (⟨(-609 / 512), (-19 / 16), (5 / 32), (81 / 512)⟩ : Rectangle).Covered :=
  globalBox1370 globalEscape0687

theorem globalCoverNode02731 : (⟨(-609 / 512), (-19 / 16), (81 / 512), (41 / 256)⟩ : Rectangle).Covered :=
  globalBox1371 globalEscape0688

theorem globalCoverNode02732 : (⟨(-609 / 512), (-19 / 16), (5 / 32), (41 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (81 / 512) globalCoverNode02730 globalCoverNode02731

theorem globalCoverNode02733 : (⟨(-305 / 256), (-19 / 16), (5 / 32), (41 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-609 / 512) globalCoverNode02729 globalCoverNode02732

theorem globalCoverNode02734 : (⟨(-305 / 256), (-609 / 512), (41 / 256), (83 / 512)⟩ : Rectangle).Covered :=
  globalBox1372 globalEscape0689

theorem globalCoverNode02735 : (⟨(-305 / 256), (-1219 / 1024), (83 / 512), (21 / 128)⟩ : Rectangle).Covered :=
  globalBox1373 globalEscape0690

theorem globalCoverNode02736 : (⟨(-1219 / 1024), (-609 / 512), (83 / 512), (21 / 128)⟩ : Rectangle).Covered :=
  globalBox1374 globalEscape0691

theorem globalCoverNode02737 : (⟨(-305 / 256), (-609 / 512), (83 / 512), (21 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1219 / 1024) globalCoverNode02735 globalCoverNode02736

theorem globalCoverNode02738 : (⟨(-305 / 256), (-609 / 512), (41 / 256), (21 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (83 / 512) globalCoverNode02734 globalCoverNode02737

theorem globalCoverNode02739 : (⟨(-609 / 512), (-19 / 16), (41 / 256), (83 / 512)⟩ : Rectangle).Covered :=
  globalBox1375 globalEscape0692

theorem globalCoverNode02740 : (⟨(-609 / 512), (-1217 / 1024), (83 / 512), (21 / 128)⟩ : Rectangle).Covered :=
  globalBox1376 globalEscape0693

theorem globalCoverNode02741 : (⟨(-1217 / 1024), (-19 / 16), (83 / 512), (21 / 128)⟩ : Rectangle).Covered :=
  globalBox1377 globalEscape0694

theorem globalCoverNode02742 : (⟨(-609 / 512), (-19 / 16), (83 / 512), (21 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1217 / 1024) globalCoverNode02740 globalCoverNode02741

theorem globalCoverNode02743 : (⟨(-609 / 512), (-19 / 16), (41 / 256), (21 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (83 / 512) globalCoverNode02739 globalCoverNode02742

theorem globalCoverNode02744 : (⟨(-305 / 256), (-19 / 16), (41 / 256), (21 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-609 / 512) globalCoverNode02738 globalCoverNode02743

theorem globalCoverNode02745 : (⟨(-305 / 256), (-19 / 16), (5 / 32), (21 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (41 / 256) globalCoverNode02733 globalCoverNode02744

theorem globalCoverNode02746 : (⟨(-153 / 128), (-19 / 16), (5 / 32), (21 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-305 / 256) globalCoverNode02726 globalCoverNode02745

theorem globalCoverNode02747 : (⟨(-153 / 128), (-611 / 512), (21 / 128), (85 / 512)⟩ : Rectangle).Covered :=
  globalBox1378 globalRepelling0646

theorem globalCoverNode02748 : (⟨(-153 / 128), (-611 / 512), (85 / 512), (43 / 256)⟩ : Rectangle).Covered :=
  globalBox1379 globalRepelling0647

theorem globalCoverNode02749 : (⟨(-153 / 128), (-611 / 512), (21 / 128), (43 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (85 / 512) globalCoverNode02747 globalCoverNode02748

theorem globalCoverNode02750 : (⟨(-611 / 512), (-305 / 256), (21 / 128), (85 / 512)⟩ : Rectangle).Covered :=
  globalBox1380 globalRepelling0648

theorem globalCoverNode02751 : (⟨(-611 / 512), (-305 / 256), (85 / 512), (43 / 256)⟩ : Rectangle).Covered :=
  globalBox1381 globalRepelling0649

theorem globalCoverNode02752 : (⟨(-611 / 512), (-305 / 256), (21 / 128), (43 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (85 / 512) globalCoverNode02750 globalCoverNode02751

theorem globalCoverNode02753 : (⟨(-153 / 128), (-305 / 256), (21 / 128), (43 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-611 / 512) globalCoverNode02749 globalCoverNode02752

theorem globalCoverNode02754 : (⟨(-153 / 128), (-305 / 256), (43 / 256), (11 / 64)⟩ : Rectangle).Covered :=
  globalBox1382 globalRepelling0650

theorem globalCoverNode02755 : (⟨(-153 / 128), (-305 / 256), (21 / 128), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (43 / 256) globalCoverNode02753 globalCoverNode02754

theorem globalCoverNode02756 : (⟨(-305 / 256), (-1219 / 1024), (21 / 128), (169 / 1024)⟩ : Rectangle).Covered :=
  globalBox1383 globalEscape0695

theorem globalCoverNode02757 : (⟨(-305 / 256), (-1219 / 1024), (169 / 1024), (85 / 512)⟩ : Rectangle).Covered :=
  globalBox1384 globalEscape0696

theorem globalCoverNode02758 : (⟨(-305 / 256), (-1219 / 1024), (21 / 128), (85 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (169 / 1024) globalCoverNode02756 globalCoverNode02757

theorem globalCoverNode02759 : (⟨(-1219 / 1024), (-609 / 512), (21 / 128), (169 / 1024)⟩ : Rectangle).Covered :=
  globalBox1385 globalEscape0697

theorem globalCoverNode02760 : (⟨(-1219 / 1024), (-609 / 512), (169 / 1024), (85 / 512)⟩ : Rectangle).Covered :=
  globalBox1386 globalEscape0698

theorem globalCoverNode02761 : (⟨(-1219 / 1024), (-609 / 512), (21 / 128), (85 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (169 / 1024) globalCoverNode02759 globalCoverNode02760

theorem globalCoverNode02762 : (⟨(-305 / 256), (-609 / 512), (21 / 128), (85 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1219 / 1024) globalCoverNode02758 globalCoverNode02761

theorem globalCoverNode02763 : (⟨(-305 / 256), (-609 / 512), (85 / 512), (43 / 256)⟩ : Rectangle).Covered :=
  globalBox1387 globalRepelling0651

theorem globalCoverNode02764 : (⟨(-305 / 256), (-609 / 512), (21 / 128), (43 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (85 / 512) globalCoverNode02762 globalCoverNode02763

theorem globalCoverNode02765 : (⟨(-609 / 512), (-1217 / 1024), (21 / 128), (169 / 1024)⟩ : Rectangle).Covered :=
  globalBox1388 globalEscape0699

theorem globalCoverNode02766 : (⟨(-609 / 512), (-1217 / 1024), (169 / 1024), (85 / 512)⟩ : Rectangle).Covered :=
  globalBox1389 globalEscape0700

theorem globalCoverNode02767 : (⟨(-609 / 512), (-1217 / 1024), (21 / 128), (85 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (169 / 1024) globalCoverNode02765 globalCoverNode02766

theorem globalCoverNode02768 : (⟨(-1217 / 1024), (-19 / 16), (21 / 128), (169 / 1024)⟩ : Rectangle).Covered :=
  globalBox1390 globalEscape0701

theorem globalCoverNode02769 : (⟨(-1217 / 1024), (-19 / 16), (169 / 1024), (85 / 512)⟩ : Rectangle).Covered :=
  globalBox1391 globalEscape0702

theorem globalCoverNode02770 : (⟨(-1217 / 1024), (-19 / 16), (21 / 128), (85 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (169 / 1024) globalCoverNode02768 globalCoverNode02769

theorem globalCoverNode02771 : (⟨(-609 / 512), (-19 / 16), (21 / 128), (85 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1217 / 1024) globalCoverNode02767 globalCoverNode02770

theorem globalCoverNode02772 : (⟨(-609 / 512), (-1217 / 1024), (85 / 512), (171 / 1024)⟩ : Rectangle).Covered :=
  globalBox1392 globalRepelling0652

theorem globalCoverNode02773 : (⟨(-609 / 512), (-1217 / 1024), (171 / 1024), (43 / 256)⟩ : Rectangle).Covered :=
  globalBox1393 globalRepelling0653

theorem globalCoverNode02774 : (⟨(-609 / 512), (-1217 / 1024), (85 / 512), (43 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (171 / 1024) globalCoverNode02772 globalCoverNode02773

theorem globalCoverNode02775 : (⟨(-1217 / 1024), (-19 / 16), (85 / 512), (171 / 1024)⟩ : Rectangle).Covered :=
  globalBox1394 globalRepelling0654

theorem globalCoverNode02776 : (⟨(-1217 / 1024), (-19 / 16), (171 / 1024), (43 / 256)⟩ : Rectangle).Covered :=
  globalBox1395 globalRepelling0655

theorem globalCoverNode02777 : (⟨(-1217 / 1024), (-19 / 16), (85 / 512), (43 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (171 / 1024) globalCoverNode02775 globalCoverNode02776

theorem globalCoverNode02778 : (⟨(-609 / 512), (-19 / 16), (85 / 512), (43 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1217 / 1024) globalCoverNode02774 globalCoverNode02777

theorem globalCoverNode02779 : (⟨(-609 / 512), (-19 / 16), (21 / 128), (43 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (85 / 512) globalCoverNode02771 globalCoverNode02778

theorem globalCoverNode02780 : (⟨(-305 / 256), (-19 / 16), (21 / 128), (43 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-609 / 512) globalCoverNode02764 globalCoverNode02779

theorem globalCoverNode02781 : (⟨(-305 / 256), (-609 / 512), (43 / 256), (87 / 512)⟩ : Rectangle).Covered :=
  globalBox1396 globalRepelling0656

theorem globalCoverNode02782 : (⟨(-305 / 256), (-609 / 512), (87 / 512), (11 / 64)⟩ : Rectangle).Covered :=
  globalBox1397 globalRepelling0657

theorem globalCoverNode02783 : (⟨(-305 / 256), (-609 / 512), (43 / 256), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (87 / 512) globalCoverNode02781 globalCoverNode02782

theorem globalCoverNode02784 : (⟨(-609 / 512), (-19 / 16), (43 / 256), (87 / 512)⟩ : Rectangle).Covered :=
  globalBox1398 globalRepelling0658

theorem globalCoverNode02785 : (⟨(-609 / 512), (-19 / 16), (87 / 512), (11 / 64)⟩ : Rectangle).Covered :=
  globalBox1399 globalRepelling0659

theorem globalCoverNode02786 : (⟨(-609 / 512), (-19 / 16), (43 / 256), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (87 / 512) globalCoverNode02784 globalCoverNode02785

theorem globalCoverNode02787 : (⟨(-305 / 256), (-19 / 16), (43 / 256), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-609 / 512) globalCoverNode02783 globalCoverNode02786

theorem globalCoverNode02788 : (⟨(-305 / 256), (-19 / 16), (21 / 128), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (43 / 256) globalCoverNode02780 globalCoverNode02787

theorem globalCoverNode02789 : (⟨(-153 / 128), (-19 / 16), (21 / 128), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-305 / 256) globalCoverNode02755 globalCoverNode02788

theorem globalCoverNode02790 : (⟨(-153 / 128), (-19 / 16), (5 / 32), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (21 / 128) globalCoverNode02746 globalCoverNode02789

theorem globalCoverNode02791 : (⟨(-77 / 64), (-19 / 16), (5 / 32), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-153 / 128) globalCoverNode02709 globalCoverNode02790

theorem globalCoverNode02792 : (⟨(-77 / 64), (-307 / 256), (11 / 64), (45 / 256)⟩ : Rectangle).Covered :=
  globalBox1400 globalRepelling0660

theorem globalCoverNode02793 : (⟨(-77 / 64), (-307 / 256), (45 / 256), (23 / 128)⟩ : Rectangle).Covered :=
  globalBox1401 globalRepelling0661

theorem globalCoverNode02794 : (⟨(-77 / 64), (-307 / 256), (11 / 64), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (45 / 256) globalCoverNode02792 globalCoverNode02793

theorem globalCoverNode02795 : (⟨(-307 / 256), (-153 / 128), (11 / 64), (45 / 256)⟩ : Rectangle).Covered :=
  globalBox1402 globalRepelling0662

theorem globalCoverNode02796 : (⟨(-307 / 256), (-153 / 128), (45 / 256), (23 / 128)⟩ : Rectangle).Covered :=
  globalBox1403 globalRepelling0663

theorem globalCoverNode02797 : (⟨(-307 / 256), (-153 / 128), (11 / 64), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (45 / 256) globalCoverNode02795 globalCoverNode02796

theorem globalCoverNode02798 : (⟨(-77 / 64), (-153 / 128), (11 / 64), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-307 / 256) globalCoverNode02794 globalCoverNode02797

theorem globalCoverNode02799 : (⟨(-77 / 64), (-153 / 128), (23 / 128), (3 / 16)⟩ : Rectangle).Covered :=
  globalBox1404 globalRepelling0664

theorem globalCoverNode02800 : (⟨(-77 / 64), (-153 / 128), (11 / 64), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (23 / 128) globalCoverNode02798 globalCoverNode02799

theorem globalCoverNode02801 : (⟨(-153 / 128), (-305 / 256), (11 / 64), (45 / 256)⟩ : Rectangle).Covered :=
  globalBox1405 globalRepelling0665

theorem globalCoverNode02802 : (⟨(-153 / 128), (-305 / 256), (45 / 256), (23 / 128)⟩ : Rectangle).Covered :=
  globalBox1406 globalRepelling0666

theorem globalCoverNode02803 : (⟨(-153 / 128), (-305 / 256), (11 / 64), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (45 / 256) globalCoverNode02801 globalCoverNode02802

theorem globalCoverNode02804 : (⟨(-305 / 256), (-609 / 512), (11 / 64), (89 / 512)⟩ : Rectangle).Covered :=
  globalBox1407 globalRepelling0667

theorem globalCoverNode02805 : (⟨(-305 / 256), (-609 / 512), (89 / 512), (45 / 256)⟩ : Rectangle).Covered :=
  globalBox1408 globalRepelling0668

theorem globalCoverNode02806 : (⟨(-305 / 256), (-609 / 512), (11 / 64), (45 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (89 / 512) globalCoverNode02804 globalCoverNode02805

theorem globalCoverNode02807 : (⟨(-609 / 512), (-19 / 16), (11 / 64), (89 / 512)⟩ : Rectangle).Covered :=
  globalBox1409 globalRepelling0669

theorem globalCoverNode02808 : (⟨(-609 / 512), (-19 / 16), (89 / 512), (45 / 256)⟩ : Rectangle).Covered :=
  globalBox1410 globalRepelling0670

theorem globalCoverNode02809 : (⟨(-609 / 512), (-19 / 16), (11 / 64), (45 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (89 / 512) globalCoverNode02807 globalCoverNode02808

theorem globalCoverNode02810 : (⟨(-305 / 256), (-19 / 16), (11 / 64), (45 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-609 / 512) globalCoverNode02806 globalCoverNode02809

theorem globalCoverNode02811 : (⟨(-305 / 256), (-19 / 16), (45 / 256), (23 / 128)⟩ : Rectangle).Covered :=
  globalBox1411 globalRepelling0671

theorem globalCoverNode02812 : (⟨(-305 / 256), (-19 / 16), (11 / 64), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (45 / 256) globalCoverNode02810 globalCoverNode02811

theorem globalCoverNode02813 : (⟨(-153 / 128), (-19 / 16), (11 / 64), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-305 / 256) globalCoverNode02803 globalCoverNode02812

theorem globalCoverNode02814 : (⟨(-153 / 128), (-19 / 16), (23 / 128), (3 / 16)⟩ : Rectangle).Covered :=
  globalBox1412 globalRepelling0672

theorem globalCoverNode02815 : (⟨(-153 / 128), (-19 / 16), (11 / 64), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (23 / 128) globalCoverNode02813 globalCoverNode02814

end Submission.Obl.characteristic_ray_cover_second_quadrant.GlobalParameterCover
