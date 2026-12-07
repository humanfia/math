import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalBoxBatch029
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalBoxBatch030
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalEscapeBatch014
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalEscapeBatch015
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalRepellingBatch0216
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalRepellingBatch0217
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalRepellingBatch0218
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalRepellingBatch0219
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalRepellingBatch0220
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalRepellingBatch0221
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.RegionGlue028

open Submission.Obl.attachment_periodic_access_height
open Complex Set Filter Topology Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalParameterCover

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalCoverNode07424 : (⟨(81 / 256), (41 / 128), (109 / 128), (55 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (219 / 256) globalCoverNode07422 globalCoverNode07423

theorem globalCoverNode07425 : (⟨(5 / 16), (41 / 128), (109 / 128), (55 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (81 / 256) globalCoverNode07421 globalCoverNode07424

theorem globalCoverNode07426 : (⟨(5 / 16), (41 / 128), (27 / 32), (55 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (109 / 128) globalCoverNode07418 globalCoverNode07425

theorem globalCoverNode07427 : (⟨(41 / 128), (21 / 64), (27 / 32), (109 / 128)⟩ : Rectangle).Covered :=
  globalBox3718 globalRepelling1730

theorem globalCoverNode07428 : (⟨(41 / 128), (21 / 64), (109 / 128), (55 / 64)⟩ : Rectangle).Covered :=
  globalBox3719 globalRepelling1731

theorem globalCoverNode07429 : (⟨(41 / 128), (21 / 64), (27 / 32), (55 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (109 / 128) globalCoverNode07427 globalCoverNode07428

theorem globalCoverNode07430 : (⟨(5 / 16), (21 / 64), (27 / 32), (55 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (41 / 128) globalCoverNode07426 globalCoverNode07429

theorem globalCoverNode07431 : (⟨(5 / 16), (321 / 1024), (55 / 64), (881 / 1024)⟩ : Rectangle).Covered :=
  globalBox3720 globalRepelling1732

theorem globalCoverNode07432 : (⟨(5 / 16), (321 / 1024), (881 / 1024), (441 / 512)⟩ : Rectangle).Covered :=
  globalBox3721 globalRepelling1733

theorem globalCoverNode07433 : (⟨(5 / 16), (321 / 1024), (55 / 64), (441 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (881 / 1024) globalCoverNode07431 globalCoverNode07432

theorem globalCoverNode07434 : (⟨(321 / 1024), (161 / 512), (55 / 64), (881 / 1024)⟩ : Rectangle).Covered :=
  globalBox3722 globalRepelling1734

theorem globalCoverNode07435 : (⟨(321 / 1024), (161 / 512), (881 / 1024), (441 / 512)⟩ : Rectangle).Covered :=
  globalBox3723 globalRepelling1735

theorem globalCoverNode07436 : (⟨(321 / 1024), (161 / 512), (55 / 64), (441 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (881 / 1024) globalCoverNode07434 globalCoverNode07435

theorem globalCoverNode07437 : (⟨(5 / 16), (161 / 512), (55 / 64), (441 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (321 / 1024) globalCoverNode07433 globalCoverNode07436

theorem globalCoverNode07438 : (⟨(5 / 16), (641 / 2048), (441 / 512), (1765 / 2048)⟩ : Rectangle).Covered :=
  globalBox3724 globalRepelling1736

theorem globalCoverNode07439 : (⟨(5 / 16), (641 / 2048), (1765 / 2048), (883 / 1024)⟩ : Rectangle).Covered :=
  globalBox3725 globalRepelling1737

theorem globalCoverNode07440 : (⟨(5 / 16), (641 / 2048), (441 / 512), (883 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1765 / 2048) globalCoverNode07438 globalCoverNode07439

theorem globalCoverNode07441 : (⟨(641 / 2048), (321 / 1024), (441 / 512), (1765 / 2048)⟩ : Rectangle).Covered :=
  globalBox3726 globalRepelling1738

theorem globalCoverNode07442 : (⟨(641 / 2048), (321 / 1024), (1765 / 2048), (883 / 1024)⟩ : Rectangle).Covered :=
  globalBox3727 globalRepelling1739

theorem globalCoverNode07443 : (⟨(641 / 2048), (321 / 1024), (441 / 512), (883 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1765 / 2048) globalCoverNode07441 globalCoverNode07442

theorem globalCoverNode07444 : (⟨(5 / 16), (321 / 1024), (441 / 512), (883 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (641 / 2048) globalCoverNode07440 globalCoverNode07443

theorem globalCoverNode07445 : (⟨(5 / 16), (1281 / 4096), (883 / 1024), (3533 / 4096)⟩ : Rectangle).Covered :=
  globalBox3728 globalEscape1861

theorem globalCoverNode07446 : (⟨(5 / 16), (1281 / 4096), (3533 / 4096), (1767 / 2048)⟩ : Rectangle).Covered :=
  globalBox3729 globalEscape1862

theorem globalCoverNode07447 : (⟨(5 / 16), (1281 / 4096), (883 / 1024), (1767 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3533 / 4096) globalCoverNode07445 globalCoverNode07446

theorem globalCoverNode07448 : (⟨(1281 / 4096), (641 / 2048), (883 / 1024), (3533 / 4096)⟩ : Rectangle).Covered :=
  globalBox3730 globalEscape1863

theorem globalCoverNode07449 : (⟨(1281 / 4096), (641 / 2048), (3533 / 4096), (1767 / 2048)⟩ : Rectangle).Covered :=
  globalBox3731 globalEscape1864

theorem globalCoverNode07450 : (⟨(1281 / 4096), (641 / 2048), (883 / 1024), (1767 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3533 / 4096) globalCoverNode07448 globalCoverNode07449

theorem globalCoverNode07451 : (⟨(5 / 16), (641 / 2048), (883 / 1024), (1767 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1281 / 4096) globalCoverNode07447 globalCoverNode07450

theorem globalCoverNode07452 : (⟨(5 / 16), (1281 / 4096), (1767 / 2048), (221 / 256)⟩ : Rectangle).Covered :=
  globalBox3732 globalEscape1865

theorem globalCoverNode07453 : (⟨(1281 / 4096), (641 / 2048), (1767 / 2048), (221 / 256)⟩ : Rectangle).Covered :=
  globalBox3733 globalEscape1866

theorem globalCoverNode07454 : (⟨(5 / 16), (641 / 2048), (1767 / 2048), (221 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1281 / 4096) globalCoverNode07452 globalCoverNode07453

theorem globalCoverNode07455 : (⟨(5 / 16), (641 / 2048), (883 / 1024), (221 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1767 / 2048) globalCoverNode07451 globalCoverNode07454

theorem globalCoverNode07456 : (⟨(641 / 2048), (321 / 1024), (883 / 1024), (1767 / 2048)⟩ : Rectangle).Covered :=
  globalBox3734 globalRepelling1740

theorem globalCoverNode07457 : (⟨(641 / 2048), (1283 / 4096), (1767 / 2048), (221 / 256)⟩ : Rectangle).Covered :=
  globalBox3735 globalEscape1867

theorem globalCoverNode07458 : (⟨(1283 / 4096), (321 / 1024), (1767 / 2048), (221 / 256)⟩ : Rectangle).Covered :=
  globalBox3736 globalEscape1868

theorem globalCoverNode07459 : (⟨(641 / 2048), (321 / 1024), (1767 / 2048), (221 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1283 / 4096) globalCoverNode07457 globalCoverNode07458

theorem globalCoverNode07460 : (⟨(641 / 2048), (321 / 1024), (883 / 1024), (221 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1767 / 2048) globalCoverNode07456 globalCoverNode07459

theorem globalCoverNode07461 : (⟨(5 / 16), (321 / 1024), (883 / 1024), (221 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (641 / 2048) globalCoverNode07455 globalCoverNode07460

theorem globalCoverNode07462 : (⟨(5 / 16), (321 / 1024), (441 / 512), (221 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (883 / 1024) globalCoverNode07444 globalCoverNode07461

theorem globalCoverNode07463 : (⟨(321 / 1024), (161 / 512), (441 / 512), (883 / 1024)⟩ : Rectangle).Covered :=
  globalBox3737 globalRepelling1741

theorem globalCoverNode07464 : (⟨(321 / 1024), (161 / 512), (883 / 1024), (221 / 256)⟩ : Rectangle).Covered :=
  globalBox3738 globalRepelling1742

theorem globalCoverNode07465 : (⟨(321 / 1024), (161 / 512), (441 / 512), (221 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (883 / 1024) globalCoverNode07463 globalCoverNode07464

theorem globalCoverNode07466 : (⟨(5 / 16), (161 / 512), (441 / 512), (221 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (321 / 1024) globalCoverNode07462 globalCoverNode07465

theorem globalCoverNode07467 : (⟨(5 / 16), (161 / 512), (55 / 64), (221 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (441 / 512) globalCoverNode07437 globalCoverNode07466

theorem globalCoverNode07468 : (⟨(161 / 512), (81 / 256), (55 / 64), (441 / 512)⟩ : Rectangle).Covered :=
  globalBox3739 globalRepelling1743

theorem globalCoverNode07469 : (⟨(161 / 512), (81 / 256), (441 / 512), (221 / 256)⟩ : Rectangle).Covered :=
  globalBox3740 globalRepelling1744

theorem globalCoverNode07470 : (⟨(161 / 512), (81 / 256), (55 / 64), (221 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (441 / 512) globalCoverNode07468 globalCoverNode07469

theorem globalCoverNode07471 : (⟨(5 / 16), (81 / 256), (55 / 64), (221 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (161 / 512) globalCoverNode07467 globalCoverNode07470

theorem globalCoverNode07472 : (⟨(5 / 16), (1281 / 4096), (221 / 256), (1769 / 2048)⟩ : Rectangle).Covered :=
  globalBox3741 globalEscape1869

theorem globalCoverNode07473 : (⟨(1281 / 4096), (641 / 2048), (221 / 256), (1769 / 2048)⟩ : Rectangle).Covered :=
  globalBox3742 globalEscape1870

theorem globalCoverNode07474 : (⟨(5 / 16), (641 / 2048), (221 / 256), (1769 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1281 / 4096) globalCoverNode07472 globalCoverNode07473

theorem globalCoverNode07475 : (⟨(5 / 16), (641 / 2048), (1769 / 2048), (885 / 1024)⟩ : Rectangle).Covered :=
  globalBox3743 globalEscape1871

theorem globalCoverNode07476 : (⟨(5 / 16), (641 / 2048), (221 / 256), (885 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1769 / 2048) globalCoverNode07474 globalCoverNode07475

theorem globalCoverNode07477 : (⟨(641 / 2048), (1283 / 4096), (221 / 256), (1769 / 2048)⟩ : Rectangle).Covered :=
  globalBox3744 globalEscape1872

theorem globalCoverNode07478 : (⟨(1283 / 4096), (321 / 1024), (221 / 256), (1769 / 2048)⟩ : Rectangle).Covered :=
  globalBox3745 globalEscape1873

theorem globalCoverNode07479 : (⟨(641 / 2048), (321 / 1024), (221 / 256), (1769 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1283 / 4096) globalCoverNode07477 globalCoverNode07478

theorem globalCoverNode07480 : (⟨(641 / 2048), (321 / 1024), (1769 / 2048), (885 / 1024)⟩ : Rectangle).Covered :=
  globalBox3746 globalEscape1874

theorem globalCoverNode07481 : (⟨(641 / 2048), (321 / 1024), (221 / 256), (885 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1769 / 2048) globalCoverNode07479 globalCoverNode07480

theorem globalCoverNode07482 : (⟨(5 / 16), (321 / 1024), (221 / 256), (885 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (641 / 2048) globalCoverNode07476 globalCoverNode07481

theorem globalCoverNode07483 : (⟨(5 / 16), (641 / 2048), (885 / 1024), (1771 / 2048)⟩ : Rectangle).Covered :=
  globalBox3747 globalEscape1875

theorem globalCoverNode07484 : (⟨(5 / 16), (641 / 2048), (1771 / 2048), (443 / 512)⟩ : Rectangle).Covered :=
  globalBox3748 globalEscape1876

theorem globalCoverNode07485 : (⟨(5 / 16), (641 / 2048), (885 / 1024), (443 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1771 / 2048) globalCoverNode07483 globalCoverNode07484

theorem globalCoverNode07486 : (⟨(641 / 2048), (321 / 1024), (885 / 1024), (1771 / 2048)⟩ : Rectangle).Covered :=
  globalBox3749 globalEscape1877

theorem globalCoverNode07487 : (⟨(641 / 2048), (321 / 1024), (1771 / 2048), (443 / 512)⟩ : Rectangle).Covered :=
  globalBox3750 globalEscape1878

theorem globalCoverNode07488 : (⟨(641 / 2048), (321 / 1024), (885 / 1024), (443 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1771 / 2048) globalCoverNode07486 globalCoverNode07487

theorem globalCoverNode07489 : (⟨(5 / 16), (321 / 1024), (885 / 1024), (443 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (641 / 2048) globalCoverNode07485 globalCoverNode07488

theorem globalCoverNode07490 : (⟨(5 / 16), (321 / 1024), (221 / 256), (443 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (885 / 1024) globalCoverNode07482 globalCoverNode07489

theorem globalCoverNode07491 : (⟨(321 / 1024), (643 / 2048), (221 / 256), (1769 / 2048)⟩ : Rectangle).Covered :=
  globalBox3751 globalRepelling1745

theorem globalCoverNode07492 : (⟨(321 / 1024), (643 / 2048), (1769 / 2048), (885 / 1024)⟩ : Rectangle).Covered :=
  globalBox3752 globalEscape1879

theorem globalCoverNode07493 : (⟨(321 / 1024), (643 / 2048), (221 / 256), (885 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1769 / 2048) globalCoverNode07491 globalCoverNode07492

theorem globalCoverNode07494 : (⟨(643 / 2048), (161 / 512), (221 / 256), (1769 / 2048)⟩ : Rectangle).Covered :=
  globalBox3753 globalEscape1880

theorem globalCoverNode07495 : (⟨(643 / 2048), (161 / 512), (1769 / 2048), (885 / 1024)⟩ : Rectangle).Covered :=
  globalBox3754 globalEscape1881

theorem globalCoverNode07496 : (⟨(643 / 2048), (161 / 512), (221 / 256), (885 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1769 / 2048) globalCoverNode07494 globalCoverNode07495

theorem globalCoverNode07497 : (⟨(321 / 1024), (161 / 512), (221 / 256), (885 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (643 / 2048) globalCoverNode07493 globalCoverNode07496

theorem globalCoverNode07498 : (⟨(321 / 1024), (643 / 2048), (885 / 1024), (1771 / 2048)⟩ : Rectangle).Covered :=
  globalBox3755 globalEscape1882

theorem globalCoverNode07499 : (⟨(321 / 1024), (643 / 2048), (1771 / 2048), (443 / 512)⟩ : Rectangle).Covered :=
  globalBox3756 globalEscape1883

theorem globalCoverNode07500 : (⟨(321 / 1024), (643 / 2048), (885 / 1024), (443 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1771 / 2048) globalCoverNode07498 globalCoverNode07499

theorem globalCoverNode07501 : (⟨(643 / 2048), (161 / 512), (885 / 1024), (1771 / 2048)⟩ : Rectangle).Covered :=
  globalBox3757 globalEscape1884

theorem globalCoverNode07502 : (⟨(643 / 2048), (161 / 512), (1771 / 2048), (443 / 512)⟩ : Rectangle).Covered :=
  globalBox3758 globalEscape1885

theorem globalCoverNode07503 : (⟨(643 / 2048), (161 / 512), (885 / 1024), (443 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1771 / 2048) globalCoverNode07501 globalCoverNode07502

theorem globalCoverNode07504 : (⟨(321 / 1024), (161 / 512), (885 / 1024), (443 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (643 / 2048) globalCoverNode07500 globalCoverNode07503

theorem globalCoverNode07505 : (⟨(321 / 1024), (161 / 512), (221 / 256), (443 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (885 / 1024) globalCoverNode07497 globalCoverNode07504

theorem globalCoverNode07506 : (⟨(5 / 16), (161 / 512), (221 / 256), (443 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (321 / 1024) globalCoverNode07490 globalCoverNode07505

theorem globalCoverNode07507 : (⟨(5 / 16), (641 / 2048), (443 / 512), (887 / 1024)⟩ : Rectangle).Covered :=
  globalBox3759 globalEscape1886

theorem globalCoverNode07508 : (⟨(641 / 2048), (321 / 1024), (443 / 512), (887 / 1024)⟩ : Rectangle).Covered :=
  globalBox3760 globalEscape1887

theorem globalCoverNode07509 : (⟨(5 / 16), (321 / 1024), (443 / 512), (887 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (641 / 2048) globalCoverNode07507 globalCoverNode07508

theorem globalCoverNode07510 : (⟨(5 / 16), (321 / 1024), (887 / 1024), (111 / 128)⟩ : Rectangle).Covered :=
  globalBox3761 globalEscape1888

theorem globalCoverNode07511 : (⟨(5 / 16), (321 / 1024), (443 / 512), (111 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (887 / 1024) globalCoverNode07509 globalCoverNode07510

theorem globalCoverNode07512 : (⟨(321 / 1024), (643 / 2048), (443 / 512), (1773 / 2048)⟩ : Rectangle).Covered :=
  globalBox3762 globalEscape1889

theorem globalCoverNode07513 : (⟨(321 / 1024), (643 / 2048), (1773 / 2048), (887 / 1024)⟩ : Rectangle).Covered :=
  globalBox3763 globalEscape1890

theorem globalCoverNode07514 : (⟨(321 / 1024), (643 / 2048), (443 / 512), (887 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1773 / 2048) globalCoverNode07512 globalCoverNode07513

theorem globalCoverNode07515 : (⟨(643 / 2048), (161 / 512), (443 / 512), (1773 / 2048)⟩ : Rectangle).Covered :=
  globalBox3764 globalEscape1891

theorem globalCoverNode07516 : (⟨(643 / 2048), (161 / 512), (1773 / 2048), (887 / 1024)⟩ : Rectangle).Covered :=
  globalBox3765 globalEscape1892

theorem globalCoverNode07517 : (⟨(643 / 2048), (161 / 512), (443 / 512), (887 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1773 / 2048) globalCoverNode07515 globalCoverNode07516

theorem globalCoverNode07518 : (⟨(321 / 1024), (161 / 512), (443 / 512), (887 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (643 / 2048) globalCoverNode07514 globalCoverNode07517

theorem globalCoverNode07519 : (⟨(321 / 1024), (161 / 512), (887 / 1024), (111 / 128)⟩ : Rectangle).Covered :=
  globalBox3766 globalEscape1893

theorem globalCoverNode07520 : (⟨(321 / 1024), (161 / 512), (443 / 512), (111 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (887 / 1024) globalCoverNode07518 globalCoverNode07519

theorem globalCoverNode07521 : (⟨(5 / 16), (161 / 512), (443 / 512), (111 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (321 / 1024) globalCoverNode07511 globalCoverNode07520

theorem globalCoverNode07522 : (⟨(5 / 16), (161 / 512), (221 / 256), (111 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (443 / 512) globalCoverNode07506 globalCoverNode07521

theorem globalCoverNode07523 : (⟨(161 / 512), (323 / 1024), (221 / 256), (885 / 1024)⟩ : Rectangle).Covered :=
  globalBox3767 globalRepelling1746

theorem globalCoverNode07524 : (⟨(161 / 512), (323 / 1024), (885 / 1024), (443 / 512)⟩ : Rectangle).Covered :=
  globalBox3768 globalRepelling1747

theorem globalCoverNode07525 : (⟨(161 / 512), (323 / 1024), (221 / 256), (443 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (885 / 1024) globalCoverNode07523 globalCoverNode07524

theorem globalCoverNode07526 : (⟨(323 / 1024), (81 / 256), (221 / 256), (885 / 1024)⟩ : Rectangle).Covered :=
  globalBox3769 globalRepelling1748

theorem globalCoverNode07527 : (⟨(323 / 1024), (81 / 256), (885 / 1024), (443 / 512)⟩ : Rectangle).Covered :=
  globalBox3770 globalRepelling1749

theorem globalCoverNode07528 : (⟨(323 / 1024), (81 / 256), (221 / 256), (443 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (885 / 1024) globalCoverNode07526 globalCoverNode07527

theorem globalCoverNode07529 : (⟨(161 / 512), (81 / 256), (221 / 256), (443 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (323 / 1024) globalCoverNode07525 globalCoverNode07528

theorem globalCoverNode07530 : (⟨(161 / 512), (645 / 2048), (443 / 512), (1773 / 2048)⟩ : Rectangle).Covered :=
  globalBox3771 globalEscape1894

theorem globalCoverNode07531 : (⟨(161 / 512), (645 / 2048), (1773 / 2048), (887 / 1024)⟩ : Rectangle).Covered :=
  globalBox3772 globalEscape1895

theorem globalCoverNode07532 : (⟨(161 / 512), (645 / 2048), (443 / 512), (887 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1773 / 2048) globalCoverNode07530 globalCoverNode07531

theorem globalCoverNode07533 : (⟨(645 / 2048), (323 / 1024), (443 / 512), (1773 / 2048)⟩ : Rectangle).Covered :=
  globalBox3773 globalEscape1896

theorem globalCoverNode07534 : (⟨(645 / 2048), (323 / 1024), (1773 / 2048), (887 / 1024)⟩ : Rectangle).Covered :=
  globalBox3774 globalEscape1897

theorem globalCoverNode07535 : (⟨(645 / 2048), (323 / 1024), (443 / 512), (887 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1773 / 2048) globalCoverNode07533 globalCoverNode07534

theorem globalCoverNode07536 : (⟨(161 / 512), (323 / 1024), (443 / 512), (887 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (645 / 2048) globalCoverNode07532 globalCoverNode07535

theorem globalCoverNode07537 : (⟨(161 / 512), (645 / 2048), (887 / 1024), (111 / 128)⟩ : Rectangle).Covered :=
  globalBox3775 globalEscape1898

theorem globalCoverNode07538 : (⟨(645 / 2048), (323 / 1024), (887 / 1024), (111 / 128)⟩ : Rectangle).Covered :=
  globalBox3776 globalEscape1899

theorem globalCoverNode07539 : (⟨(161 / 512), (323 / 1024), (887 / 1024), (111 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (645 / 2048) globalCoverNode07537 globalCoverNode07538

theorem globalCoverNode07540 : (⟨(161 / 512), (323 / 1024), (443 / 512), (111 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (887 / 1024) globalCoverNode07536 globalCoverNode07539

theorem globalCoverNode07541 : (⟨(323 / 1024), (81 / 256), (443 / 512), (887 / 1024)⟩ : Rectangle).Covered :=
  globalBox3777 globalRepelling1750

theorem globalCoverNode07542 : (⟨(323 / 1024), (81 / 256), (887 / 1024), (111 / 128)⟩ : Rectangle).Covered :=
  globalBox3778 globalRepelling1751

theorem globalCoverNode07543 : (⟨(323 / 1024), (81 / 256), (443 / 512), (111 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (887 / 1024) globalCoverNode07541 globalCoverNode07542

theorem globalCoverNode07544 : (⟨(161 / 512), (81 / 256), (443 / 512), (111 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (323 / 1024) globalCoverNode07540 globalCoverNode07543

theorem globalCoverNode07545 : (⟨(161 / 512), (81 / 256), (221 / 256), (111 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (443 / 512) globalCoverNode07529 globalCoverNode07544

theorem globalCoverNode07546 : (⟨(5 / 16), (81 / 256), (221 / 256), (111 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (161 / 512) globalCoverNode07522 globalCoverNode07545

theorem globalCoverNode07547 : (⟨(5 / 16), (81 / 256), (55 / 64), (111 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (221 / 256) globalCoverNode07471 globalCoverNode07546

theorem globalCoverNode07548 : (⟨(81 / 256), (41 / 128), (55 / 64), (221 / 256)⟩ : Rectangle).Covered :=
  globalBox3779 globalRepelling1752

theorem globalCoverNode07549 : (⟨(81 / 256), (163 / 512), (221 / 256), (443 / 512)⟩ : Rectangle).Covered :=
  globalBox3780 globalRepelling1753

theorem globalCoverNode07550 : (⟨(81 / 256), (163 / 512), (443 / 512), (111 / 128)⟩ : Rectangle).Covered :=
  globalBox3781 globalRepelling1754

theorem globalCoverNode07551 : (⟨(81 / 256), (163 / 512), (221 / 256), (111 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (443 / 512) globalCoverNode07549 globalCoverNode07550

theorem globalCoverNode07552 : (⟨(163 / 512), (41 / 128), (221 / 256), (443 / 512)⟩ : Rectangle).Covered :=
  globalBox3782 globalRepelling1755

theorem globalCoverNode07553 : (⟨(163 / 512), (41 / 128), (443 / 512), (111 / 128)⟩ : Rectangle).Covered :=
  globalBox3783 globalRepelling1756

theorem globalCoverNode07554 : (⟨(163 / 512), (41 / 128), (221 / 256), (111 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (443 / 512) globalCoverNode07552 globalCoverNode07553

theorem globalCoverNode07555 : (⟨(81 / 256), (41 / 128), (221 / 256), (111 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (163 / 512) globalCoverNode07551 globalCoverNode07554

theorem globalCoverNode07556 : (⟨(81 / 256), (41 / 128), (55 / 64), (111 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (221 / 256) globalCoverNode07548 globalCoverNode07555

theorem globalCoverNode07557 : (⟨(5 / 16), (41 / 128), (55 / 64), (111 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (81 / 256) globalCoverNode07547 globalCoverNode07556

theorem globalCoverNode07558 : (⟨(5 / 16), (321 / 1024), (111 / 128), (889 / 1024)⟩ : Rectangle).Covered :=
  globalBox3784 globalEscape1900

theorem globalCoverNode07559 : (⟨(5 / 16), (321 / 1024), (889 / 1024), (445 / 512)⟩ : Rectangle).Covered :=
  globalBox3785 globalEscape1901

theorem globalCoverNode07560 : (⟨(5 / 16), (321 / 1024), (111 / 128), (445 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (889 / 1024) globalCoverNode07558 globalCoverNode07559

theorem globalCoverNode07561 : (⟨(321 / 1024), (161 / 512), (111 / 128), (889 / 1024)⟩ : Rectangle).Covered :=
  globalBox3786 globalEscape1902

theorem globalCoverNode07562 : (⟨(321 / 1024), (161 / 512), (889 / 1024), (445 / 512)⟩ : Rectangle).Covered :=
  globalBox3787 globalEscape1903

theorem globalCoverNode07563 : (⟨(321 / 1024), (161 / 512), (111 / 128), (445 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (889 / 1024) globalCoverNode07561 globalCoverNode07562

theorem globalCoverNode07564 : (⟨(5 / 16), (161 / 512), (111 / 128), (445 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (321 / 1024) globalCoverNode07560 globalCoverNode07563

theorem globalCoverNode07565 : (⟨(5 / 16), (161 / 512), (445 / 512), (223 / 256)⟩ : Rectangle).Covered :=
  globalBox3788 globalEscape1904

theorem globalCoverNode07566 : (⟨(5 / 16), (161 / 512), (111 / 128), (223 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (445 / 512) globalCoverNode07564 globalCoverNode07565

theorem globalCoverNode07567 : (⟨(161 / 512), (323 / 1024), (111 / 128), (889 / 1024)⟩ : Rectangle).Covered :=
  globalBox3789 globalEscape1905

theorem globalCoverNode07568 : (⟨(161 / 512), (323 / 1024), (889 / 1024), (445 / 512)⟩ : Rectangle).Covered :=
  globalBox3790 globalEscape1906

theorem globalCoverNode07569 : (⟨(161 / 512), (323 / 1024), (111 / 128), (445 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (889 / 1024) globalCoverNode07567 globalCoverNode07568

theorem globalCoverNode07570 : (⟨(323 / 1024), (81 / 256), (111 / 128), (889 / 1024)⟩ : Rectangle).Covered :=
  globalBox3791 globalEscape1907

theorem globalCoverNode07571 : (⟨(323 / 1024), (81 / 256), (889 / 1024), (445 / 512)⟩ : Rectangle).Covered :=
  globalBox3792 globalEscape1908

theorem globalCoverNode07572 : (⟨(323 / 1024), (81 / 256), (111 / 128), (445 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (889 / 1024) globalCoverNode07570 globalCoverNode07571

theorem globalCoverNode07573 : (⟨(161 / 512), (81 / 256), (111 / 128), (445 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (323 / 1024) globalCoverNode07569 globalCoverNode07572

theorem globalCoverNode07574 : (⟨(161 / 512), (323 / 1024), (445 / 512), (223 / 256)⟩ : Rectangle).Covered :=
  globalBox3793 globalEscape1909

theorem globalCoverNode07575 : (⟨(323 / 1024), (81 / 256), (445 / 512), (891 / 1024)⟩ : Rectangle).Covered :=
  globalBox3794 globalEscape1910

theorem globalCoverNode07576 : (⟨(323 / 1024), (81 / 256), (891 / 1024), (223 / 256)⟩ : Rectangle).Covered :=
  globalBox3795 globalEscape1911

theorem globalCoverNode07577 : (⟨(323 / 1024), (81 / 256), (445 / 512), (223 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (891 / 1024) globalCoverNode07575 globalCoverNode07576

theorem globalCoverNode07578 : (⟨(161 / 512), (81 / 256), (445 / 512), (223 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (323 / 1024) globalCoverNode07574 globalCoverNode07577

theorem globalCoverNode07579 : (⟨(161 / 512), (81 / 256), (111 / 128), (223 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (445 / 512) globalCoverNode07573 globalCoverNode07578

theorem globalCoverNode07580 : (⟨(5 / 16), (81 / 256), (111 / 128), (223 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (161 / 512) globalCoverNode07566 globalCoverNode07579

theorem globalCoverNode07581 : (⟨(5 / 16), (161 / 512), (223 / 256), (447 / 512)⟩ : Rectangle).Covered :=
  globalBox3796 globalEscape1912

theorem globalCoverNode07582 : (⟨(5 / 16), (161 / 512), (447 / 512), (7 / 8)⟩ : Rectangle).Covered :=
  globalBox3797 globalEscape1913

theorem globalCoverNode07583 : (⟨(5 / 16), (161 / 512), (223 / 256), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (447 / 512) globalCoverNode07581 globalCoverNode07582

theorem globalCoverNode07584 : (⟨(161 / 512), (81 / 256), (223 / 256), (447 / 512)⟩ : Rectangle).Covered :=
  globalBox3798 globalEscape1914

theorem globalCoverNode07585 : (⟨(161 / 512), (81 / 256), (447 / 512), (7 / 8)⟩ : Rectangle).Covered :=
  globalBox3799 globalEscape1915

theorem globalCoverNode07586 : (⟨(161 / 512), (81 / 256), (223 / 256), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (447 / 512) globalCoverNode07584 globalCoverNode07585

theorem globalCoverNode07587 : (⟨(5 / 16), (81 / 256), (223 / 256), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (161 / 512) globalCoverNode07583 globalCoverNode07586

theorem globalCoverNode07588 : (⟨(5 / 16), (81 / 256), (111 / 128), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (223 / 256) globalCoverNode07580 globalCoverNode07587

theorem globalCoverNode07589 : (⟨(81 / 256), (325 / 1024), (111 / 128), (889 / 1024)⟩ : Rectangle).Covered :=
  globalBox3800 globalRepelling1757

theorem globalCoverNode07590 : (⟨(81 / 256), (325 / 1024), (889 / 1024), (445 / 512)⟩ : Rectangle).Covered :=
  globalBox3801 globalEscape1916

theorem globalCoverNode07591 : (⟨(81 / 256), (325 / 1024), (111 / 128), (445 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (889 / 1024) globalCoverNode07589 globalCoverNode07590

theorem globalCoverNode07592 : (⟨(325 / 1024), (163 / 512), (111 / 128), (889 / 1024)⟩ : Rectangle).Covered :=
  globalBox3802 globalRepelling1758

theorem globalCoverNode07593 : (⟨(325 / 1024), (163 / 512), (889 / 1024), (445 / 512)⟩ : Rectangle).Covered :=
  globalBox3803 globalEscape1917

theorem globalCoverNode07594 : (⟨(325 / 1024), (163 / 512), (111 / 128), (445 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (889 / 1024) globalCoverNode07592 globalCoverNode07593

theorem globalCoverNode07595 : (⟨(81 / 256), (163 / 512), (111 / 128), (445 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (325 / 1024) globalCoverNode07591 globalCoverNode07594

theorem globalCoverNode07596 : (⟨(81 / 256), (325 / 1024), (445 / 512), (891 / 1024)⟩ : Rectangle).Covered :=
  globalBox3804 globalEscape1918

theorem globalCoverNode07597 : (⟨(81 / 256), (325 / 1024), (891 / 1024), (223 / 256)⟩ : Rectangle).Covered :=
  globalBox3805 globalEscape1919

theorem globalCoverNode07598 : (⟨(81 / 256), (325 / 1024), (445 / 512), (223 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (891 / 1024) globalCoverNode07596 globalCoverNode07597

theorem globalCoverNode07599 : (⟨(325 / 1024), (163 / 512), (445 / 512), (891 / 1024)⟩ : Rectangle).Covered :=
  globalBox3806 globalEscape1920

theorem globalCoverNode07600 : (⟨(325 / 1024), (163 / 512), (891 / 1024), (223 / 256)⟩ : Rectangle).Covered :=
  globalBox3807 globalEscape1921

theorem globalCoverNode07601 : (⟨(325 / 1024), (163 / 512), (445 / 512), (223 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (891 / 1024) globalCoverNode07599 globalCoverNode07600

theorem globalCoverNode07602 : (⟨(81 / 256), (163 / 512), (445 / 512), (223 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (325 / 1024) globalCoverNode07598 globalCoverNode07601

theorem globalCoverNode07603 : (⟨(81 / 256), (163 / 512), (111 / 128), (223 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (445 / 512) globalCoverNode07595 globalCoverNode07602

theorem globalCoverNode07604 : (⟨(163 / 512), (41 / 128), (111 / 128), (445 / 512)⟩ : Rectangle).Covered :=
  globalBox3808 globalRepelling1759

theorem globalCoverNode07605 : (⟨(163 / 512), (41 / 128), (445 / 512), (223 / 256)⟩ : Rectangle).Covered :=
  globalBox3809 globalRepelling1760

theorem globalCoverNode07606 : (⟨(163 / 512), (41 / 128), (111 / 128), (223 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (445 / 512) globalCoverNode07604 globalCoverNode07605

theorem globalCoverNode07607 : (⟨(81 / 256), (41 / 128), (111 / 128), (223 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (163 / 512) globalCoverNode07603 globalCoverNode07606

theorem globalCoverNode07608 : (⟨(81 / 256), (325 / 1024), (223 / 256), (447 / 512)⟩ : Rectangle).Covered :=
  globalBox3810 globalEscape1922

theorem globalCoverNode07609 : (⟨(325 / 1024), (163 / 512), (223 / 256), (447 / 512)⟩ : Rectangle).Covered :=
  globalBox3811 globalEscape1923

theorem globalCoverNode07610 : (⟨(81 / 256), (163 / 512), (223 / 256), (447 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (325 / 1024) globalCoverNode07608 globalCoverNode07609

theorem globalCoverNode07611 : (⟨(81 / 256), (163 / 512), (447 / 512), (7 / 8)⟩ : Rectangle).Covered :=
  globalBox3812 globalEscape1924

theorem globalCoverNode07612 : (⟨(81 / 256), (163 / 512), (223 / 256), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (447 / 512) globalCoverNode07610 globalCoverNode07611

theorem globalCoverNode07613 : (⟨(163 / 512), (41 / 128), (223 / 256), (447 / 512)⟩ : Rectangle).Covered :=
  globalBox3813 globalRepelling1761

theorem globalCoverNode07614 : (⟨(163 / 512), (41 / 128), (447 / 512), (7 / 8)⟩ : Rectangle).Covered :=
  globalBox3814 globalRepelling1762

theorem globalCoverNode07615 : (⟨(163 / 512), (41 / 128), (223 / 256), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (447 / 512) globalCoverNode07613 globalCoverNode07614

theorem globalCoverNode07616 : (⟨(81 / 256), (41 / 128), (223 / 256), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (163 / 512) globalCoverNode07612 globalCoverNode07615

theorem globalCoverNode07617 : (⟨(81 / 256), (41 / 128), (111 / 128), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (223 / 256) globalCoverNode07607 globalCoverNode07616

theorem globalCoverNode07618 : (⟨(5 / 16), (41 / 128), (111 / 128), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (81 / 256) globalCoverNode07588 globalCoverNode07617

theorem globalCoverNode07619 : (⟨(5 / 16), (41 / 128), (55 / 64), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (111 / 128) globalCoverNode07557 globalCoverNode07618

theorem globalCoverNode07620 : (⟨(41 / 128), (21 / 64), (55 / 64), (111 / 128)⟩ : Rectangle).Covered :=
  globalBox3815 globalRepelling1763

theorem globalCoverNode07621 : (⟨(41 / 128), (83 / 256), (111 / 128), (223 / 256)⟩ : Rectangle).Covered :=
  globalBox3816 globalRepelling1764

theorem globalCoverNode07622 : (⟨(41 / 128), (165 / 512), (223 / 256), (447 / 512)⟩ : Rectangle).Covered :=
  globalBox3817 globalRepelling1765

theorem globalCoverNode07623 : (⟨(41 / 128), (165 / 512), (447 / 512), (7 / 8)⟩ : Rectangle).Covered :=
  globalBox3818 globalRepelling1766

theorem globalCoverNode07624 : (⟨(41 / 128), (165 / 512), (223 / 256), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (447 / 512) globalCoverNode07622 globalCoverNode07623

theorem globalCoverNode07625 : (⟨(165 / 512), (83 / 256), (223 / 256), (447 / 512)⟩ : Rectangle).Covered :=
  globalBox3819 globalRepelling1767

theorem globalCoverNode07626 : (⟨(165 / 512), (83 / 256), (447 / 512), (7 / 8)⟩ : Rectangle).Covered :=
  globalBox3820 globalRepelling1768

theorem globalCoverNode07627 : (⟨(165 / 512), (83 / 256), (223 / 256), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (447 / 512) globalCoverNode07625 globalCoverNode07626

theorem globalCoverNode07628 : (⟨(41 / 128), (83 / 256), (223 / 256), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (165 / 512) globalCoverNode07624 globalCoverNode07627

theorem globalCoverNode07629 : (⟨(41 / 128), (83 / 256), (111 / 128), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (223 / 256) globalCoverNode07621 globalCoverNode07628

theorem globalCoverNode07630 : (⟨(83 / 256), (21 / 64), (111 / 128), (223 / 256)⟩ : Rectangle).Covered :=
  globalBox3821 globalRepelling1769

theorem globalCoverNode07631 : (⟨(83 / 256), (21 / 64), (223 / 256), (7 / 8)⟩ : Rectangle).Covered :=
  globalBox3822 globalRepelling1770

theorem globalCoverNode07632 : (⟨(83 / 256), (21 / 64), (111 / 128), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (223 / 256) globalCoverNode07630 globalCoverNode07631

theorem globalCoverNode07633 : (⟨(41 / 128), (21 / 64), (111 / 128), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (83 / 256) globalCoverNode07629 globalCoverNode07632

theorem globalCoverNode07634 : (⟨(41 / 128), (21 / 64), (55 / 64), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (111 / 128) globalCoverNode07620 globalCoverNode07633

theorem globalCoverNode07635 : (⟨(5 / 16), (21 / 64), (55 / 64), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (41 / 128) globalCoverNode07619 globalCoverNode07634

theorem globalCoverNode07636 : (⟨(5 / 16), (21 / 64), (27 / 32), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (55 / 64) globalCoverNode07430 globalCoverNode07635

theorem globalCoverNode07637 : (⟨(21 / 64), (11 / 32), (27 / 32), (55 / 64)⟩ : Rectangle).Covered :=
  globalBox3823 globalRepelling1771

theorem globalCoverNode07638 : (⟨(21 / 64), (11 / 32), (55 / 64), (7 / 8)⟩ : Rectangle).Covered :=
  globalBox3824 globalRepelling1772

theorem globalCoverNode07639 : (⟨(21 / 64), (11 / 32), (27 / 32), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (55 / 64) globalCoverNode07637 globalCoverNode07638

theorem globalCoverNode07640 : (⟨(5 / 16), (11 / 32), (27 / 32), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (21 / 64) globalCoverNode07636 globalCoverNode07639

theorem globalCoverNode07641 : (⟨(5 / 16), (11 / 32), (13 / 16), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (27 / 32) globalCoverNode07417 globalCoverNode07640

theorem globalCoverNode07642 : (⟨(11 / 32), (3 / 8), (13 / 16), (27 / 32)⟩ : Rectangle).Covered :=
  globalBox3825 globalRepelling1773

theorem globalCoverNode07643 : (⟨(11 / 32), (3 / 8), (27 / 32), (7 / 8)⟩ : Rectangle).Covered :=
  globalBox3826 globalRepelling1774

theorem globalCoverNode07644 : (⟨(11 / 32), (3 / 8), (13 / 16), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (27 / 32) globalCoverNode07642 globalCoverNode07643

theorem globalCoverNode07645 : (⟨(5 / 16), (3 / 8), (13 / 16), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (11 / 32) globalCoverNode07641 globalCoverNode07644

theorem globalCoverNode07646 : (⟨(5 / 16), (3 / 8), (3 / 4), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (13 / 16) globalCoverNode07416 globalCoverNode07645

theorem globalCoverNode07647 : (⟨(1 / 4), (3 / 8), (3 / 4), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (5 / 16) globalCoverNode07415 globalCoverNode07646

theorem globalCoverNode07648 : (⟨(1 / 4), (17 / 64), (7 / 8), (57 / 64)⟩ : Rectangle).Covered :=
  globalBox3827 globalEscape1925

theorem globalCoverNode07649 : (⟨(1 / 4), (17 / 64), (57 / 64), (29 / 32)⟩ : Rectangle).Covered :=
  globalBox3828 globalEscape1926

theorem globalCoverNode07650 : (⟨(1 / 4), (17 / 64), (7 / 8), (29 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (57 / 64) globalCoverNode07648 globalCoverNode07649

theorem globalCoverNode07651 : (⟨(17 / 64), (35 / 128), (7 / 8), (57 / 64)⟩ : Rectangle).Covered :=
  globalBox3829 globalEscape1927

theorem globalCoverNode07652 : (⟨(35 / 128), (9 / 32), (7 / 8), (113 / 128)⟩ : Rectangle).Covered :=
  globalBox3830 globalEscape1928

theorem globalCoverNode07653 : (⟨(35 / 128), (9 / 32), (113 / 128), (57 / 64)⟩ : Rectangle).Covered :=
  globalBox3831 globalEscape1929

theorem globalCoverNode07654 : (⟨(35 / 128), (9 / 32), (7 / 8), (57 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (113 / 128) globalCoverNode07652 globalCoverNode07653

theorem globalCoverNode07655 : (⟨(17 / 64), (9 / 32), (7 / 8), (57 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (35 / 128) globalCoverNode07651 globalCoverNode07654

theorem globalCoverNode07656 : (⟨(17 / 64), (9 / 32), (57 / 64), (29 / 32)⟩ : Rectangle).Covered :=
  globalBox3832 globalEscape1930

theorem globalCoverNode07657 : (⟨(17 / 64), (9 / 32), (7 / 8), (29 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (57 / 64) globalCoverNode07655 globalCoverNode07656

theorem globalCoverNode07658 : (⟨(1 / 4), (9 / 32), (7 / 8), (29 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (17 / 64) globalCoverNode07650 globalCoverNode07657

theorem globalCoverNode07659 : (⟨(1 / 4), (17 / 64), (29 / 32), (59 / 64)⟩ : Rectangle).Covered :=
  globalBox3833 globalEscape1931

theorem globalCoverNode07660 : (⟨(1 / 4), (17 / 64), (59 / 64), (15 / 16)⟩ : Rectangle).Covered :=
  globalBox3834 globalEscape1932

theorem globalCoverNode07661 : (⟨(1 / 4), (17 / 64), (29 / 32), (15 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (59 / 64) globalCoverNode07659 globalCoverNode07660

theorem globalCoverNode07662 : (⟨(17 / 64), (9 / 32), (29 / 32), (59 / 64)⟩ : Rectangle).Covered :=
  globalBox3835 globalEscape1933

theorem globalCoverNode07663 : (⟨(17 / 64), (9 / 32), (59 / 64), (15 / 16)⟩ : Rectangle).Covered :=
  globalBox3836 globalEscape1934

theorem globalCoverNode07664 : (⟨(17 / 64), (9 / 32), (29 / 32), (15 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (59 / 64) globalCoverNode07662 globalCoverNode07663

theorem globalCoverNode07665 : (⟨(1 / 4), (9 / 32), (29 / 32), (15 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (17 / 64) globalCoverNode07661 globalCoverNode07664

theorem globalCoverNode07666 : (⟨(1 / 4), (9 / 32), (7 / 8), (15 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (29 / 32) globalCoverNode07658 globalCoverNode07665

theorem globalCoverNode07667 : (⟨(9 / 32), (37 / 128), (7 / 8), (113 / 128)⟩ : Rectangle).Covered :=
  globalBox3837 globalEscape1935

theorem globalCoverNode07668 : (⟨(9 / 32), (37 / 128), (113 / 128), (57 / 64)⟩ : Rectangle).Covered :=
  globalBox3838 globalEscape1936

theorem globalCoverNode07669 : (⟨(9 / 32), (37 / 128), (7 / 8), (57 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (113 / 128) globalCoverNode07667 globalCoverNode07668

theorem globalCoverNode07670 : (⟨(37 / 128), (19 / 64), (7 / 8), (113 / 128)⟩ : Rectangle).Covered :=
  globalBox3839 globalEscape1937

theorem globalCoverNode07671 : (⟨(37 / 128), (19 / 64), (113 / 128), (57 / 64)⟩ : Rectangle).Covered :=
  globalBox3840 globalEscape1938

theorem globalCoverNode07672 : (⟨(37 / 128), (19 / 64), (7 / 8), (57 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (113 / 128) globalCoverNode07670 globalCoverNode07671

theorem globalCoverNode07673 : (⟨(9 / 32), (19 / 64), (7 / 8), (57 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (37 / 128) globalCoverNode07669 globalCoverNode07672

theorem globalCoverNode07674 : (⟨(9 / 32), (37 / 128), (57 / 64), (115 / 128)⟩ : Rectangle).Covered :=
  globalBox3841 globalEscape1939

theorem globalCoverNode07675 : (⟨(9 / 32), (37 / 128), (115 / 128), (29 / 32)⟩ : Rectangle).Covered :=
  globalBox3842 globalEscape1940

theorem globalCoverNode07676 : (⟨(9 / 32), (37 / 128), (57 / 64), (29 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (115 / 128) globalCoverNode07674 globalCoverNode07675

theorem globalCoverNode07677 : (⟨(37 / 128), (19 / 64), (57 / 64), (115 / 128)⟩ : Rectangle).Covered :=
  globalBox3843 globalEscape1941

theorem globalCoverNode07678 : (⟨(37 / 128), (19 / 64), (115 / 128), (29 / 32)⟩ : Rectangle).Covered :=
  globalBox3844 globalEscape1942

theorem globalCoverNode07679 : (⟨(37 / 128), (19 / 64), (57 / 64), (29 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (115 / 128) globalCoverNode07677 globalCoverNode07678

end Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalParameterCover
