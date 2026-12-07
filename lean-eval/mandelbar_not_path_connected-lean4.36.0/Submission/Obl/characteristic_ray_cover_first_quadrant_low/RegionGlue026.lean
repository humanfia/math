import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalBoxBatch026
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalBoxBatch027
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalEscapeBatch012
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalEscapeBatch013
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalRepellingBatch0198
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalRepellingBatch0199
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalRepellingBatch0200
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalRepellingBatch0201
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalRepellingBatch0202
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalRepellingBatch0203
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalRepellingBatch0204
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.RegionGlue025

open Submission.Obl.attachment_periodic_access_height
open Complex Set Filter Topology Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalParameterCover

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalCoverNode06656 : (⟨(5077 / 16384), (2539 / 8192), (14061 / 16384), (7031 / 8192)⟩ : Rectangle).Covered :=
  globalBox3338 globalRepelling1591

theorem globalCoverNode06657 : (⟨(5077 / 16384), (2539 / 8192), (3515 / 4096), (7031 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (14061 / 16384) globalCoverNode06655 globalCoverNode06656

theorem globalCoverNode06658 : (⟨(1269 / 4096), (2539 / 8192), (3515 / 4096), (7031 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (5077 / 16384) globalCoverNode06654 globalCoverNode06657

theorem globalCoverNode06659 : (⟨(1269 / 4096), (10153 / 32768), (7031 / 8192), (14063 / 16384)⟩ : Rectangle).Covered :=
  globalBox3339 globalEscape1620

theorem globalCoverNode06660 : (⟨(10153 / 32768), (5077 / 16384), (7031 / 8192), (14063 / 16384)⟩ : Rectangle).Covered :=
  globalBox3340 globalEscape1621

theorem globalCoverNode06661 : (⟨(1269 / 4096), (5077 / 16384), (7031 / 8192), (14063 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (10153 / 32768) globalCoverNode06659 globalCoverNode06660

theorem globalCoverNode06662 : (⟨(1269 / 4096), (10153 / 32768), (14063 / 16384), (879 / 1024)⟩ : Rectangle).Covered :=
  globalBox3341 globalEscape1622

theorem globalCoverNode06663 : (⟨(10153 / 32768), (5077 / 16384), (14063 / 16384), (879 / 1024)⟩ : Rectangle).Covered :=
  globalBox3342 globalEscape1623

theorem globalCoverNode06664 : (⟨(1269 / 4096), (5077 / 16384), (14063 / 16384), (879 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (10153 / 32768) globalCoverNode06662 globalCoverNode06663

theorem globalCoverNode06665 : (⟨(1269 / 4096), (5077 / 16384), (7031 / 8192), (879 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (14063 / 16384) globalCoverNode06661 globalCoverNode06664

theorem globalCoverNode06666 : (⟨(5077 / 16384), (2539 / 8192), (7031 / 8192), (14063 / 16384)⟩ : Rectangle).Covered :=
  globalBox3343 globalRepelling1592

theorem globalCoverNode06667 : (⟨(5077 / 16384), (2539 / 8192), (14063 / 16384), (879 / 1024)⟩ : Rectangle).Covered :=
  globalBox3344 globalRepelling1593

theorem globalCoverNode06668 : (⟨(5077 / 16384), (2539 / 8192), (7031 / 8192), (879 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (14063 / 16384) globalCoverNode06666 globalCoverNode06667

theorem globalCoverNode06669 : (⟨(1269 / 4096), (2539 / 8192), (7031 / 8192), (879 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (5077 / 16384) globalCoverNode06665 globalCoverNode06668

theorem globalCoverNode06670 : (⟨(1269 / 4096), (2539 / 8192), (3515 / 4096), (879 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7031 / 8192) globalCoverNode06658 globalCoverNode06669

theorem globalCoverNode06671 : (⟨(2539 / 8192), (635 / 2048), (3515 / 4096), (7031 / 8192)⟩ : Rectangle).Covered :=
  globalBox3345 globalRepelling1594

theorem globalCoverNode06672 : (⟨(2539 / 8192), (635 / 2048), (7031 / 8192), (879 / 1024)⟩ : Rectangle).Covered :=
  globalBox3346 globalRepelling1595

theorem globalCoverNode06673 : (⟨(2539 / 8192), (635 / 2048), (3515 / 4096), (879 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7031 / 8192) globalCoverNode06671 globalCoverNode06672

theorem globalCoverNode06674 : (⟨(1269 / 4096), (635 / 2048), (3515 / 4096), (879 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (2539 / 8192) globalCoverNode06670 globalCoverNode06673

theorem globalCoverNode06675 : (⟨(1269 / 4096), (635 / 2048), (1757 / 2048), (879 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3515 / 4096) globalCoverNode06651 globalCoverNode06674

theorem globalCoverNode06676 : (⟨(317 / 1024), (635 / 2048), (1757 / 2048), (879 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1269 / 4096) globalCoverNode06644 globalCoverNode06675

theorem globalCoverNode06677 : (⟨(317 / 1024), (635 / 2048), (439 / 512), (879 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1757 / 2048) globalCoverNode06501 globalCoverNode06676

theorem globalCoverNode06678 : (⟨(635 / 2048), (159 / 512), (439 / 512), (1757 / 2048)⟩ : Rectangle).Covered :=
  globalBox3347 globalRepelling1596

theorem globalCoverNode06679 : (⟨(635 / 2048), (1271 / 4096), (1757 / 2048), (3515 / 4096)⟩ : Rectangle).Covered :=
  globalBox3348 globalRepelling1597

theorem globalCoverNode06680 : (⟨(635 / 2048), (1271 / 4096), (3515 / 4096), (879 / 1024)⟩ : Rectangle).Covered :=
  globalBox3349 globalRepelling1598

theorem globalCoverNode06681 : (⟨(635 / 2048), (1271 / 4096), (1757 / 2048), (879 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3515 / 4096) globalCoverNode06679 globalCoverNode06680

theorem globalCoverNode06682 : (⟨(1271 / 4096), (159 / 512), (1757 / 2048), (3515 / 4096)⟩ : Rectangle).Covered :=
  globalBox3350 globalRepelling1599

theorem globalCoverNode06683 : (⟨(1271 / 4096), (159 / 512), (3515 / 4096), (879 / 1024)⟩ : Rectangle).Covered :=
  globalBox3351 globalRepelling1600

theorem globalCoverNode06684 : (⟨(1271 / 4096), (159 / 512), (1757 / 2048), (879 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3515 / 4096) globalCoverNode06682 globalCoverNode06683

theorem globalCoverNode06685 : (⟨(635 / 2048), (159 / 512), (1757 / 2048), (879 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1271 / 4096) globalCoverNode06681 globalCoverNode06684

theorem globalCoverNode06686 : (⟨(635 / 2048), (159 / 512), (439 / 512), (879 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1757 / 2048) globalCoverNode06678 globalCoverNode06685

theorem globalCoverNode06687 : (⟨(317 / 1024), (159 / 512), (439 / 512), (879 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (635 / 2048) globalCoverNode06677 globalCoverNode06686

theorem globalCoverNode06688 : (⟨(317 / 1024), (2537 / 8192), (879 / 1024), (7033 / 8192)⟩ : Rectangle).Covered :=
  globalBox3352 globalRepelling1601

theorem globalCoverNode06689 : (⟨(317 / 1024), (2537 / 8192), (7033 / 8192), (3517 / 4096)⟩ : Rectangle).Covered :=
  globalBox3353 globalRepelling1602

theorem globalCoverNode06690 : (⟨(317 / 1024), (2537 / 8192), (879 / 1024), (3517 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7033 / 8192) globalCoverNode06688 globalCoverNode06689

theorem globalCoverNode06691 : (⟨(2537 / 8192), (5075 / 16384), (879 / 1024), (14065 / 16384)⟩ : Rectangle).Covered :=
  globalBox3354 globalEscape1624

theorem globalCoverNode06692 : (⟨(2537 / 8192), (5075 / 16384), (14065 / 16384), (7033 / 8192)⟩ : Rectangle).Covered :=
  globalBox3355 globalEscape1625

theorem globalCoverNode06693 : (⟨(2537 / 8192), (5075 / 16384), (879 / 1024), (7033 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (14065 / 16384) globalCoverNode06691 globalCoverNode06692

theorem globalCoverNode06694 : (⟨(5075 / 16384), (1269 / 4096), (879 / 1024), (14065 / 16384)⟩ : Rectangle).Covered :=
  globalBox3356 globalEscape1626

theorem globalCoverNode06695 : (⟨(5075 / 16384), (1269 / 4096), (14065 / 16384), (7033 / 8192)⟩ : Rectangle).Covered :=
  globalBox3357 globalEscape1627

theorem globalCoverNode06696 : (⟨(5075 / 16384), (1269 / 4096), (879 / 1024), (7033 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (14065 / 16384) globalCoverNode06694 globalCoverNode06695

theorem globalCoverNode06697 : (⟨(2537 / 8192), (1269 / 4096), (879 / 1024), (7033 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (5075 / 16384) globalCoverNode06693 globalCoverNode06696

theorem globalCoverNode06698 : (⟨(2537 / 8192), (5075 / 16384), (7033 / 8192), (14067 / 16384)⟩ : Rectangle).Covered :=
  globalBox3358 globalEscape1628

theorem globalCoverNode06699 : (⟨(2537 / 8192), (5075 / 16384), (14067 / 16384), (3517 / 4096)⟩ : Rectangle).Covered :=
  globalBox3359 globalEscape1629

theorem globalCoverNode06700 : (⟨(2537 / 8192), (5075 / 16384), (7033 / 8192), (3517 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (14067 / 16384) globalCoverNode06698 globalCoverNode06699

theorem globalCoverNode06701 : (⟨(5075 / 16384), (1269 / 4096), (7033 / 8192), (14067 / 16384)⟩ : Rectangle).Covered :=
  globalBox3360 globalEscape1630

theorem globalCoverNode06702 : (⟨(5075 / 16384), (1269 / 4096), (14067 / 16384), (3517 / 4096)⟩ : Rectangle).Covered :=
  globalBox3361 globalEscape1631

theorem globalCoverNode06703 : (⟨(5075 / 16384), (1269 / 4096), (7033 / 8192), (3517 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (14067 / 16384) globalCoverNode06701 globalCoverNode06702

theorem globalCoverNode06704 : (⟨(2537 / 8192), (1269 / 4096), (7033 / 8192), (3517 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (5075 / 16384) globalCoverNode06700 globalCoverNode06703

theorem globalCoverNode06705 : (⟨(2537 / 8192), (1269 / 4096), (879 / 1024), (3517 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7033 / 8192) globalCoverNode06697 globalCoverNode06704

theorem globalCoverNode06706 : (⟨(317 / 1024), (1269 / 4096), (879 / 1024), (3517 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (2537 / 8192) globalCoverNode06690 globalCoverNode06705

theorem globalCoverNode06707 : (⟨(317 / 1024), (2537 / 8192), (3517 / 4096), (7035 / 8192)⟩ : Rectangle).Covered :=
  globalBox3362 globalRepelling1603

theorem globalCoverNode06708 : (⟨(317 / 1024), (2537 / 8192), (7035 / 8192), (1759 / 2048)⟩ : Rectangle).Covered :=
  globalBox3363 globalRepelling1604

theorem globalCoverNode06709 : (⟨(317 / 1024), (2537 / 8192), (3517 / 4096), (1759 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7035 / 8192) globalCoverNode06707 globalCoverNode06708

theorem globalCoverNode06710 : (⟨(2537 / 8192), (1269 / 4096), (3517 / 4096), (7035 / 8192)⟩ : Rectangle).Covered :=
  globalBox3364 globalRepelling1605

theorem globalCoverNode06711 : (⟨(2537 / 8192), (1269 / 4096), (7035 / 8192), (1759 / 2048)⟩ : Rectangle).Covered :=
  globalBox3365 globalRepelling1606

theorem globalCoverNode06712 : (⟨(2537 / 8192), (1269 / 4096), (3517 / 4096), (1759 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7035 / 8192) globalCoverNode06710 globalCoverNode06711

theorem globalCoverNode06713 : (⟨(317 / 1024), (1269 / 4096), (3517 / 4096), (1759 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (2537 / 8192) globalCoverNode06709 globalCoverNode06712

theorem globalCoverNode06714 : (⟨(317 / 1024), (1269 / 4096), (879 / 1024), (1759 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3517 / 4096) globalCoverNode06706 globalCoverNode06713

theorem globalCoverNode06715 : (⟨(1269 / 4096), (10153 / 32768), (879 / 1024), (14065 / 16384)⟩ : Rectangle).Covered :=
  globalBox3366 globalEscape1632

theorem globalCoverNode06716 : (⟨(10153 / 32768), (5077 / 16384), (879 / 1024), (14065 / 16384)⟩ : Rectangle).Covered :=
  globalBox3367 globalEscape1633

theorem globalCoverNode06717 : (⟨(1269 / 4096), (5077 / 16384), (879 / 1024), (14065 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (10153 / 32768) globalCoverNode06715 globalCoverNode06716

theorem globalCoverNode06718 : (⟨(1269 / 4096), (5077 / 16384), (14065 / 16384), (7033 / 8192)⟩ : Rectangle).Covered :=
  globalBox3368 globalEscape1634

theorem globalCoverNode06719 : (⟨(1269 / 4096), (5077 / 16384), (879 / 1024), (7033 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (14065 / 16384) globalCoverNode06717 globalCoverNode06718

theorem globalCoverNode06720 : (⟨(5077 / 16384), (10155 / 32768), (879 / 1024), (14065 / 16384)⟩ : Rectangle).Covered :=
  globalBox3369 globalEscape1635

theorem globalCoverNode06721 : (⟨(10155 / 32768), (2539 / 8192), (879 / 1024), (14065 / 16384)⟩ : Rectangle).Covered :=
  globalBox3370 globalEscape1636

theorem globalCoverNode06722 : (⟨(5077 / 16384), (2539 / 8192), (879 / 1024), (14065 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (10155 / 32768) globalCoverNode06720 globalCoverNode06721

theorem globalCoverNode06723 : (⟨(5077 / 16384), (10155 / 32768), (14065 / 16384), (7033 / 8192)⟩ : Rectangle).Covered :=
  globalBox3371 globalEscape1637

theorem globalCoverNode06724 : (⟨(10155 / 32768), (2539 / 8192), (14065 / 16384), (7033 / 8192)⟩ : Rectangle).Covered :=
  globalBox3372 globalEscape1638

theorem globalCoverNode06725 : (⟨(5077 / 16384), (2539 / 8192), (14065 / 16384), (7033 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (10155 / 32768) globalCoverNode06723 globalCoverNode06724

theorem globalCoverNode06726 : (⟨(5077 / 16384), (2539 / 8192), (879 / 1024), (7033 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (14065 / 16384) globalCoverNode06722 globalCoverNode06725

theorem globalCoverNode06727 : (⟨(1269 / 4096), (2539 / 8192), (879 / 1024), (7033 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (5077 / 16384) globalCoverNode06719 globalCoverNode06726

theorem globalCoverNode06728 : (⟨(1269 / 4096), (5077 / 16384), (7033 / 8192), (14067 / 16384)⟩ : Rectangle).Covered :=
  globalBox3373 globalEscape1639

theorem globalCoverNode06729 : (⟨(1269 / 4096), (5077 / 16384), (14067 / 16384), (3517 / 4096)⟩ : Rectangle).Covered :=
  globalBox3374 globalEscape1640

theorem globalCoverNode06730 : (⟨(1269 / 4096), (5077 / 16384), (7033 / 8192), (3517 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (14067 / 16384) globalCoverNode06728 globalCoverNode06729

theorem globalCoverNode06731 : (⟨(5077 / 16384), (2539 / 8192), (7033 / 8192), (14067 / 16384)⟩ : Rectangle).Covered :=
  globalBox3375 globalEscape1641

theorem globalCoverNode06732 : (⟨(5077 / 16384), (2539 / 8192), (14067 / 16384), (3517 / 4096)⟩ : Rectangle).Covered :=
  globalBox3376 globalEscape1642

theorem globalCoverNode06733 : (⟨(5077 / 16384), (2539 / 8192), (7033 / 8192), (3517 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (14067 / 16384) globalCoverNode06731 globalCoverNode06732

theorem globalCoverNode06734 : (⟨(1269 / 4096), (2539 / 8192), (7033 / 8192), (3517 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (5077 / 16384) globalCoverNode06730 globalCoverNode06733

theorem globalCoverNode06735 : (⟨(1269 / 4096), (2539 / 8192), (879 / 1024), (3517 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7033 / 8192) globalCoverNode06727 globalCoverNode06734

theorem globalCoverNode06736 : (⟨(2539 / 8192), (5079 / 16384), (879 / 1024), (14065 / 16384)⟩ : Rectangle).Covered :=
  globalBox3377 globalRepelling1607

theorem globalCoverNode06737 : (⟨(2539 / 8192), (5079 / 16384), (14065 / 16384), (7033 / 8192)⟩ : Rectangle).Covered :=
  globalBox3378 globalRepelling1608

theorem globalCoverNode06738 : (⟨(2539 / 8192), (5079 / 16384), (879 / 1024), (7033 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (14065 / 16384) globalCoverNode06736 globalCoverNode06737

theorem globalCoverNode06739 : (⟨(5079 / 16384), (635 / 2048), (879 / 1024), (14065 / 16384)⟩ : Rectangle).Covered :=
  globalBox3379 globalRepelling1609

theorem globalCoverNode06740 : (⟨(5079 / 16384), (635 / 2048), (14065 / 16384), (7033 / 8192)⟩ : Rectangle).Covered :=
  globalBox3380 globalRepelling1610

theorem globalCoverNode06741 : (⟨(5079 / 16384), (635 / 2048), (879 / 1024), (7033 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (14065 / 16384) globalCoverNode06739 globalCoverNode06740

theorem globalCoverNode06742 : (⟨(2539 / 8192), (635 / 2048), (879 / 1024), (7033 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (5079 / 16384) globalCoverNode06738 globalCoverNode06741

theorem globalCoverNode06743 : (⟨(2539 / 8192), (5079 / 16384), (7033 / 8192), (14067 / 16384)⟩ : Rectangle).Covered :=
  globalBox3381 globalRepelling1611

theorem globalCoverNode06744 : (⟨(2539 / 8192), (5079 / 16384), (14067 / 16384), (3517 / 4096)⟩ : Rectangle).Covered :=
  globalBox3382 globalEscape1643

theorem globalCoverNode06745 : (⟨(2539 / 8192), (5079 / 16384), (7033 / 8192), (3517 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (14067 / 16384) globalCoverNode06743 globalCoverNode06744

theorem globalCoverNode06746 : (⟨(5079 / 16384), (635 / 2048), (7033 / 8192), (14067 / 16384)⟩ : Rectangle).Covered :=
  globalBox3383 globalRepelling1612

theorem globalCoverNode06747 : (⟨(5079 / 16384), (635 / 2048), (14067 / 16384), (3517 / 4096)⟩ : Rectangle).Covered :=
  globalBox3384 globalRepelling1613

theorem globalCoverNode06748 : (⟨(5079 / 16384), (635 / 2048), (7033 / 8192), (3517 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (14067 / 16384) globalCoverNode06746 globalCoverNode06747

theorem globalCoverNode06749 : (⟨(2539 / 8192), (635 / 2048), (7033 / 8192), (3517 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (5079 / 16384) globalCoverNode06745 globalCoverNode06748

theorem globalCoverNode06750 : (⟨(2539 / 8192), (635 / 2048), (879 / 1024), (3517 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7033 / 8192) globalCoverNode06742 globalCoverNode06749

theorem globalCoverNode06751 : (⟨(1269 / 4096), (635 / 2048), (879 / 1024), (3517 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (2539 / 8192) globalCoverNode06735 globalCoverNode06750

theorem globalCoverNode06752 : (⟨(1269 / 4096), (5077 / 16384), (3517 / 4096), (14069 / 16384)⟩ : Rectangle).Covered :=
  globalBox3385 globalEscape1644

theorem globalCoverNode06753 : (⟨(1269 / 4096), (5077 / 16384), (14069 / 16384), (7035 / 8192)⟩ : Rectangle).Covered :=
  globalBox3386 globalEscape1645

theorem globalCoverNode06754 : (⟨(1269 / 4096), (5077 / 16384), (3517 / 4096), (7035 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (14069 / 16384) globalCoverNode06752 globalCoverNode06753

theorem globalCoverNode06755 : (⟨(5077 / 16384), (2539 / 8192), (3517 / 4096), (14069 / 16384)⟩ : Rectangle).Covered :=
  globalBox3387 globalEscape1646

theorem globalCoverNode06756 : (⟨(5077 / 16384), (2539 / 8192), (14069 / 16384), (7035 / 8192)⟩ : Rectangle).Covered :=
  globalBox3388 globalEscape1647

theorem globalCoverNode06757 : (⟨(5077 / 16384), (2539 / 8192), (3517 / 4096), (7035 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (14069 / 16384) globalCoverNode06755 globalCoverNode06756

theorem globalCoverNode06758 : (⟨(1269 / 4096), (2539 / 8192), (3517 / 4096), (7035 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (5077 / 16384) globalCoverNode06754 globalCoverNode06757

theorem globalCoverNode06759 : (⟨(1269 / 4096), (5077 / 16384), (7035 / 8192), (14071 / 16384)⟩ : Rectangle).Covered :=
  globalBox3389 globalEscape1648

theorem globalCoverNode06760 : (⟨(1269 / 4096), (5077 / 16384), (14071 / 16384), (1759 / 2048)⟩ : Rectangle).Covered :=
  globalBox3390 globalEscape1649

theorem globalCoverNode06761 : (⟨(1269 / 4096), (5077 / 16384), (7035 / 8192), (1759 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (14071 / 16384) globalCoverNode06759 globalCoverNode06760

theorem globalCoverNode06762 : (⟨(5077 / 16384), (2539 / 8192), (7035 / 8192), (14071 / 16384)⟩ : Rectangle).Covered :=
  globalBox3391 globalEscape1650

theorem globalCoverNode06763 : (⟨(5077 / 16384), (2539 / 8192), (14071 / 16384), (1759 / 2048)⟩ : Rectangle).Covered :=
  globalBox3392 globalEscape1651

theorem globalCoverNode06764 : (⟨(5077 / 16384), (2539 / 8192), (7035 / 8192), (1759 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (14071 / 16384) globalCoverNode06762 globalCoverNode06763

theorem globalCoverNode06765 : (⟨(1269 / 4096), (2539 / 8192), (7035 / 8192), (1759 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (5077 / 16384) globalCoverNode06761 globalCoverNode06764

theorem globalCoverNode06766 : (⟨(1269 / 4096), (2539 / 8192), (3517 / 4096), (1759 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7035 / 8192) globalCoverNode06758 globalCoverNode06765

theorem globalCoverNode06767 : (⟨(2539 / 8192), (5079 / 16384), (3517 / 4096), (14069 / 16384)⟩ : Rectangle).Covered :=
  globalBox3393 globalEscape1652

theorem globalCoverNode06768 : (⟨(2539 / 8192), (5079 / 16384), (14069 / 16384), (7035 / 8192)⟩ : Rectangle).Covered :=
  globalBox3394 globalEscape1653

theorem globalCoverNode06769 : (⟨(2539 / 8192), (5079 / 16384), (3517 / 4096), (7035 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (14069 / 16384) globalCoverNode06767 globalCoverNode06768

theorem globalCoverNode06770 : (⟨(5079 / 16384), (635 / 2048), (3517 / 4096), (14069 / 16384)⟩ : Rectangle).Covered :=
  globalBox3395 globalEscape1654

theorem globalCoverNode06771 : (⟨(5079 / 16384), (635 / 2048), (14069 / 16384), (7035 / 8192)⟩ : Rectangle).Covered :=
  globalBox3396 globalEscape1655

theorem globalCoverNode06772 : (⟨(5079 / 16384), (635 / 2048), (3517 / 4096), (7035 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (14069 / 16384) globalCoverNode06770 globalCoverNode06771

theorem globalCoverNode06773 : (⟨(2539 / 8192), (635 / 2048), (3517 / 4096), (7035 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (5079 / 16384) globalCoverNode06769 globalCoverNode06772

theorem globalCoverNode06774 : (⟨(2539 / 8192), (5079 / 16384), (7035 / 8192), (14071 / 16384)⟩ : Rectangle).Covered :=
  globalBox3397 globalEscape1656

theorem globalCoverNode06775 : (⟨(2539 / 8192), (5079 / 16384), (14071 / 16384), (1759 / 2048)⟩ : Rectangle).Covered :=
  globalBox3398 globalEscape1657

theorem globalCoverNode06776 : (⟨(2539 / 8192), (5079 / 16384), (7035 / 8192), (1759 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (14071 / 16384) globalCoverNode06774 globalCoverNode06775

theorem globalCoverNode06777 : (⟨(5079 / 16384), (635 / 2048), (7035 / 8192), (14071 / 16384)⟩ : Rectangle).Covered :=
  globalBox3399 globalEscape1658

theorem globalCoverNode06778 : (⟨(5079 / 16384), (635 / 2048), (14071 / 16384), (1759 / 2048)⟩ : Rectangle).Covered :=
  globalBox3400 globalEscape1659

theorem globalCoverNode06779 : (⟨(5079 / 16384), (635 / 2048), (7035 / 8192), (1759 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (14071 / 16384) globalCoverNode06777 globalCoverNode06778

theorem globalCoverNode06780 : (⟨(2539 / 8192), (635 / 2048), (7035 / 8192), (1759 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (5079 / 16384) globalCoverNode06776 globalCoverNode06779

theorem globalCoverNode06781 : (⟨(2539 / 8192), (635 / 2048), (3517 / 4096), (1759 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7035 / 8192) globalCoverNode06773 globalCoverNode06780

theorem globalCoverNode06782 : (⟨(1269 / 4096), (635 / 2048), (3517 / 4096), (1759 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (2539 / 8192) globalCoverNode06766 globalCoverNode06781

theorem globalCoverNode06783 : (⟨(1269 / 4096), (635 / 2048), (879 / 1024), (1759 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3517 / 4096) globalCoverNode06751 globalCoverNode06782

theorem globalCoverNode06784 : (⟨(317 / 1024), (635 / 2048), (879 / 1024), (1759 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1269 / 4096) globalCoverNode06714 globalCoverNode06783

theorem globalCoverNode06785 : (⟨(317 / 1024), (1269 / 4096), (1759 / 2048), (3519 / 4096)⟩ : Rectangle).Covered :=
  globalBox3401 globalRepelling1614

theorem globalCoverNode06786 : (⟨(317 / 1024), (1269 / 4096), (3519 / 4096), (55 / 64)⟩ : Rectangle).Covered :=
  globalBox3402 globalRepelling1615

theorem globalCoverNode06787 : (⟨(317 / 1024), (1269 / 4096), (1759 / 2048), (55 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3519 / 4096) globalCoverNode06785 globalCoverNode06786

theorem globalCoverNode06788 : (⟨(1269 / 4096), (2539 / 8192), (1759 / 2048), (7037 / 8192)⟩ : Rectangle).Covered :=
  globalBox3403 globalRepelling1616

theorem globalCoverNode06789 : (⟨(1269 / 4096), (2539 / 8192), (7037 / 8192), (3519 / 4096)⟩ : Rectangle).Covered :=
  globalBox3404 globalRepelling1617

theorem globalCoverNode06790 : (⟨(1269 / 4096), (2539 / 8192), (1759 / 2048), (3519 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7037 / 8192) globalCoverNode06788 globalCoverNode06789

theorem globalCoverNode06791 : (⟨(2539 / 8192), (5079 / 16384), (1759 / 2048), (14073 / 16384)⟩ : Rectangle).Covered :=
  globalBox3405 globalEscape1660

theorem globalCoverNode06792 : (⟨(2539 / 8192), (5079 / 16384), (14073 / 16384), (7037 / 8192)⟩ : Rectangle).Covered :=
  globalBox3406 globalEscape1661

theorem globalCoverNode06793 : (⟨(2539 / 8192), (5079 / 16384), (1759 / 2048), (7037 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (14073 / 16384) globalCoverNode06791 globalCoverNode06792

theorem globalCoverNode06794 : (⟨(5079 / 16384), (635 / 2048), (1759 / 2048), (14073 / 16384)⟩ : Rectangle).Covered :=
  globalBox3407 globalEscape1662

theorem globalCoverNode06795 : (⟨(5079 / 16384), (635 / 2048), (14073 / 16384), (7037 / 8192)⟩ : Rectangle).Covered :=
  globalBox3408 globalEscape1663

theorem globalCoverNode06796 : (⟨(5079 / 16384), (635 / 2048), (1759 / 2048), (7037 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (14073 / 16384) globalCoverNode06794 globalCoverNode06795

theorem globalCoverNode06797 : (⟨(2539 / 8192), (635 / 2048), (1759 / 2048), (7037 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (5079 / 16384) globalCoverNode06793 globalCoverNode06796

theorem globalCoverNode06798 : (⟨(2539 / 8192), (5079 / 16384), (7037 / 8192), (14075 / 16384)⟩ : Rectangle).Covered :=
  globalBox3409 globalEscape1664

theorem globalCoverNode06799 : (⟨(2539 / 8192), (5079 / 16384), (14075 / 16384), (3519 / 4096)⟩ : Rectangle).Covered :=
  globalBox3410 globalEscape1665

theorem globalCoverNode06800 : (⟨(2539 / 8192), (5079 / 16384), (7037 / 8192), (3519 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (14075 / 16384) globalCoverNode06798 globalCoverNode06799

theorem globalCoverNode06801 : (⟨(5079 / 16384), (635 / 2048), (7037 / 8192), (14075 / 16384)⟩ : Rectangle).Covered :=
  globalBox3411 globalEscape1666

theorem globalCoverNode06802 : (⟨(5079 / 16384), (635 / 2048), (14075 / 16384), (3519 / 4096)⟩ : Rectangle).Covered :=
  globalBox3412 globalEscape1667

theorem globalCoverNode06803 : (⟨(5079 / 16384), (635 / 2048), (7037 / 8192), (3519 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (14075 / 16384) globalCoverNode06801 globalCoverNode06802

theorem globalCoverNode06804 : (⟨(2539 / 8192), (635 / 2048), (7037 / 8192), (3519 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (5079 / 16384) globalCoverNode06800 globalCoverNode06803

theorem globalCoverNode06805 : (⟨(2539 / 8192), (635 / 2048), (1759 / 2048), (3519 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7037 / 8192) globalCoverNode06797 globalCoverNode06804

theorem globalCoverNode06806 : (⟨(1269 / 4096), (635 / 2048), (1759 / 2048), (3519 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (2539 / 8192) globalCoverNode06790 globalCoverNode06805

theorem globalCoverNode06807 : (⟨(1269 / 4096), (635 / 2048), (3519 / 4096), (55 / 64)⟩ : Rectangle).Covered :=
  globalBox3413 globalRepelling1618

theorem globalCoverNode06808 : (⟨(1269 / 4096), (635 / 2048), (1759 / 2048), (55 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3519 / 4096) globalCoverNode06806 globalCoverNode06807

theorem globalCoverNode06809 : (⟨(317 / 1024), (635 / 2048), (1759 / 2048), (55 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1269 / 4096) globalCoverNode06787 globalCoverNode06808

theorem globalCoverNode06810 : (⟨(317 / 1024), (635 / 2048), (879 / 1024), (55 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1759 / 2048) globalCoverNode06784 globalCoverNode06809

theorem globalCoverNode06811 : (⟨(635 / 2048), (2541 / 8192), (879 / 1024), (7033 / 8192)⟩ : Rectangle).Covered :=
  globalBox3414 globalRepelling1619

theorem globalCoverNode06812 : (⟨(635 / 2048), (2541 / 8192), (7033 / 8192), (3517 / 4096)⟩ : Rectangle).Covered :=
  globalBox3415 globalRepelling1620

theorem globalCoverNode06813 : (⟨(635 / 2048), (2541 / 8192), (879 / 1024), (3517 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7033 / 8192) globalCoverNode06811 globalCoverNode06812

theorem globalCoverNode06814 : (⟨(2541 / 8192), (1271 / 4096), (879 / 1024), (7033 / 8192)⟩ : Rectangle).Covered :=
  globalBox3416 globalRepelling1621

theorem globalCoverNode06815 : (⟨(2541 / 8192), (1271 / 4096), (7033 / 8192), (3517 / 4096)⟩ : Rectangle).Covered :=
  globalBox3417 globalRepelling1622

theorem globalCoverNode06816 : (⟨(2541 / 8192), (1271 / 4096), (879 / 1024), (3517 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7033 / 8192) globalCoverNode06814 globalCoverNode06815

theorem globalCoverNode06817 : (⟨(635 / 2048), (1271 / 4096), (879 / 1024), (3517 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (2541 / 8192) globalCoverNode06813 globalCoverNode06816

theorem globalCoverNode06818 : (⟨(635 / 2048), (2541 / 8192), (3517 / 4096), (7035 / 8192)⟩ : Rectangle).Covered :=
  globalBox3418 globalRepelling1623

theorem globalCoverNode06819 : (⟨(635 / 2048), (5081 / 16384), (7035 / 8192), (14071 / 16384)⟩ : Rectangle).Covered :=
  globalBox3419 globalEscape1668

theorem globalCoverNode06820 : (⟨(635 / 2048), (5081 / 16384), (14071 / 16384), (1759 / 2048)⟩ : Rectangle).Covered :=
  globalBox3420 globalEscape1669

theorem globalCoverNode06821 : (⟨(635 / 2048), (5081 / 16384), (7035 / 8192), (1759 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (14071 / 16384) globalCoverNode06819 globalCoverNode06820

theorem globalCoverNode06822 : (⟨(5081 / 16384), (2541 / 8192), (7035 / 8192), (14071 / 16384)⟩ : Rectangle).Covered :=
  globalBox3421 globalRepelling1624

theorem globalCoverNode06823 : (⟨(5081 / 16384), (2541 / 8192), (14071 / 16384), (1759 / 2048)⟩ : Rectangle).Covered :=
  globalBox3422 globalEscape1670

theorem globalCoverNode06824 : (⟨(5081 / 16384), (2541 / 8192), (7035 / 8192), (1759 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (14071 / 16384) globalCoverNode06822 globalCoverNode06823

theorem globalCoverNode06825 : (⟨(635 / 2048), (2541 / 8192), (7035 / 8192), (1759 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (5081 / 16384) globalCoverNode06821 globalCoverNode06824

theorem globalCoverNode06826 : (⟨(635 / 2048), (2541 / 8192), (3517 / 4096), (1759 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7035 / 8192) globalCoverNode06818 globalCoverNode06825

theorem globalCoverNode06827 : (⟨(2541 / 8192), (1271 / 4096), (3517 / 4096), (7035 / 8192)⟩ : Rectangle).Covered :=
  globalBox3423 globalRepelling1625

theorem globalCoverNode06828 : (⟨(2541 / 8192), (1271 / 4096), (7035 / 8192), (1759 / 2048)⟩ : Rectangle).Covered :=
  globalBox3424 globalRepelling1626

theorem globalCoverNode06829 : (⟨(2541 / 8192), (1271 / 4096), (3517 / 4096), (1759 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7035 / 8192) globalCoverNode06827 globalCoverNode06828

theorem globalCoverNode06830 : (⟨(635 / 2048), (1271 / 4096), (3517 / 4096), (1759 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (2541 / 8192) globalCoverNode06826 globalCoverNode06829

theorem globalCoverNode06831 : (⟨(635 / 2048), (1271 / 4096), (879 / 1024), (1759 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3517 / 4096) globalCoverNode06817 globalCoverNode06830

theorem globalCoverNode06832 : (⟨(1271 / 4096), (159 / 512), (879 / 1024), (3517 / 4096)⟩ : Rectangle).Covered :=
  globalBox3425 globalRepelling1627

theorem globalCoverNode06833 : (⟨(1271 / 4096), (159 / 512), (3517 / 4096), (1759 / 2048)⟩ : Rectangle).Covered :=
  globalBox3426 globalRepelling1628

theorem globalCoverNode06834 : (⟨(1271 / 4096), (159 / 512), (879 / 1024), (1759 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3517 / 4096) globalCoverNode06832 globalCoverNode06833

theorem globalCoverNode06835 : (⟨(635 / 2048), (159 / 512), (879 / 1024), (1759 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1271 / 4096) globalCoverNode06831 globalCoverNode06834

theorem globalCoverNode06836 : (⟨(635 / 2048), (5081 / 16384), (1759 / 2048), (14073 / 16384)⟩ : Rectangle).Covered :=
  globalBox3427 globalEscape1671

theorem globalCoverNode06837 : (⟨(635 / 2048), (5081 / 16384), (14073 / 16384), (7037 / 8192)⟩ : Rectangle).Covered :=
  globalBox3428 globalEscape1672

theorem globalCoverNode06838 : (⟨(635 / 2048), (5081 / 16384), (1759 / 2048), (7037 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (14073 / 16384) globalCoverNode06836 globalCoverNode06837

theorem globalCoverNode06839 : (⟨(5081 / 16384), (2541 / 8192), (1759 / 2048), (14073 / 16384)⟩ : Rectangle).Covered :=
  globalBox3429 globalEscape1673

theorem globalCoverNode06840 : (⟨(5081 / 16384), (2541 / 8192), (14073 / 16384), (7037 / 8192)⟩ : Rectangle).Covered :=
  globalBox3430 globalEscape1674

theorem globalCoverNode06841 : (⟨(5081 / 16384), (2541 / 8192), (1759 / 2048), (7037 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (14073 / 16384) globalCoverNode06839 globalCoverNode06840

theorem globalCoverNode06842 : (⟨(635 / 2048), (2541 / 8192), (1759 / 2048), (7037 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (5081 / 16384) globalCoverNode06838 globalCoverNode06841

theorem globalCoverNode06843 : (⟨(635 / 2048), (5081 / 16384), (7037 / 8192), (14075 / 16384)⟩ : Rectangle).Covered :=
  globalBox3431 globalEscape1675

theorem globalCoverNode06844 : (⟨(635 / 2048), (5081 / 16384), (14075 / 16384), (3519 / 4096)⟩ : Rectangle).Covered :=
  globalBox3432 globalEscape1676

theorem globalCoverNode06845 : (⟨(635 / 2048), (5081 / 16384), (7037 / 8192), (3519 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (14075 / 16384) globalCoverNode06843 globalCoverNode06844

theorem globalCoverNode06846 : (⟨(5081 / 16384), (2541 / 8192), (7037 / 8192), (14075 / 16384)⟩ : Rectangle).Covered :=
  globalBox3433 globalEscape1677

theorem globalCoverNode06847 : (⟨(5081 / 16384), (2541 / 8192), (14075 / 16384), (3519 / 4096)⟩ : Rectangle).Covered :=
  globalBox3434 globalEscape1678

theorem globalCoverNode06848 : (⟨(5081 / 16384), (2541 / 8192), (7037 / 8192), (3519 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (14075 / 16384) globalCoverNode06846 globalCoverNode06847

theorem globalCoverNode06849 : (⟨(635 / 2048), (2541 / 8192), (7037 / 8192), (3519 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (5081 / 16384) globalCoverNode06845 globalCoverNode06848

theorem globalCoverNode06850 : (⟨(635 / 2048), (2541 / 8192), (1759 / 2048), (3519 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7037 / 8192) globalCoverNode06842 globalCoverNode06849

theorem globalCoverNode06851 : (⟨(2541 / 8192), (5083 / 16384), (1759 / 2048), (14073 / 16384)⟩ : Rectangle).Covered :=
  globalBox3435 globalEscape1679

theorem globalCoverNode06852 : (⟨(2541 / 8192), (5083 / 16384), (14073 / 16384), (7037 / 8192)⟩ : Rectangle).Covered :=
  globalBox3436 globalEscape1680

theorem globalCoverNode06853 : (⟨(2541 / 8192), (5083 / 16384), (1759 / 2048), (7037 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (14073 / 16384) globalCoverNode06851 globalCoverNode06852

theorem globalCoverNode06854 : (⟨(5083 / 16384), (1271 / 4096), (1759 / 2048), (14073 / 16384)⟩ : Rectangle).Covered :=
  globalBox3437 globalRepelling1629

theorem globalCoverNode06855 : (⟨(5083 / 16384), (1271 / 4096), (14073 / 16384), (7037 / 8192)⟩ : Rectangle).Covered :=
  globalBox3438 globalEscape1681

theorem globalCoverNode06856 : (⟨(5083 / 16384), (1271 / 4096), (1759 / 2048), (7037 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (14073 / 16384) globalCoverNode06854 globalCoverNode06855

theorem globalCoverNode06857 : (⟨(2541 / 8192), (1271 / 4096), (1759 / 2048), (7037 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (5083 / 16384) globalCoverNode06853 globalCoverNode06856

theorem globalCoverNode06858 : (⟨(2541 / 8192), (5083 / 16384), (7037 / 8192), (14075 / 16384)⟩ : Rectangle).Covered :=
  globalBox3439 globalEscape1682

theorem globalCoverNode06859 : (⟨(2541 / 8192), (5083 / 16384), (14075 / 16384), (3519 / 4096)⟩ : Rectangle).Covered :=
  globalBox3440 globalEscape1683

theorem globalCoverNode06860 : (⟨(2541 / 8192), (5083 / 16384), (7037 / 8192), (3519 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (14075 / 16384) globalCoverNode06858 globalCoverNode06859

theorem globalCoverNode06861 : (⟨(5083 / 16384), (1271 / 4096), (7037 / 8192), (14075 / 16384)⟩ : Rectangle).Covered :=
  globalBox3441 globalEscape1684

theorem globalCoverNode06862 : (⟨(5083 / 16384), (1271 / 4096), (14075 / 16384), (3519 / 4096)⟩ : Rectangle).Covered :=
  globalBox3442 globalEscape1685

theorem globalCoverNode06863 : (⟨(5083 / 16384), (1271 / 4096), (7037 / 8192), (3519 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (14075 / 16384) globalCoverNode06861 globalCoverNode06862

theorem globalCoverNode06864 : (⟨(2541 / 8192), (1271 / 4096), (7037 / 8192), (3519 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (5083 / 16384) globalCoverNode06860 globalCoverNode06863

theorem globalCoverNode06865 : (⟨(2541 / 8192), (1271 / 4096), (1759 / 2048), (3519 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7037 / 8192) globalCoverNode06857 globalCoverNode06864

theorem globalCoverNode06866 : (⟨(635 / 2048), (1271 / 4096), (1759 / 2048), (3519 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (2541 / 8192) globalCoverNode06850 globalCoverNode06865

theorem globalCoverNode06867 : (⟨(635 / 2048), (5081 / 16384), (3519 / 4096), (14077 / 16384)⟩ : Rectangle).Covered :=
  globalBox3443 globalEscape1686

theorem globalCoverNode06868 : (⟨(635 / 2048), (5081 / 16384), (14077 / 16384), (7039 / 8192)⟩ : Rectangle).Covered :=
  globalBox3444 globalEscape1687

theorem globalCoverNode06869 : (⟨(635 / 2048), (5081 / 16384), (3519 / 4096), (7039 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (14077 / 16384) globalCoverNode06867 globalCoverNode06868

theorem globalCoverNode06870 : (⟨(5081 / 16384), (2541 / 8192), (3519 / 4096), (14077 / 16384)⟩ : Rectangle).Covered :=
  globalBox3445 globalEscape1688

theorem globalCoverNode06871 : (⟨(5081 / 16384), (2541 / 8192), (14077 / 16384), (7039 / 8192)⟩ : Rectangle).Covered :=
  globalBox3446 globalEscape1689

theorem globalCoverNode06872 : (⟨(5081 / 16384), (2541 / 8192), (3519 / 4096), (7039 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (14077 / 16384) globalCoverNode06870 globalCoverNode06871

theorem globalCoverNode06873 : (⟨(635 / 2048), (2541 / 8192), (3519 / 4096), (7039 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (5081 / 16384) globalCoverNode06869 globalCoverNode06872

theorem globalCoverNode06874 : (⟨(635 / 2048), (2541 / 8192), (7039 / 8192), (55 / 64)⟩ : Rectangle).Covered :=
  globalBox3447 globalRepelling1630

theorem globalCoverNode06875 : (⟨(635 / 2048), (2541 / 8192), (3519 / 4096), (55 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7039 / 8192) globalCoverNode06873 globalCoverNode06874

theorem globalCoverNode06876 : (⟨(2541 / 8192), (5083 / 16384), (3519 / 4096), (14077 / 16384)⟩ : Rectangle).Covered :=
  globalBox3448 globalEscape1690

theorem globalCoverNode06877 : (⟨(2541 / 8192), (5083 / 16384), (14077 / 16384), (7039 / 8192)⟩ : Rectangle).Covered :=
  globalBox3449 globalEscape1691

theorem globalCoverNode06878 : (⟨(2541 / 8192), (5083 / 16384), (3519 / 4096), (7039 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (14077 / 16384) globalCoverNode06876 globalCoverNode06877

theorem globalCoverNode06879 : (⟨(5083 / 16384), (1271 / 4096), (3519 / 4096), (14077 / 16384)⟩ : Rectangle).Covered :=
  globalBox3450 globalEscape1692

theorem globalCoverNode06880 : (⟨(5083 / 16384), (1271 / 4096), (14077 / 16384), (7039 / 8192)⟩ : Rectangle).Covered :=
  globalBox3451 globalEscape1693

theorem globalCoverNode06881 : (⟨(5083 / 16384), (1271 / 4096), (3519 / 4096), (7039 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (14077 / 16384) globalCoverNode06879 globalCoverNode06880

theorem globalCoverNode06882 : (⟨(2541 / 8192), (1271 / 4096), (3519 / 4096), (7039 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (5083 / 16384) globalCoverNode06878 globalCoverNode06881

theorem globalCoverNode06883 : (⟨(2541 / 8192), (5083 / 16384), (7039 / 8192), (14079 / 16384)⟩ : Rectangle).Covered :=
  globalBox3452 globalEscape1694

theorem globalCoverNode06884 : (⟨(2541 / 8192), (5083 / 16384), (14079 / 16384), (55 / 64)⟩ : Rectangle).Covered :=
  globalBox3453 globalEscape1695

theorem globalCoverNode06885 : (⟨(2541 / 8192), (5083 / 16384), (7039 / 8192), (55 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (14079 / 16384) globalCoverNode06883 globalCoverNode06884

theorem globalCoverNode06886 : (⟨(5083 / 16384), (1271 / 4096), (7039 / 8192), (14079 / 16384)⟩ : Rectangle).Covered :=
  globalBox3454 globalEscape1696

theorem globalCoverNode06887 : (⟨(5083 / 16384), (1271 / 4096), (14079 / 16384), (55 / 64)⟩ : Rectangle).Covered :=
  globalBox3455 globalEscape1697

theorem globalCoverNode06888 : (⟨(5083 / 16384), (1271 / 4096), (7039 / 8192), (55 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (14079 / 16384) globalCoverNode06886 globalCoverNode06887

theorem globalCoverNode06889 : (⟨(2541 / 8192), (1271 / 4096), (7039 / 8192), (55 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (5083 / 16384) globalCoverNode06885 globalCoverNode06888

theorem globalCoverNode06890 : (⟨(2541 / 8192), (1271 / 4096), (3519 / 4096), (55 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7039 / 8192) globalCoverNode06882 globalCoverNode06889

theorem globalCoverNode06891 : (⟨(635 / 2048), (1271 / 4096), (3519 / 4096), (55 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (2541 / 8192) globalCoverNode06875 globalCoverNode06890

theorem globalCoverNode06892 : (⟨(635 / 2048), (1271 / 4096), (1759 / 2048), (55 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3519 / 4096) globalCoverNode06866 globalCoverNode06891

theorem globalCoverNode06893 : (⟨(1271 / 4096), (2543 / 8192), (1759 / 2048), (7037 / 8192)⟩ : Rectangle).Covered :=
  globalBox3456 globalRepelling1631

theorem globalCoverNode06894 : (⟨(1271 / 4096), (2543 / 8192), (7037 / 8192), (3519 / 4096)⟩ : Rectangle).Covered :=
  globalBox3457 globalRepelling1632

theorem globalCoverNode06895 : (⟨(1271 / 4096), (2543 / 8192), (1759 / 2048), (3519 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7037 / 8192) globalCoverNode06893 globalCoverNode06894

theorem globalCoverNode06896 : (⟨(2543 / 8192), (159 / 512), (1759 / 2048), (7037 / 8192)⟩ : Rectangle).Covered :=
  globalBox3458 globalRepelling1633

theorem globalCoverNode06897 : (⟨(2543 / 8192), (159 / 512), (7037 / 8192), (3519 / 4096)⟩ : Rectangle).Covered :=
  globalBox3459 globalRepelling1634

theorem globalCoverNode06898 : (⟨(2543 / 8192), (159 / 512), (1759 / 2048), (3519 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7037 / 8192) globalCoverNode06896 globalCoverNode06897

theorem globalCoverNode06899 : (⟨(1271 / 4096), (159 / 512), (1759 / 2048), (3519 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (2543 / 8192) globalCoverNode06895 globalCoverNode06898

theorem globalCoverNode06900 : (⟨(1271 / 4096), (5085 / 16384), (3519 / 4096), (14077 / 16384)⟩ : Rectangle).Covered :=
  globalBox3460 globalEscape1698

theorem globalCoverNode06901 : (⟨(1271 / 4096), (5085 / 16384), (14077 / 16384), (7039 / 8192)⟩ : Rectangle).Covered :=
  globalBox3461 globalEscape1699

theorem globalCoverNode06902 : (⟨(1271 / 4096), (5085 / 16384), (3519 / 4096), (7039 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (14077 / 16384) globalCoverNode06900 globalCoverNode06901

theorem globalCoverNode06903 : (⟨(5085 / 16384), (2543 / 8192), (3519 / 4096), (14077 / 16384)⟩ : Rectangle).Covered :=
  globalBox3462 globalEscape1700

theorem globalCoverNode06904 : (⟨(5085 / 16384), (2543 / 8192), (14077 / 16384), (7039 / 8192)⟩ : Rectangle).Covered :=
  globalBox3463 globalEscape1701

theorem globalCoverNode06905 : (⟨(5085 / 16384), (2543 / 8192), (3519 / 4096), (7039 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (14077 / 16384) globalCoverNode06903 globalCoverNode06904

theorem globalCoverNode06906 : (⟨(1271 / 4096), (2543 / 8192), (3519 / 4096), (7039 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (5085 / 16384) globalCoverNode06902 globalCoverNode06905

theorem globalCoverNode06907 : (⟨(1271 / 4096), (5085 / 16384), (7039 / 8192), (14079 / 16384)⟩ : Rectangle).Covered :=
  globalBox3464 globalEscape1702

theorem globalCoverNode06908 : (⟨(1271 / 4096), (5085 / 16384), (14079 / 16384), (55 / 64)⟩ : Rectangle).Covered :=
  globalBox3465 globalEscape1703

theorem globalCoverNode06909 : (⟨(1271 / 4096), (5085 / 16384), (7039 / 8192), (55 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (14079 / 16384) globalCoverNode06907 globalCoverNode06908

theorem globalCoverNode06910 : (⟨(5085 / 16384), (2543 / 8192), (7039 / 8192), (14079 / 16384)⟩ : Rectangle).Covered :=
  globalBox3466 globalEscape1704

theorem globalCoverNode06911 : (⟨(5085 / 16384), (2543 / 8192), (14079 / 16384), (55 / 64)⟩ : Rectangle).Covered :=
  globalBox3467 globalEscape1705

end Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalParameterCover
