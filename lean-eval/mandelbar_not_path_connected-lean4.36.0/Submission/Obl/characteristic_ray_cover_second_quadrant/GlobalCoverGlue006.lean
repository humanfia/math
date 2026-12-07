import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_second_quadrant.GlobalBoxBatch019
import Submission.Obl.characteristic_ray_cover_second_quadrant.GlobalEscapeBatch010
import Submission.Obl.characteristic_ray_cover_second_quadrant.RepellingBatch0
import Submission.Obl.characteristic_ray_cover_second_quadrant.RepellingBatch1
import Submission.Obl.characteristic_ray_cover_second_quadrant.RepellingBatch2
import Submission.Obl.characteristic_ray_cover_second_quadrant.RepellingBatch3
import Submission.Obl.characteristic_ray_cover_second_quadrant.RepellingBatch4
import Submission.Obl.characteristic_ray_cover_second_quadrant.RepellingBatch5
import Submission.Obl.characteristic_ray_cover_second_quadrant.RepellingBatch6
import Submission.Obl.characteristic_ray_cover_second_quadrant.RepellingBatch7
import Submission.Obl.characteristic_ray_cover_second_quadrant.GlobalNotCommon00

open Submission.Obl.relative_characteristic_wake
open Submission.Obl.localized_attachment_neutral_data

namespace Submission.Obl.characteristic_ray_cover_second_quadrant.GlobalParameterCover

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalCoverNode01609 : (⟨-2, (-31 / 16), 0, (1 / 16)⟩ : Rectangle).Covered :=
  globalBox0805 globalRepelling0429

theorem globalCoverNode01610 : (⟨-2, (-63 / 32), (1 / 16), (3 / 32)⟩ : Rectangle).Covered :=
  globalBox0806 globalEscape0350

theorem globalCoverNode01611 : (⟨-2, (-63 / 32), (3 / 32), (1 / 8)⟩ : Rectangle).Covered :=
  globalBox0807 globalEscape0351

theorem globalCoverNode01612 : (⟨-2, (-63 / 32), (1 / 16), (1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 32) globalCoverNode01610 globalCoverNode01611

theorem globalCoverNode01613 : (⟨(-63 / 32), (-31 / 16), (1 / 16), (3 / 32)⟩ : Rectangle).Covered :=
  globalBox0808 globalEscape0352

theorem globalCoverNode01614 : (⟨(-63 / 32), (-31 / 16), (3 / 32), (1 / 8)⟩ : Rectangle).Covered :=
  globalBox0809 globalEscape0353

theorem globalCoverNode01615 : (⟨(-63 / 32), (-31 / 16), (1 / 16), (1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 32) globalCoverNode01613 globalCoverNode01614

theorem globalCoverNode01616 : (⟨-2, (-31 / 16), (1 / 16), (1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-63 / 32) globalCoverNode01612 globalCoverNode01615

theorem globalCoverNode01617 : (⟨-2, (-31 / 16), 0, (1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 16) globalCoverNode01609 globalCoverNode01616

theorem globalCoverNode01618 : (⟨(-31 / 16), (-61 / 32), 0, (1 / 32)⟩ : Rectangle).Covered :=
  globalBox0810 globalRepelling0430

theorem globalCoverNode01619 : (⟨(-31 / 16), (-61 / 32), (1 / 32), (1 / 16)⟩ : Rectangle).Covered :=
  globalBox0811 globalRepelling0431

theorem globalCoverNode01620 : (⟨(-31 / 16), (-61 / 32), 0, (1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 32) globalCoverNode01618 globalCoverNode01619

theorem globalCoverNode01621 : (⟨(-61 / 32), (-121 / 64), 0, (1 / 64)⟩ : Rectangle).Covered :=
  globalBox0812 globalRepelling0432

theorem globalCoverNode01622 : (⟨(-61 / 32), (-121 / 64), (1 / 64), (1 / 32)⟩ : Rectangle).Covered :=
  globalBox0813 globalRepelling0433

theorem globalCoverNode01623 : (⟨(-61 / 32), (-121 / 64), 0, (1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 64) globalCoverNode01621 globalCoverNode01622

theorem globalCoverNode01624 : (⟨(-121 / 64), (-15 / 8), 0, (1 / 64)⟩ : Rectangle).Covered :=
  globalBox0814 globalRepelling0434

theorem globalCoverNode01625 : (⟨(-121 / 64), (-15 / 8), (1 / 64), (1 / 32)⟩ : Rectangle).Covered :=
  globalBox0815 globalRepelling0435

theorem globalCoverNode01626 : (⟨(-121 / 64), (-15 / 8), 0, (1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 64) globalCoverNode01624 globalCoverNode01625

theorem globalCoverNode01627 : (⟨(-61 / 32), (-15 / 8), 0, (1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-121 / 64) globalCoverNode01623 globalCoverNode01626

theorem globalCoverNode01628 : (⟨(-61 / 32), (-121 / 64), (1 / 32), (3 / 64)⟩ : Rectangle).Covered :=
  globalBox0816 globalRepelling0436

theorem globalCoverNode01629 : (⟨(-61 / 32), (-121 / 64), (3 / 64), (1 / 16)⟩ : Rectangle).Covered :=
  globalBox0817 globalEscape0354

theorem globalCoverNode01630 : (⟨(-61 / 32), (-121 / 64), (1 / 32), (1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 64) globalCoverNode01628 globalCoverNode01629

theorem globalCoverNode01631 : (⟨(-121 / 64), (-15 / 8), (1 / 32), (3 / 64)⟩ : Rectangle).Covered :=
  globalBox0818 globalRepelling0437

theorem globalCoverNode01632 : (⟨(-121 / 64), (-15 / 8), (3 / 64), (1 / 16)⟩ : Rectangle).Covered :=
  globalBox0819 globalEscape0355

theorem globalCoverNode01633 : (⟨(-121 / 64), (-15 / 8), (1 / 32), (1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 64) globalCoverNode01631 globalCoverNode01632

theorem globalCoverNode01634 : (⟨(-61 / 32), (-15 / 8), (1 / 32), (1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-121 / 64) globalCoverNode01630 globalCoverNode01633

theorem globalCoverNode01635 : (⟨(-61 / 32), (-15 / 8), 0, (1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 32) globalCoverNode01627 globalCoverNode01634

theorem globalCoverNode01636 : (⟨(-31 / 16), (-15 / 8), 0, (1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-61 / 32) globalCoverNode01620 globalCoverNode01635

theorem globalCoverNode01637 : (⟨(-31 / 16), (-61 / 32), (1 / 16), (3 / 32)⟩ : Rectangle).Covered :=
  globalBox0820 globalEscape0356

theorem globalCoverNode01638 : (⟨(-31 / 16), (-61 / 32), (3 / 32), (1 / 8)⟩ : Rectangle).Covered :=
  globalBox0821 globalEscape0357

theorem globalCoverNode01639 : (⟨(-31 / 16), (-61 / 32), (1 / 16), (1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 32) globalCoverNode01637 globalCoverNode01638

theorem globalCoverNode01640 : (⟨(-61 / 32), (-121 / 64), (1 / 16), (3 / 32)⟩ : Rectangle).Covered :=
  globalBox0822 globalEscape0358

theorem globalCoverNode01641 : (⟨(-121 / 64), (-15 / 8), (1 / 16), (3 / 32)⟩ : Rectangle).Covered :=
  globalBox0823 globalEscape0359

theorem globalCoverNode01642 : (⟨(-61 / 32), (-15 / 8), (1 / 16), (3 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-121 / 64) globalCoverNode01640 globalCoverNode01641

theorem globalCoverNode01643 : (⟨(-61 / 32), (-15 / 8), (3 / 32), (1 / 8)⟩ : Rectangle).Covered :=
  globalBox0824 globalEscape0360

theorem globalCoverNode01644 : (⟨(-61 / 32), (-15 / 8), (1 / 16), (1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 32) globalCoverNode01642 globalCoverNode01643

theorem globalCoverNode01645 : (⟨(-31 / 16), (-15 / 8), (1 / 16), (1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-61 / 32) globalCoverNode01639 globalCoverNode01644

theorem globalCoverNode01646 : (⟨(-31 / 16), (-15 / 8), 0, (1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 16) globalCoverNode01636 globalCoverNode01645

theorem globalCoverNode01647 : (⟨-2, (-15 / 8), 0, (1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-31 / 16) globalCoverNode01617 globalCoverNode01646

theorem globalCoverNode01648 : (⟨-2, (-31 / 16), (1 / 8), (3 / 16)⟩ : Rectangle).Covered :=
  globalBox0825 globalEscape0361

theorem globalCoverNode01649 : (⟨-2, (-31 / 16), (3 / 16), (1 / 4)⟩ : Rectangle).Covered :=
  globalBox0826 globalEscape0362

theorem globalCoverNode01650 : (⟨-2, (-31 / 16), (1 / 8), (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 16) globalCoverNode01648 globalCoverNode01649

theorem globalCoverNode01651 : (⟨(-31 / 16), (-15 / 8), (1 / 8), (3 / 16)⟩ : Rectangle).Covered :=
  globalBox0827 globalEscape0363

theorem globalCoverNode01652 : (⟨(-31 / 16), (-15 / 8), (3 / 16), (1 / 4)⟩ : Rectangle).Covered :=
  globalBox0828 globalEscape0364

theorem globalCoverNode01653 : (⟨(-31 / 16), (-15 / 8), (1 / 8), (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 16) globalCoverNode01651 globalCoverNode01652

theorem globalCoverNode01654 : (⟨-2, (-15 / 8), (1 / 8), (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-31 / 16) globalCoverNode01650 globalCoverNode01653

theorem globalCoverNode01655 : (⟨-2, (-15 / 8), 0, (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 8) globalCoverNode01647 globalCoverNode01654

theorem globalCoverNode01656 : (⟨(-15 / 8), (-239 / 128), 0, (1 / 128)⟩ : Rectangle).Covered :=
  globalBox0829 globalRepelling0438

theorem globalCoverNode01657 : (⟨(-15 / 8), (-239 / 128), (1 / 128), (1 / 64)⟩ : Rectangle).Covered :=
  globalBox0830 globalRepelling0439

theorem globalCoverNode01658 : (⟨(-15 / 8), (-239 / 128), 0, (1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 128) globalCoverNode01656 globalCoverNode01657

theorem globalCoverNode01659 : (⟨(-239 / 128), (-119 / 64), 0, (1 / 128)⟩ : Rectangle).Covered :=
  globalBox0831 globalRepelling0440

theorem globalCoverNode01660 : (⟨(-239 / 128), (-119 / 64), (1 / 128), (1 / 64)⟩ : Rectangle).Covered :=
  globalBox0832 globalRepelling0441

theorem globalCoverNode01661 : (⟨(-239 / 128), (-119 / 64), 0, (1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 128) globalCoverNode01659 globalCoverNode01660

theorem globalCoverNode01662 : (⟨(-15 / 8), (-119 / 64), 0, (1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-239 / 128) globalCoverNode01658 globalCoverNode01661

theorem globalCoverNode01663 : (⟨(-15 / 8), (-239 / 128), (1 / 64), (3 / 128)⟩ : Rectangle).Covered :=
  globalBox0833 globalRepelling0442

theorem globalCoverNode01664 : (⟨(-15 / 8), (-239 / 128), (3 / 128), (1 / 32)⟩ : Rectangle).Covered :=
  globalBox0834 globalEscape0365

theorem globalCoverNode01665 : (⟨(-15 / 8), (-239 / 128), (1 / 64), (1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 128) globalCoverNode01663 globalCoverNode01664

theorem globalCoverNode01666 : (⟨(-239 / 128), (-119 / 64), (1 / 64), (3 / 128)⟩ : Rectangle).Covered :=
  globalBox0835 globalRepelling0443

theorem globalCoverNode01667 : (⟨(-239 / 128), (-119 / 64), (3 / 128), (1 / 32)⟩ : Rectangle).Covered :=
  globalBox0836 globalEscape0366

theorem globalCoverNode01668 : (⟨(-239 / 128), (-119 / 64), (1 / 64), (1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 128) globalCoverNode01666 globalCoverNode01667

theorem globalCoverNode01669 : (⟨(-15 / 8), (-119 / 64), (1 / 64), (1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-239 / 128) globalCoverNode01665 globalCoverNode01668

theorem globalCoverNode01670 : (⟨(-15 / 8), (-119 / 64), 0, (1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 64) globalCoverNode01662 globalCoverNode01669

theorem globalCoverNode01671 : (⟨(-119 / 64), (-475 / 256), 0, (1 / 256)⟩ : Rectangle).Covered :=
  globalBox0837 globalRepelling0444

theorem globalCoverNode01672 : (⟨(-119 / 64), (-475 / 256), (1 / 256), (1 / 128)⟩ : Rectangle).Covered :=
  globalBox0838 globalRepelling0445

theorem globalCoverNode01673 : (⟨(-119 / 64), (-475 / 256), 0, (1 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 256) globalCoverNode01671 globalCoverNode01672

theorem globalCoverNode01674 : (⟨(-475 / 256), (-237 / 128), 0, (1 / 256)⟩ : Rectangle).Covered :=
  globalBox0839 globalRepelling0446

theorem globalCoverNode01675 : (⟨(-475 / 256), (-237 / 128), (1 / 256), (1 / 128)⟩ : Rectangle).Covered :=
  globalBox0840 globalRepelling0447

theorem globalCoverNode01676 : (⟨(-475 / 256), (-237 / 128), 0, (1 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 256) globalCoverNode01674 globalCoverNode01675

theorem globalCoverNode01677 : (⟨(-119 / 64), (-237 / 128), 0, (1 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-475 / 256) globalCoverNode01673 globalCoverNode01676

theorem globalCoverNode01678 : (⟨(-119 / 64), (-475 / 256), (1 / 128), (3 / 256)⟩ : Rectangle).Covered :=
  globalBox0841 globalRepelling0448

theorem globalCoverNode01679 : (⟨(-119 / 64), (-475 / 256), (3 / 256), (1 / 64)⟩ : Rectangle).Covered :=
  globalBox0842 globalEscape0367

theorem globalCoverNode01680 : (⟨(-119 / 64), (-475 / 256), (1 / 128), (1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 256) globalCoverNode01678 globalCoverNode01679

theorem globalCoverNode01681 : (⟨(-475 / 256), (-237 / 128), (1 / 128), (3 / 256)⟩ : Rectangle).Covered :=
  globalBox0843 globalRepelling0449

theorem globalCoverNode01682 : (⟨(-475 / 256), (-237 / 128), (3 / 256), (1 / 64)⟩ : Rectangle).Covered :=
  globalBox0844 globalEscape0368

theorem globalCoverNode01683 : (⟨(-475 / 256), (-237 / 128), (1 / 128), (1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 256) globalCoverNode01681 globalCoverNode01682

theorem globalCoverNode01684 : (⟨(-119 / 64), (-237 / 128), (1 / 128), (1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-475 / 256) globalCoverNode01680 globalCoverNode01683

theorem globalCoverNode01685 : (⟨(-119 / 64), (-237 / 128), 0, (1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 128) globalCoverNode01677 globalCoverNode01684

theorem globalCoverNode01686 : (⟨(-237 / 128), (-947 / 512), 0, (1 / 512)⟩ : Rectangle).Covered :=
  globalBox0845 globalRepelling0450

theorem globalCoverNode01687 : (⟨(-237 / 128), (-947 / 512), (1 / 512), (1 / 256)⟩ : Rectangle).Covered :=
  globalBox0846 globalRepelling0451

theorem globalCoverNode01688 : (⟨(-237 / 128), (-947 / 512), 0, (1 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 512) globalCoverNode01686 globalCoverNode01687

theorem globalCoverNode01689 : (⟨(-947 / 512), (-1893 / 1024), 0, (1 / 1024)⟩ : Rectangle).Covered :=
  globalBox0847 globalRepelling0452

theorem globalCoverNode01690 : (⟨(-947 / 512), (-1893 / 1024), (1 / 1024), (1 / 512)⟩ : Rectangle).Covered :=
  globalBox0848 globalRepelling0453

theorem globalCoverNode01691 : (⟨(-947 / 512), (-1893 / 1024), 0, (1 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 1024) globalCoverNode01689 globalCoverNode01690

theorem globalCoverNode01692 : (⟨(-1893 / 1024), (-473 / 256), 0, (1 / 1024)⟩ : Rectangle).Covered :=
  globalBox0849 globalRepelling0454

theorem globalCoverNode01693 : (⟨(-1893 / 1024), (-473 / 256), (1 / 1024), (1 / 512)⟩ : Rectangle).Covered :=
  globalBox0850 globalRepelling0455

theorem globalCoverNode01694 : (⟨(-1893 / 1024), (-473 / 256), 0, (1 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 1024) globalCoverNode01692 globalCoverNode01693

theorem globalCoverNode01695 : (⟨(-947 / 512), (-473 / 256), 0, (1 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1893 / 1024) globalCoverNode01691 globalCoverNode01694

theorem globalCoverNode01696 : (⟨(-947 / 512), (-1893 / 1024), (1 / 512), (3 / 1024)⟩ : Rectangle).Covered :=
  globalBox0851 globalRepelling0456

theorem globalCoverNode01697 : (⟨(-947 / 512), (-1893 / 1024), (3 / 1024), (1 / 256)⟩ : Rectangle).Covered :=
  globalBox0852 globalEscape0369

theorem globalCoverNode01698 : (⟨(-947 / 512), (-1893 / 1024), (1 / 512), (1 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 1024) globalCoverNode01696 globalCoverNode01697

theorem globalCoverNode01699 : (⟨(-1893 / 1024), (-473 / 256), (1 / 512), (3 / 1024)⟩ : Rectangle).Covered :=
  globalBox0853 globalRepelling0457

theorem globalCoverNode01700 : (⟨(-1893 / 1024), (-473 / 256), (3 / 1024), (1 / 256)⟩ : Rectangle).Covered :=
  globalBox0854 globalEscape0370

theorem globalCoverNode01701 : (⟨(-1893 / 1024), (-473 / 256), (1 / 512), (1 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 1024) globalCoverNode01699 globalCoverNode01700

theorem globalCoverNode01702 : (⟨(-947 / 512), (-473 / 256), (1 / 512), (1 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1893 / 1024) globalCoverNode01698 globalCoverNode01701

theorem globalCoverNode01703 : (⟨(-947 / 512), (-473 / 256), 0, (1 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 512) globalCoverNode01695 globalCoverNode01702

theorem globalCoverNode01704 : (⟨(-237 / 128), (-473 / 256), 0, (1 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-947 / 512) globalCoverNode01688 globalCoverNode01703

theorem globalCoverNode01705 : (⟨(-237 / 128), (-947 / 512), (1 / 256), (3 / 512)⟩ : Rectangle).Covered :=
  globalBox0855 globalRepelling0458

theorem globalCoverNode01706 : (⟨(-237 / 128), (-947 / 512), (3 / 512), (1 / 128)⟩ : Rectangle).Covered :=
  globalBox0856 globalRepelling0459

theorem globalCoverNode01707 : (⟨(-237 / 128), (-947 / 512), (1 / 256), (1 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 512) globalCoverNode01705 globalCoverNode01706

theorem globalCoverNode01708 : (⟨(-947 / 512), (-1893 / 1024), (1 / 256), (5 / 1024)⟩ : Rectangle).Covered :=
  globalBox0857 globalEscape0371

theorem globalCoverNode01709 : (⟨(-947 / 512), (-1893 / 1024), (5 / 1024), (3 / 512)⟩ : Rectangle).Covered :=
  globalBox0858 globalEscape0372

theorem globalCoverNode01710 : (⟨(-947 / 512), (-1893 / 1024), (1 / 256), (3 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (5 / 1024) globalCoverNode01708 globalCoverNode01709

theorem globalCoverNode01711 : (⟨(-1893 / 1024), (-473 / 256), (1 / 256), (5 / 1024)⟩ : Rectangle).Covered :=
  globalBox0859 globalEscape0373

theorem globalCoverNode01712 : (⟨(-1893 / 1024), (-473 / 256), (5 / 1024), (3 / 512)⟩ : Rectangle).Covered :=
  globalBox0860 globalEscape0374

theorem globalCoverNode01713 : (⟨(-1893 / 1024), (-473 / 256), (1 / 256), (3 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (5 / 1024) globalCoverNode01711 globalCoverNode01712

theorem globalCoverNode01714 : (⟨(-947 / 512), (-473 / 256), (1 / 256), (3 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1893 / 1024) globalCoverNode01710 globalCoverNode01713

theorem globalCoverNode01715 : (⟨(-947 / 512), (-473 / 256), (3 / 512), (1 / 128)⟩ : Rectangle).Covered :=
  globalBox0861 globalRepelling0460

theorem globalCoverNode01716 : (⟨(-947 / 512), (-473 / 256), (1 / 256), (1 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 512) globalCoverNode01714 globalCoverNode01715

theorem globalCoverNode01717 : (⟨(-237 / 128), (-473 / 256), (1 / 256), (1 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-947 / 512) globalCoverNode01707 globalCoverNode01716

theorem globalCoverNode01718 : (⟨(-237 / 128), (-473 / 256), 0, (1 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 256) globalCoverNode01704 globalCoverNode01717

theorem globalCoverNode01719 : (⟨(-473 / 256), (-3783 / 2048), 0, (1 / 2048)⟩ : Rectangle).Covered :=
  globalBox0862 globalRepelling0461

theorem globalCoverNode01720 : (⟨(-473 / 256), (-3783 / 2048), (1 / 2048), (1 / 1024)⟩ : Rectangle).Covered :=
  globalBox0863 globalRepelling0462

theorem globalCoverNode01721 : (⟨(-473 / 256), (-3783 / 2048), 0, (1 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 2048) globalCoverNode01719 globalCoverNode01720

theorem globalCoverNode01722 : (⟨(-3783 / 2048), (-1891 / 1024), 0, (1 / 2048)⟩ : Rectangle).Covered :=
  globalBox0864 globalNotCommon00

theorem globalCoverNode01723 : (⟨(-3783 / 2048), (-7565 / 4096), (1 / 2048), (3 / 4096)⟩ : Rectangle).Covered :=
  globalBox0865 globalNotCommon00

theorem globalCoverNode01724 : (⟨(-3783 / 2048), (-7565 / 4096), (3 / 4096), (1 / 1024)⟩ : Rectangle).Covered :=
  globalBox0866 globalEscape0375

theorem globalCoverNode01725 : (⟨(-3783 / 2048), (-7565 / 4096), (1 / 2048), (1 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 4096) globalCoverNode01723 globalCoverNode01724

theorem globalCoverNode01726 : (⟨(-7565 / 4096), (-1891 / 1024), (1 / 2048), (3 / 4096)⟩ : Rectangle).Covered :=
  globalBox0867 globalNotCommon00

theorem globalCoverNode01727 : (⟨(-7565 / 4096), (-1891 / 1024), (3 / 4096), (1 / 1024)⟩ : Rectangle).Covered :=
  globalBox0868 globalEscape0376

theorem globalCoverNode01728 : (⟨(-7565 / 4096), (-1891 / 1024), (1 / 2048), (1 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 4096) globalCoverNode01726 globalCoverNode01727

theorem globalCoverNode01729 : (⟨(-3783 / 2048), (-1891 / 1024), (1 / 2048), (1 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-7565 / 4096) globalCoverNode01725 globalCoverNode01728

theorem globalCoverNode01730 : (⟨(-3783 / 2048), (-1891 / 1024), 0, (1 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 2048) globalCoverNode01722 globalCoverNode01729

theorem globalCoverNode01731 : (⟨(-473 / 256), (-1891 / 1024), 0, (1 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-3783 / 2048) globalCoverNode01721 globalCoverNode01730

theorem globalCoverNode01732 : (⟨(-473 / 256), (-3783 / 2048), (1 / 1024), (3 / 2048)⟩ : Rectangle).Covered :=
  globalBox0869 globalRepelling0463

theorem globalCoverNode01733 : (⟨(-473 / 256), (-3783 / 2048), (3 / 2048), (1 / 512)⟩ : Rectangle).Covered :=
  globalBox0870 globalRepelling0464

theorem globalCoverNode01734 : (⟨(-473 / 256), (-3783 / 2048), (1 / 1024), (1 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 2048) globalCoverNode01732 globalCoverNode01733

theorem globalCoverNode01735 : (⟨(-3783 / 2048), (-1891 / 1024), (1 / 1024), (3 / 2048)⟩ : Rectangle).Covered :=
  globalBox0871 globalRepelling0465

theorem globalCoverNode01736 : (⟨(-3783 / 2048), (-1891 / 1024), (3 / 2048), (1 / 512)⟩ : Rectangle).Covered :=
  globalBox0872 globalRepelling0466

theorem globalCoverNode01737 : (⟨(-3783 / 2048), (-1891 / 1024), (1 / 1024), (1 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 2048) globalCoverNode01735 globalCoverNode01736

theorem globalCoverNode01738 : (⟨(-473 / 256), (-1891 / 1024), (1 / 1024), (1 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-3783 / 2048) globalCoverNode01734 globalCoverNode01737

theorem globalCoverNode01739 : (⟨(-473 / 256), (-1891 / 1024), 0, (1 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 1024) globalCoverNode01731 globalCoverNode01738

theorem globalCoverNode01740 : (⟨(-1891 / 1024), (-3781 / 2048), 0, (1 / 2048)⟩ : Rectangle).Covered :=
  globalBox0873 globalNotCommon00

theorem globalCoverNode01741 : (⟨(-1891 / 1024), (-7563 / 4096), (1 / 2048), (1 / 1024)⟩ : Rectangle).Covered :=
  globalBox0874 globalNotCommon00

theorem globalCoverNode01742 : (⟨(-7563 / 4096), (-3781 / 2048), (1 / 2048), (3 / 4096)⟩ : Rectangle).Covered :=
  globalBox0875 globalNotCommon00

theorem globalCoverNode01743 : (⟨(-7563 / 4096), (-3781 / 2048), (3 / 4096), (1 / 1024)⟩ : Rectangle).Covered :=
  globalBox0876 globalEscape0377

theorem globalCoverNode01744 : (⟨(-7563 / 4096), (-3781 / 2048), (1 / 2048), (1 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 4096) globalCoverNode01742 globalCoverNode01743

theorem globalCoverNode01745 : (⟨(-1891 / 1024), (-3781 / 2048), (1 / 2048), (1 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-7563 / 4096) globalCoverNode01741 globalCoverNode01744

theorem globalCoverNode01746 : (⟨(-1891 / 1024), (-3781 / 2048), 0, (1 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 2048) globalCoverNode01740 globalCoverNode01745

theorem globalCoverNode01747 : (⟨(-3781 / 2048), (-7561 / 4096), 0, (1 / 2048)⟩ : Rectangle).Covered :=
  globalBox0877 globalNotCommon00

theorem globalCoverNode01748 : (⟨(-7561 / 4096), (-945 / 512), 0, (1 / 4096)⟩ : Rectangle).Covered :=
  globalBox0878 globalNotCommon00

theorem globalCoverNode01749 : (⟨(-7561 / 4096), (-15121 / 8192), (1 / 4096), (1 / 2048)⟩ : Rectangle).Covered :=
  globalBox0879 globalNotCommon00

theorem globalCoverNode01750 : (⟨(-15121 / 8192), (-945 / 512), (1 / 4096), (3 / 8192)⟩ : Rectangle).Covered :=
  globalBox0880 globalNotCommon00

theorem globalCoverNode01751 : (⟨(-15121 / 8192), (-945 / 512), (3 / 8192), (1 / 2048)⟩ : Rectangle).Covered :=
  globalBox0881 globalRepelling0467

theorem globalCoverNode01752 : (⟨(-15121 / 8192), (-945 / 512), (1 / 4096), (1 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 8192) globalCoverNode01750 globalCoverNode01751

theorem globalCoverNode01753 : (⟨(-7561 / 4096), (-945 / 512), (1 / 4096), (1 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-15121 / 8192) globalCoverNode01749 globalCoverNode01752

theorem globalCoverNode01754 : (⟨(-7561 / 4096), (-945 / 512), 0, (1 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 4096) globalCoverNode01748 globalCoverNode01753

theorem globalCoverNode01755 : (⟨(-3781 / 2048), (-945 / 512), 0, (1 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-7561 / 4096) globalCoverNode01747 globalCoverNode01754

theorem globalCoverNode01756 : (⟨(-3781 / 2048), (-7561 / 4096), (1 / 2048), (3 / 4096)⟩ : Rectangle).Covered :=
  globalBox0882 globalNotCommon00

theorem globalCoverNode01757 : (⟨(-3781 / 2048), (-7561 / 4096), (3 / 4096), (1 / 1024)⟩ : Rectangle).Covered :=
  globalBox0883 globalEscape0378

theorem globalCoverNode01758 : (⟨(-3781 / 2048), (-7561 / 4096), (1 / 2048), (1 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 4096) globalCoverNode01756 globalCoverNode01757

theorem globalCoverNode01759 : (⟨(-7561 / 4096), (-15121 / 8192), (1 / 2048), (5 / 8192)⟩ : Rectangle).Covered :=
  globalBox0884 globalEscape0379

theorem globalCoverNode01760 : (⟨(-7561 / 4096), (-15121 / 8192), (5 / 8192), (3 / 4096)⟩ : Rectangle).Covered :=
  globalBox0885 globalEscape0380

theorem globalCoverNode01761 : (⟨(-7561 / 4096), (-15121 / 8192), (1 / 2048), (3 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (5 / 8192) globalCoverNode01759 globalCoverNode01760

theorem globalCoverNode01762 : (⟨(-15121 / 8192), (-945 / 512), (1 / 2048), (5 / 8192)⟩ : Rectangle).Covered :=
  globalBox0886 globalEscape0381

theorem globalCoverNode01763 : (⟨(-15121 / 8192), (-945 / 512), (5 / 8192), (3 / 4096)⟩ : Rectangle).Covered :=
  globalBox0887 globalEscape0382

theorem globalCoverNode01764 : (⟨(-15121 / 8192), (-945 / 512), (1 / 2048), (3 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (5 / 8192) globalCoverNode01762 globalCoverNode01763

theorem globalCoverNode01765 : (⟨(-7561 / 4096), (-945 / 512), (1 / 2048), (3 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-15121 / 8192) globalCoverNode01761 globalCoverNode01764

theorem globalCoverNode01766 : (⟨(-7561 / 4096), (-945 / 512), (3 / 4096), (1 / 1024)⟩ : Rectangle).Covered :=
  globalBox0888 globalEscape0383

theorem globalCoverNode01767 : (⟨(-7561 / 4096), (-945 / 512), (1 / 2048), (1 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 4096) globalCoverNode01765 globalCoverNode01766

theorem globalCoverNode01768 : (⟨(-3781 / 2048), (-945 / 512), (1 / 2048), (1 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-7561 / 4096) globalCoverNode01758 globalCoverNode01767

theorem globalCoverNode01769 : (⟨(-3781 / 2048), (-945 / 512), 0, (1 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 2048) globalCoverNode01755 globalCoverNode01768

theorem globalCoverNode01770 : (⟨(-1891 / 1024), (-945 / 512), 0, (1 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-3781 / 2048) globalCoverNode01746 globalCoverNode01769

theorem globalCoverNode01771 : (⟨(-1891 / 1024), (-7563 / 4096), (1 / 1024), (3 / 2048)⟩ : Rectangle).Covered :=
  globalBox0889 globalEscape0384

theorem globalCoverNode01772 : (⟨(-7563 / 4096), (-3781 / 2048), (1 / 1024), (3 / 2048)⟩ : Rectangle).Covered :=
  globalBox0890 globalEscape0385

theorem globalCoverNode01773 : (⟨(-1891 / 1024), (-3781 / 2048), (1 / 1024), (3 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-7563 / 4096) globalCoverNode01771 globalCoverNode01772

theorem globalCoverNode01774 : (⟨(-1891 / 1024), (-7563 / 4096), (3 / 2048), (1 / 512)⟩ : Rectangle).Covered :=
  globalBox0891 globalEscape0386

theorem globalCoverNode01775 : (⟨(-7563 / 4096), (-3781 / 2048), (3 / 2048), (1 / 512)⟩ : Rectangle).Covered :=
  globalBox0892 globalEscape0387

theorem globalCoverNode01776 : (⟨(-1891 / 1024), (-3781 / 2048), (3 / 2048), (1 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-7563 / 4096) globalCoverNode01774 globalCoverNode01775

theorem globalCoverNode01777 : (⟨(-1891 / 1024), (-3781 / 2048), (1 / 1024), (1 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 2048) globalCoverNode01773 globalCoverNode01776

theorem globalCoverNode01778 : (⟨(-3781 / 2048), (-7561 / 4096), (1 / 1024), (3 / 2048)⟩ : Rectangle).Covered :=
  globalBox0893 globalEscape0388

theorem globalCoverNode01779 : (⟨(-7561 / 4096), (-945 / 512), (1 / 1024), (5 / 4096)⟩ : Rectangle).Covered :=
  globalBox0894 globalEscape0389

theorem globalCoverNode01780 : (⟨(-7561 / 4096), (-945 / 512), (5 / 4096), (3 / 2048)⟩ : Rectangle).Covered :=
  globalBox0895 globalEscape0390

theorem globalCoverNode01781 : (⟨(-7561 / 4096), (-945 / 512), (1 / 1024), (3 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (5 / 4096) globalCoverNode01779 globalCoverNode01780

theorem globalCoverNode01782 : (⟨(-3781 / 2048), (-945 / 512), (1 / 1024), (3 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-7561 / 4096) globalCoverNode01778 globalCoverNode01781

theorem globalCoverNode01783 : (⟨(-3781 / 2048), (-7561 / 4096), (3 / 2048), (1 / 512)⟩ : Rectangle).Covered :=
  globalBox0896 globalEscape0391

theorem globalCoverNode01784 : (⟨(-7561 / 4096), (-945 / 512), (3 / 2048), (1 / 512)⟩ : Rectangle).Covered :=
  globalBox0897 globalEscape0392

theorem globalCoverNode01785 : (⟨(-3781 / 2048), (-945 / 512), (3 / 2048), (1 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-7561 / 4096) globalCoverNode01783 globalCoverNode01784

theorem globalCoverNode01786 : (⟨(-3781 / 2048), (-945 / 512), (1 / 1024), (1 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 2048) globalCoverNode01782 globalCoverNode01785

theorem globalCoverNode01787 : (⟨(-1891 / 1024), (-945 / 512), (1 / 1024), (1 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-3781 / 2048) globalCoverNode01777 globalCoverNode01786

theorem globalCoverNode01788 : (⟨(-1891 / 1024), (-945 / 512), 0, (1 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 1024) globalCoverNode01770 globalCoverNode01787

theorem globalCoverNode01789 : (⟨(-473 / 256), (-945 / 512), 0, (1 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1891 / 1024) globalCoverNode01739 globalCoverNode01788

theorem globalCoverNode01790 : (⟨(-473 / 256), (-3783 / 2048), (1 / 512), (5 / 2048)⟩ : Rectangle).Covered :=
  globalBox0898 globalEscape0393

theorem globalCoverNode01791 : (⟨(-473 / 256), (-3783 / 2048), (5 / 2048), (3 / 1024)⟩ : Rectangle).Covered :=
  globalBox0899 globalEscape0394

end Submission.Obl.characteristic_ray_cover_second_quadrant.GlobalParameterCover
