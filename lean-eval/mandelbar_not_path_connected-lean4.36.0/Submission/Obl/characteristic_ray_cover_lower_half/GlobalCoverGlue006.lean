import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalBoxBatch006
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalCoverGlue000
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalCoverGlue005
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalEscapeBatch002
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalRepellingBatch0050
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalRepellingBatch0051
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalRepellingBatch0052
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalRepellingBatch0053

open Submission.Obl.attachment_periodic_access_height

namespace Submission.Obl.characteristic_ray_cover_lower_half.GlobalParameterCover

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalCoverNode01536 : (⟨(-11 / 8), (-21 / 16), (-1 / 8), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 16) globalCoverNode01534 globalCoverNode01535

theorem globalCoverNode01537 : (⟨(-21 / 16), (-5 / 4), (-1 / 8), (-1 / 16)⟩ : Rectangle).Covered :=
  globalBox0772 globalRepelling0405

theorem globalCoverNode01538 : (⟨(-21 / 16), (-5 / 4), (-1 / 16), 0⟩ : Rectangle).Covered :=
  globalBox0773 globalRepelling0406

theorem globalCoverNode01539 : (⟨(-21 / 16), (-5 / 4), (-1 / 8), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 16) globalCoverNode01537 globalCoverNode01538

theorem globalCoverNode01540 : (⟨(-11 / 8), (-5 / 4), (-1 / 8), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-21 / 16) globalCoverNode01536 globalCoverNode01539

theorem globalCoverNode01541 : (⟨(-11 / 8), (-5 / 4), (-1 / 4), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 8) globalCoverNode01533 globalCoverNode01540

theorem globalCoverNode01542 : (⟨(-3 / 2), (-5 / 4), (-1 / 4), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-11 / 8) globalCoverNode01532 globalCoverNode01541

theorem globalCoverNode01543 : (⟨(-3 / 2), (-5 / 4), (-1 / 2), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 4) globalCoverNode01517 globalCoverNode01542

theorem globalCoverNode01544 : (⟨(-5 / 4), -1, (-1 / 2), (-1 / 4)⟩ : Rectangle).Covered :=
  globalBox0774 globalRepelling0407

theorem globalCoverNode01545 : (⟨(-5 / 4), (-9 / 8), (-1 / 4), (-1 / 8)⟩ : Rectangle).Covered :=
  globalBox0775 globalRepelling0408

theorem globalCoverNode01546 : (⟨(-5 / 4), (-9 / 8), (-1 / 8), 0⟩ : Rectangle).Covered :=
  globalBox0776 globalRepelling0409

theorem globalCoverNode01547 : (⟨(-5 / 4), (-9 / 8), (-1 / 4), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 8) globalCoverNode01545 globalCoverNode01546

theorem globalCoverNode01548 : (⟨(-9 / 8), -1, (-1 / 4), (-1 / 8)⟩ : Rectangle).Covered :=
  globalBox0777 globalRepelling0410

theorem globalCoverNode01549 : (⟨(-9 / 8), -1, (-1 / 8), 0⟩ : Rectangle).Covered :=
  globalBox0778 globalRepelling0411

theorem globalCoverNode01550 : (⟨(-9 / 8), -1, (-1 / 4), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 8) globalCoverNode01548 globalCoverNode01549

theorem globalCoverNode01551 : (⟨(-5 / 4), -1, (-1 / 4), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-9 / 8) globalCoverNode01547 globalCoverNode01550

theorem globalCoverNode01552 : (⟨(-5 / 4), -1, (-1 / 2), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 4) globalCoverNode01544 globalCoverNode01551

theorem globalCoverNode01553 : (⟨(-3 / 2), -1, (-1 / 2), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-5 / 4) globalCoverNode01543 globalCoverNode01552

theorem globalCoverNode01554 : (⟨(-3 / 2), -1, -1, 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 2) globalCoverNode01516 globalCoverNode01553

theorem globalCoverNode01555 : (⟨-2, -1, -1, 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-3 / 2) globalCoverNode01509 globalCoverNode01554

theorem globalCoverNode01556 : (⟨-2, -1, -2, 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1) globalCoverNode00002 globalCoverNode01555

theorem globalCoverNode01557 : (⟨-1, (-1 / 2), -2, (-3 / 2)⟩ : Rectangle).Covered :=
  globalBox0779 globalEscape0341

theorem globalCoverNode01558 : (⟨-1, (-1 / 2), (-3 / 2), -1⟩ : Rectangle).Covered :=
  globalBox0780 globalEscape0342

theorem globalCoverNode01559 : (⟨-1, (-1 / 2), -2, -1⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-3 / 2) globalCoverNode01557 globalCoverNode01558

theorem globalCoverNode01560 : (⟨(-1 / 2), 0, -2, (-3 / 2)⟩ : Rectangle).Covered :=
  globalBox0781 globalEscape0343

theorem globalCoverNode01561 : (⟨(-1 / 2), (-1 / 4), (-3 / 2), (-5 / 4)⟩ : Rectangle).Covered :=
  globalBox0782 globalEscape0344

theorem globalCoverNode01562 : (⟨(-1 / 2), (-1 / 4), (-5 / 4), -1⟩ : Rectangle).Covered :=
  globalBox0783 globalEscape0345

theorem globalCoverNode01563 : (⟨(-1 / 2), (-1 / 4), (-3 / 2), -1⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-5 / 4) globalCoverNode01561 globalCoverNode01562

theorem globalCoverNode01564 : (⟨(-1 / 4), 0, (-3 / 2), (-5 / 4)⟩ : Rectangle).Covered :=
  globalBox0784 globalEscape0346

theorem globalCoverNode01565 : (⟨(-1 / 4), 0, (-5 / 4), -1⟩ : Rectangle).Covered :=
  globalBox0785 globalEscape0347

theorem globalCoverNode01566 : (⟨(-1 / 4), 0, (-3 / 2), -1⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-5 / 4) globalCoverNode01564 globalCoverNode01565

theorem globalCoverNode01567 : (⟨(-1 / 2), 0, (-3 / 2), -1⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1 / 4) globalCoverNode01563 globalCoverNode01566

theorem globalCoverNode01568 : (⟨(-1 / 2), 0, -2, -1⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-3 / 2) globalCoverNode01560 globalCoverNode01567

theorem globalCoverNode01569 : (⟨-1, 0, -2, -1⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1 / 2) globalCoverNode01559 globalCoverNode01568

theorem globalCoverNode01570 : (⟨-1, (-3 / 4), -1, (-3 / 4)⟩ : Rectangle).Covered :=
  globalBox0786 globalEscape0348

theorem globalCoverNode01571 : (⟨-1, (-3 / 4), (-3 / 4), (-1 / 2)⟩ : Rectangle).Covered :=
  globalBox0787 globalRepelling0412

theorem globalCoverNode01572 : (⟨-1, (-3 / 4), -1, (-1 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-3 / 4) globalCoverNode01570 globalCoverNode01571

theorem globalCoverNode01573 : (⟨(-3 / 4), (-1 / 2), -1, (-3 / 4)⟩ : Rectangle).Covered :=
  globalBox0788 globalEscape0349

theorem globalCoverNode01574 : (⟨(-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2)⟩ : Rectangle).Covered :=
  globalBox0789 globalRepelling0413

theorem globalCoverNode01575 : (⟨(-3 / 4), (-1 / 2), -1, (-1 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-3 / 4) globalCoverNode01573 globalCoverNode01574

theorem globalCoverNode01576 : (⟨-1, (-1 / 2), -1, (-1 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-3 / 4) globalCoverNode01572 globalCoverNode01575

theorem globalCoverNode01577 : (⟨-1, (-3 / 4), (-1 / 2), (-1 / 4)⟩ : Rectangle).Covered :=
  globalBox0790 globalRepelling0414

theorem globalCoverNode01578 : (⟨-1, (-7 / 8), (-1 / 4), (-1 / 8)⟩ : Rectangle).Covered :=
  globalBox0791 globalRepelling0415

theorem globalCoverNode01579 : (⟨-1, (-7 / 8), (-1 / 8), 0⟩ : Rectangle).Covered :=
  globalBox0792 globalRepelling0416

theorem globalCoverNode01580 : (⟨-1, (-7 / 8), (-1 / 4), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 8) globalCoverNode01578 globalCoverNode01579

theorem globalCoverNode01581 : (⟨(-7 / 8), (-3 / 4), (-1 / 4), (-1 / 8)⟩ : Rectangle).Covered :=
  globalBox0793 globalRepelling0417

theorem globalCoverNode01582 : (⟨(-7 / 8), (-3 / 4), (-1 / 8), 0⟩ : Rectangle).Covered :=
  globalBox0794 globalRepelling0418

theorem globalCoverNode01583 : (⟨(-7 / 8), (-3 / 4), (-1 / 4), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 8) globalCoverNode01581 globalCoverNode01582

theorem globalCoverNode01584 : (⟨-1, (-3 / 4), (-1 / 4), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-7 / 8) globalCoverNode01580 globalCoverNode01583

theorem globalCoverNode01585 : (⟨-1, (-3 / 4), (-1 / 2), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 4) globalCoverNode01577 globalCoverNode01584

theorem globalCoverNode01586 : (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4)⟩ : Rectangle).Covered :=
  globalBox0795 globalRepelling0419

theorem globalCoverNode01587 : (⟨(-3 / 4), (-1 / 2), (-1 / 4), 0⟩ : Rectangle).Covered :=
  globalBox0796 globalRepelling0420

theorem globalCoverNode01588 : (⟨(-3 / 4), (-1 / 2), (-1 / 2), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 4) globalCoverNode01586 globalCoverNode01587

theorem globalCoverNode01589 : (⟨-1, (-1 / 2), (-1 / 2), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-3 / 4) globalCoverNode01585 globalCoverNode01588

theorem globalCoverNode01590 : (⟨-1, (-1 / 2), -1, 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 2) globalCoverNode01576 globalCoverNode01589

theorem globalCoverNode01591 : (⟨(-1 / 2), (-1 / 4), -1, (-3 / 4)⟩ : Rectangle).Covered :=
  globalBox0797 globalRepelling0421

theorem globalCoverNode01592 : (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Rectangle).Covered :=
  globalBox0798 globalRepelling0422

theorem globalCoverNode01593 : (⟨(-1 / 2), (-1 / 4), -1, (-1 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-3 / 4) globalCoverNode01591 globalCoverNode01592

theorem globalCoverNode01594 : (⟨(-1 / 4), 0, -1, (-3 / 4)⟩ : Rectangle).Covered :=
  globalBox0799 globalRepelling0423

theorem globalCoverNode01595 : (⟨(-1 / 4), 0, (-3 / 4), (-1 / 2)⟩ : Rectangle).Covered :=
  globalBox0800 globalRepelling0424

theorem globalCoverNode01596 : (⟨(-1 / 4), 0, -1, (-1 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-3 / 4) globalCoverNode01594 globalCoverNode01595

theorem globalCoverNode01597 : (⟨(-1 / 2), 0, -1, (-1 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1 / 4) globalCoverNode01593 globalCoverNode01596

theorem globalCoverNode01598 : (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4)⟩ : Rectangle).Covered :=
  globalBox0801 globalRepelling0425

theorem globalCoverNode01599 : (⟨(-1 / 2), (-1 / 4), (-1 / 4), 0⟩ : Rectangle).Covered :=
  globalBox0802 globalRepelling0426

theorem globalCoverNode01600 : (⟨(-1 / 2), (-1 / 4), (-1 / 2), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 4) globalCoverNode01598 globalCoverNode01599

theorem globalCoverNode01601 : (⟨(-1 / 4), 0, (-1 / 2), (-1 / 4)⟩ : Rectangle).Covered :=
  globalBox0803 globalRepelling0427

theorem globalCoverNode01602 : (⟨(-1 / 4), 0, (-1 / 4), 0⟩ : Rectangle).Covered :=
  globalBox0804 globalRepelling0428

theorem globalCoverNode01603 : (⟨(-1 / 4), 0, (-1 / 2), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 4) globalCoverNode01601 globalCoverNode01602

theorem globalCoverNode01604 : (⟨(-1 / 2), 0, (-1 / 2), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1 / 4) globalCoverNode01600 globalCoverNode01603

theorem globalCoverNode01605 : (⟨(-1 / 2), 0, -1, 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 2) globalCoverNode01597 globalCoverNode01604

theorem globalCoverNode01606 : (⟨-1, 0, -1, 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1 / 2) globalCoverNode01590 globalCoverNode01605

theorem globalCoverNode01607 : (⟨-1, 0, -2, 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1) globalCoverNode01569 globalCoverNode01606

theorem globalCoverNode01608 : (⟨-2, 0, -2, 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1) globalCoverNode01556 globalCoverNode01607

end Submission.Obl.characteristic_ray_cover_lower_half.GlobalParameterCover
