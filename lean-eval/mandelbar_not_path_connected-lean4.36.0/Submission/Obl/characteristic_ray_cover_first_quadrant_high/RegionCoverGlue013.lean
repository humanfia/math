import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_first_quadrant_high.RegionCoverGlue012

namespace Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalParameterCover

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalCoverNode09609 : (⟨(459 / 512), (919 / 1024), (381 / 256), (1525 / 1024)⟩ : Rectangle).Covered :=
  globalBox4812 globalEscape2422

theorem globalCoverNode09610 : (⟨(459 / 512), (919 / 1024), (1525 / 1024), (763 / 512)⟩ : Rectangle).Covered :=
  globalBox4813 globalEscape2423

theorem globalCoverNode09611 : (⟨(459 / 512), (919 / 1024), (381 / 256), (763 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1525 / 1024) globalCoverNode09609 globalCoverNode09610

theorem globalCoverNode09612 : (⟨(919 / 1024), (115 / 128), (381 / 256), (1525 / 1024)⟩ : Rectangle).Covered :=
  globalBox4814 globalEscape2424

theorem globalCoverNode09613 : (⟨(919 / 1024), (115 / 128), (1525 / 1024), (763 / 512)⟩ : Rectangle).Covered :=
  globalBox4815 globalEscape2425

theorem globalCoverNode09614 : (⟨(919 / 1024), (115 / 128), (381 / 256), (763 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1525 / 1024) globalCoverNode09612 globalCoverNode09613

theorem globalCoverNode09615 : (⟨(459 / 512), (115 / 128), (381 / 256), (763 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (919 / 1024) globalCoverNode09611 globalCoverNode09614

theorem globalCoverNode09616 : (⟨(459 / 512), (919 / 1024), (763 / 512), (1527 / 1024)⟩ : Rectangle).Covered :=
  globalBox4816 globalEscape2426

theorem globalCoverNode09617 : (⟨(459 / 512), (1837 / 2048), (1527 / 1024), (191 / 128)⟩ : Rectangle).Covered :=
  globalBox4817 globalEscape2427

theorem globalCoverNode09618 : (⟨(1837 / 2048), (919 / 1024), (1527 / 1024), (191 / 128)⟩ : Rectangle).Covered :=
  globalBox4818 globalEscape2428

theorem globalCoverNode09619 : (⟨(459 / 512), (919 / 1024), (1527 / 1024), (191 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1837 / 2048) globalCoverNode09617 globalCoverNode09618

theorem globalCoverNode09620 : (⟨(459 / 512), (919 / 1024), (763 / 512), (191 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1527 / 1024) globalCoverNode09616 globalCoverNode09619

theorem globalCoverNode09621 : (⟨(919 / 1024), (115 / 128), (763 / 512), (1527 / 1024)⟩ : Rectangle).Covered :=
  globalBox4819 globalEscape2429

theorem globalCoverNode09622 : (⟨(919 / 1024), (115 / 128), (1527 / 1024), (191 / 128)⟩ : Rectangle).Covered :=
  globalBox4820 globalRepelling2244

theorem globalCoverNode09623 : (⟨(919 / 1024), (115 / 128), (763 / 512), (191 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1527 / 1024) globalCoverNode09621 globalCoverNode09622

theorem globalCoverNode09624 : (⟨(459 / 512), (115 / 128), (763 / 512), (191 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (919 / 1024) globalCoverNode09620 globalCoverNode09623

theorem globalCoverNode09625 : (⟨(459 / 512), (115 / 128), (381 / 256), (191 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (763 / 512) globalCoverNode09615 globalCoverNode09624

theorem globalCoverNode09626 : (⟨(229 / 256), (115 / 128), (381 / 256), (191 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (459 / 512) globalCoverNode09608 globalCoverNode09625

theorem globalCoverNode09627 : (⟨(229 / 256), (115 / 128), (95 / 64), (191 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (381 / 256) globalCoverNode09591 globalCoverNode09626

theorem globalCoverNode09628 : (⟨(57 / 64), (115 / 128), (95 / 64), (191 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (229 / 256) globalCoverNode09566 globalCoverNode09627

theorem globalCoverNode09629 : (⟨(57 / 64), (457 / 512), (191 / 128), (765 / 512)⟩ : Rectangle).Covered :=
  globalBox4821 globalRepelling2245

theorem globalCoverNode09630 : (⟨(57 / 64), (457 / 512), (765 / 512), (383 / 256)⟩ : Rectangle).Covered :=
  globalBox4822 globalRepelling2246

theorem globalCoverNode09631 : (⟨(57 / 64), (457 / 512), (191 / 128), (383 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (765 / 512) globalCoverNode09629 globalCoverNode09630

theorem globalCoverNode09632 : (⟨(457 / 512), (229 / 256), (191 / 128), (765 / 512)⟩ : Rectangle).Covered :=
  globalBox4823 globalRepelling2247

theorem globalCoverNode09633 : (⟨(457 / 512), (229 / 256), (765 / 512), (383 / 256)⟩ : Rectangle).Covered :=
  globalBox4824 globalRepelling2248

theorem globalCoverNode09634 : (⟨(457 / 512), (229 / 256), (191 / 128), (383 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (765 / 512) globalCoverNode09632 globalCoverNode09633

theorem globalCoverNode09635 : (⟨(57 / 64), (229 / 256), (191 / 128), (383 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (457 / 512) globalCoverNode09631 globalCoverNode09634

theorem globalCoverNode09636 : (⟨(57 / 64), (229 / 256), (383 / 256), (3 / 2)⟩ : Rectangle).Covered :=
  globalBox4825 globalRepelling2249

theorem globalCoverNode09637 : (⟨(57 / 64), (229 / 256), (191 / 128), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (383 / 256) globalCoverNode09635 globalCoverNode09636

theorem globalCoverNode09638 : (⟨(229 / 256), (917 / 1024), (191 / 128), (1529 / 1024)⟩ : Rectangle).Covered :=
  globalBox4826 globalRepelling2250

theorem globalCoverNode09639 : (⟨(229 / 256), (917 / 1024), (1529 / 1024), (765 / 512)⟩ : Rectangle).Covered :=
  globalBox4827 globalRepelling2251

theorem globalCoverNode09640 : (⟨(229 / 256), (917 / 1024), (191 / 128), (765 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1529 / 1024) globalCoverNode09638 globalCoverNode09639

theorem globalCoverNode09641 : (⟨(917 / 1024), (1835 / 2048), (191 / 128), (1529 / 1024)⟩ : Rectangle).Covered :=
  globalBox4828 globalEscape2430

theorem globalCoverNode09642 : (⟨(1835 / 2048), (459 / 512), (191 / 128), (3057 / 2048)⟩ : Rectangle).Covered :=
  globalBox4829 globalEscape2431

theorem globalCoverNode09643 : (⟨(1835 / 2048), (459 / 512), (3057 / 2048), (1529 / 1024)⟩ : Rectangle).Covered :=
  globalBox4830 globalEscape2432

theorem globalCoverNode09644 : (⟨(1835 / 2048), (459 / 512), (191 / 128), (1529 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3057 / 2048) globalCoverNode09642 globalCoverNode09643

theorem globalCoverNode09645 : (⟨(917 / 1024), (459 / 512), (191 / 128), (1529 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1835 / 2048) globalCoverNode09641 globalCoverNode09644

theorem globalCoverNode09646 : (⟨(917 / 1024), (1835 / 2048), (1529 / 1024), (3059 / 2048)⟩ : Rectangle).Covered :=
  globalBox4831 globalEscape2433

theorem globalCoverNode09647 : (⟨(917 / 1024), (1835 / 2048), (3059 / 2048), (765 / 512)⟩ : Rectangle).Covered :=
  globalBox4832 globalEscape2434

theorem globalCoverNode09648 : (⟨(917 / 1024), (1835 / 2048), (1529 / 1024), (765 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3059 / 2048) globalCoverNode09646 globalCoverNode09647

theorem globalCoverNode09649 : (⟨(1835 / 2048), (459 / 512), (1529 / 1024), (3059 / 2048)⟩ : Rectangle).Covered :=
  globalBox4833 globalEscape2435

theorem globalCoverNode09650 : (⟨(1835 / 2048), (459 / 512), (3059 / 2048), (765 / 512)⟩ : Rectangle).Covered :=
  globalBox4834 globalEscape2436

theorem globalCoverNode09651 : (⟨(1835 / 2048), (459 / 512), (1529 / 1024), (765 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3059 / 2048) globalCoverNode09649 globalCoverNode09650

theorem globalCoverNode09652 : (⟨(917 / 1024), (459 / 512), (1529 / 1024), (765 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1835 / 2048) globalCoverNode09648 globalCoverNode09651

theorem globalCoverNode09653 : (⟨(917 / 1024), (459 / 512), (191 / 128), (765 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1529 / 1024) globalCoverNode09645 globalCoverNode09652

theorem globalCoverNode09654 : (⟨(229 / 256), (459 / 512), (191 / 128), (765 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (917 / 1024) globalCoverNode09640 globalCoverNode09653

theorem globalCoverNode09655 : (⟨(229 / 256), (917 / 1024), (765 / 512), (1531 / 1024)⟩ : Rectangle).Covered :=
  globalBox4835 globalRepelling2252

theorem globalCoverNode09656 : (⟨(229 / 256), (917 / 1024), (1531 / 1024), (383 / 256)⟩ : Rectangle).Covered :=
  globalBox4836 globalRepelling2253

theorem globalCoverNode09657 : (⟨(229 / 256), (917 / 1024), (765 / 512), (383 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1531 / 1024) globalCoverNode09655 globalCoverNode09656

theorem globalCoverNode09658 : (⟨(917 / 1024), (1835 / 2048), (765 / 512), (3061 / 2048)⟩ : Rectangle).Covered :=
  globalBox4837 globalEscape2437

theorem globalCoverNode09659 : (⟨(917 / 1024), (1835 / 2048), (3061 / 2048), (1531 / 1024)⟩ : Rectangle).Covered :=
  globalBox4838 globalRepelling2254

theorem globalCoverNode09660 : (⟨(917 / 1024), (1835 / 2048), (765 / 512), (1531 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3061 / 2048) globalCoverNode09658 globalCoverNode09659

theorem globalCoverNode09661 : (⟨(1835 / 2048), (459 / 512), (765 / 512), (3061 / 2048)⟩ : Rectangle).Covered :=
  globalBox4839 globalEscape2438

theorem globalCoverNode09662 : (⟨(1835 / 2048), (3671 / 4096), (3061 / 2048), (1531 / 1024)⟩ : Rectangle).Covered :=
  globalBox4840 globalEscape2439

theorem globalCoverNode09663 : (⟨(3671 / 4096), (459 / 512), (3061 / 2048), (1531 / 1024)⟩ : Rectangle).Covered :=
  globalBox4841 globalEscape2440

theorem globalCoverNode09664 : (⟨(1835 / 2048), (459 / 512), (3061 / 2048), (1531 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (3671 / 4096) globalCoverNode09662 globalCoverNode09663

theorem globalCoverNode09665 : (⟨(1835 / 2048), (459 / 512), (765 / 512), (1531 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3061 / 2048) globalCoverNode09661 globalCoverNode09664

theorem globalCoverNode09666 : (⟨(917 / 1024), (459 / 512), (765 / 512), (1531 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1835 / 2048) globalCoverNode09660 globalCoverNode09665

theorem globalCoverNode09667 : (⟨(917 / 1024), (1835 / 2048), (1531 / 1024), (3063 / 2048)⟩ : Rectangle).Covered :=
  globalBox4842 globalRepelling2255

theorem globalCoverNode09668 : (⟨(917 / 1024), (1835 / 2048), (3063 / 2048), (383 / 256)⟩ : Rectangle).Covered :=
  globalBox4843 globalRepelling2256

theorem globalCoverNode09669 : (⟨(917 / 1024), (1835 / 2048), (1531 / 1024), (383 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3063 / 2048) globalCoverNode09667 globalCoverNode09668

theorem globalCoverNode09670 : (⟨(1835 / 2048), (3671 / 4096), (1531 / 1024), (3063 / 2048)⟩ : Rectangle).Covered :=
  globalBox4844 globalEscape2441

theorem globalCoverNode09671 : (⟨(3671 / 4096), (459 / 512), (1531 / 1024), (3063 / 2048)⟩ : Rectangle).Covered :=
  globalBox4845 globalEscape2442

theorem globalCoverNode09672 : (⟨(1835 / 2048), (459 / 512), (1531 / 1024), (3063 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (3671 / 4096) globalCoverNode09670 globalCoverNode09671

theorem globalCoverNode09673 : (⟨(1835 / 2048), (3671 / 4096), (3063 / 2048), (6127 / 4096)⟩ : Rectangle).Covered :=
  globalBox4846 globalEscape2443

theorem globalCoverNode09674 : (⟨(1835 / 2048), (3671 / 4096), (6127 / 4096), (383 / 256)⟩ : Rectangle).Covered :=
  globalBox4847 globalEscape2444

theorem globalCoverNode09675 : (⟨(1835 / 2048), (3671 / 4096), (3063 / 2048), (383 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (6127 / 4096) globalCoverNode09673 globalCoverNode09674

theorem globalCoverNode09676 : (⟨(3671 / 4096), (459 / 512), (3063 / 2048), (383 / 256)⟩ : Rectangle).Covered :=
  globalBox4848 globalEscape2445

theorem globalCoverNode09677 : (⟨(1835 / 2048), (459 / 512), (3063 / 2048), (383 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (3671 / 4096) globalCoverNode09675 globalCoverNode09676

theorem globalCoverNode09678 : (⟨(1835 / 2048), (459 / 512), (1531 / 1024), (383 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3063 / 2048) globalCoverNode09672 globalCoverNode09677

theorem globalCoverNode09679 : (⟨(917 / 1024), (459 / 512), (1531 / 1024), (383 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1835 / 2048) globalCoverNode09669 globalCoverNode09678

theorem globalCoverNode09680 : (⟨(917 / 1024), (459 / 512), (765 / 512), (383 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1531 / 1024) globalCoverNode09666 globalCoverNode09679

theorem globalCoverNode09681 : (⟨(229 / 256), (459 / 512), (765 / 512), (383 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (917 / 1024) globalCoverNode09657 globalCoverNode09680

theorem globalCoverNode09682 : (⟨(229 / 256), (459 / 512), (191 / 128), (383 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (765 / 512) globalCoverNode09654 globalCoverNode09681

theorem globalCoverNode09683 : (⟨(459 / 512), (1837 / 2048), (191 / 128), (3057 / 2048)⟩ : Rectangle).Covered :=
  globalBox4849 globalEscape2446

theorem globalCoverNode09684 : (⟨(459 / 512), (1837 / 2048), (3057 / 2048), (1529 / 1024)⟩ : Rectangle).Covered :=
  globalBox4850 globalEscape2447

theorem globalCoverNode09685 : (⟨(459 / 512), (1837 / 2048), (191 / 128), (1529 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3057 / 2048) globalCoverNode09683 globalCoverNode09684

theorem globalCoverNode09686 : (⟨(1837 / 2048), (919 / 1024), (191 / 128), (3057 / 2048)⟩ : Rectangle).Covered :=
  globalBox4851 globalEscape2448

theorem globalCoverNode09687 : (⟨(1837 / 2048), (919 / 1024), (3057 / 2048), (1529 / 1024)⟩ : Rectangle).Covered :=
  globalBox4852 globalEscape2449

theorem globalCoverNode09688 : (⟨(1837 / 2048), (919 / 1024), (191 / 128), (1529 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3057 / 2048) globalCoverNode09686 globalCoverNode09687

theorem globalCoverNode09689 : (⟨(459 / 512), (919 / 1024), (191 / 128), (1529 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1837 / 2048) globalCoverNode09685 globalCoverNode09688

theorem globalCoverNode09690 : (⟨(459 / 512), (1837 / 2048), (1529 / 1024), (3059 / 2048)⟩ : Rectangle).Covered :=
  globalBox4853 globalEscape2450

theorem globalCoverNode09691 : (⟨(459 / 512), (1837 / 2048), (3059 / 2048), (765 / 512)⟩ : Rectangle).Covered :=
  globalBox4854 globalEscape2451

theorem globalCoverNode09692 : (⟨(459 / 512), (1837 / 2048), (1529 / 1024), (765 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3059 / 2048) globalCoverNode09690 globalCoverNode09691

theorem globalCoverNode09693 : (⟨(1837 / 2048), (919 / 1024), (1529 / 1024), (3059 / 2048)⟩ : Rectangle).Covered :=
  globalBox4855 globalEscape2452

theorem globalCoverNode09694 : (⟨(1837 / 2048), (919 / 1024), (3059 / 2048), (765 / 512)⟩ : Rectangle).Covered :=
  globalBox4856 globalEscape2453

theorem globalCoverNode09695 : (⟨(1837 / 2048), (919 / 1024), (1529 / 1024), (765 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3059 / 2048) globalCoverNode09693 globalCoverNode09694

theorem globalCoverNode09696 : (⟨(459 / 512), (919 / 1024), (1529 / 1024), (765 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1837 / 2048) globalCoverNode09692 globalCoverNode09695

theorem globalCoverNode09697 : (⟨(459 / 512), (919 / 1024), (191 / 128), (765 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1529 / 1024) globalCoverNode09689 globalCoverNode09696

theorem globalCoverNode09698 : (⟨(919 / 1024), (115 / 128), (191 / 128), (1529 / 1024)⟩ : Rectangle).Covered :=
  globalBox4857 globalRepelling2257

theorem globalCoverNode09699 : (⟨(919 / 1024), (115 / 128), (1529 / 1024), (765 / 512)⟩ : Rectangle).Covered :=
  globalBox4858 globalRepelling2258

theorem globalCoverNode09700 : (⟨(919 / 1024), (115 / 128), (191 / 128), (765 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1529 / 1024) globalCoverNode09698 globalCoverNode09699

theorem globalCoverNode09701 : (⟨(459 / 512), (115 / 128), (191 / 128), (765 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (919 / 1024) globalCoverNode09697 globalCoverNode09700

theorem globalCoverNode09702 : (⟨(459 / 512), (1837 / 2048), (765 / 512), (3061 / 2048)⟩ : Rectangle).Covered :=
  globalBox4859 globalEscape2454

theorem globalCoverNode09703 : (⟨(459 / 512), (3673 / 4096), (3061 / 2048), (1531 / 1024)⟩ : Rectangle).Covered :=
  globalBox4860 globalEscape2455

theorem globalCoverNode09704 : (⟨(3673 / 4096), (1837 / 2048), (3061 / 2048), (1531 / 1024)⟩ : Rectangle).Covered :=
  globalBox4861 globalEscape2456

theorem globalCoverNode09705 : (⟨(459 / 512), (1837 / 2048), (3061 / 2048), (1531 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (3673 / 4096) globalCoverNode09703 globalCoverNode09704

theorem globalCoverNode09706 : (⟨(459 / 512), (1837 / 2048), (765 / 512), (1531 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3061 / 2048) globalCoverNode09702 globalCoverNode09705

theorem globalCoverNode09707 : (⟨(1837 / 2048), (919 / 1024), (765 / 512), (3061 / 2048)⟩ : Rectangle).Covered :=
  globalBox4862 globalEscape2457

theorem globalCoverNode09708 : (⟨(1837 / 2048), (919 / 1024), (3061 / 2048), (1531 / 1024)⟩ : Rectangle).Covered :=
  globalBox4863 globalRepelling2259

theorem globalCoverNode09709 : (⟨(1837 / 2048), (919 / 1024), (765 / 512), (1531 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3061 / 2048) globalCoverNode09707 globalCoverNode09708

theorem globalCoverNode09710 : (⟨(459 / 512), (919 / 1024), (765 / 512), (1531 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1837 / 2048) globalCoverNode09706 globalCoverNode09709

theorem globalCoverNode09711 : (⟨(459 / 512), (3673 / 4096), (1531 / 1024), (3063 / 2048)⟩ : Rectangle).Covered :=
  globalBox4864 globalEscape2458

theorem globalCoverNode09712 : (⟨(3673 / 4096), (1837 / 2048), (1531 / 1024), (3063 / 2048)⟩ : Rectangle).Covered :=
  globalBox4865 globalEscape2459

theorem globalCoverNode09713 : (⟨(459 / 512), (1837 / 2048), (1531 / 1024), (3063 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (3673 / 4096) globalCoverNode09711 globalCoverNode09712

theorem globalCoverNode09714 : (⟨(459 / 512), (3673 / 4096), (3063 / 2048), (383 / 256)⟩ : Rectangle).Covered :=
  globalBox4866 globalEscape2460

theorem globalCoverNode09715 : (⟨(3673 / 4096), (1837 / 2048), (3063 / 2048), (383 / 256)⟩ : Rectangle).Covered :=
  globalBox4867 globalEscape2461

theorem globalCoverNode09716 : (⟨(459 / 512), (1837 / 2048), (3063 / 2048), (383 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (3673 / 4096) globalCoverNode09714 globalCoverNode09715

theorem globalCoverNode09717 : (⟨(459 / 512), (1837 / 2048), (1531 / 1024), (383 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3063 / 2048) globalCoverNode09713 globalCoverNode09716

theorem globalCoverNode09718 : (⟨(1837 / 2048), (919 / 1024), (1531 / 1024), (3063 / 2048)⟩ : Rectangle).Covered :=
  globalBox4868 globalRepelling2260

theorem globalCoverNode09719 : (⟨(1837 / 2048), (919 / 1024), (3063 / 2048), (383 / 256)⟩ : Rectangle).Covered :=
  globalBox4869 globalRepelling2261

theorem globalCoverNode09720 : (⟨(1837 / 2048), (919 / 1024), (1531 / 1024), (383 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3063 / 2048) globalCoverNode09718 globalCoverNode09719

theorem globalCoverNode09721 : (⟨(459 / 512), (919 / 1024), (1531 / 1024), (383 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1837 / 2048) globalCoverNode09717 globalCoverNode09720

theorem globalCoverNode09722 : (⟨(459 / 512), (919 / 1024), (765 / 512), (383 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1531 / 1024) globalCoverNode09710 globalCoverNode09721

theorem globalCoverNode09723 : (⟨(919 / 1024), (115 / 128), (765 / 512), (1531 / 1024)⟩ : Rectangle).Covered :=
  globalBox4870 globalRepelling2262

theorem globalCoverNode09724 : (⟨(919 / 1024), (115 / 128), (1531 / 1024), (383 / 256)⟩ : Rectangle).Covered :=
  globalBox4871 globalRepelling2263

theorem globalCoverNode09725 : (⟨(919 / 1024), (115 / 128), (765 / 512), (383 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1531 / 1024) globalCoverNode09723 globalCoverNode09724

theorem globalCoverNode09726 : (⟨(459 / 512), (115 / 128), (765 / 512), (383 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (919 / 1024) globalCoverNode09722 globalCoverNode09725

theorem globalCoverNode09727 : (⟨(459 / 512), (115 / 128), (191 / 128), (383 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (765 / 512) globalCoverNode09701 globalCoverNode09726

theorem globalCoverNode09728 : (⟨(229 / 256), (115 / 128), (191 / 128), (383 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (459 / 512) globalCoverNode09682 globalCoverNode09727

theorem globalCoverNode09729 : (⟨(229 / 256), (917 / 1024), (383 / 256), (1533 / 1024)⟩ : Rectangle).Covered :=
  globalBox4872 globalRepelling2264

theorem globalCoverNode09730 : (⟨(229 / 256), (917 / 1024), (1533 / 1024), (767 / 512)⟩ : Rectangle).Covered :=
  globalBox4873 globalRepelling2265

theorem globalCoverNode09731 : (⟨(229 / 256), (917 / 1024), (383 / 256), (767 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1533 / 1024) globalCoverNode09729 globalCoverNode09730

theorem globalCoverNode09732 : (⟨(917 / 1024), (1835 / 2048), (383 / 256), (3065 / 2048)⟩ : Rectangle).Covered :=
  globalBox4874 globalRepelling2266

theorem globalCoverNode09733 : (⟨(917 / 1024), (1835 / 2048), (3065 / 2048), (1533 / 1024)⟩ : Rectangle).Covered :=
  globalBox4875 globalRepelling2267

theorem globalCoverNode09734 : (⟨(917 / 1024), (1835 / 2048), (383 / 256), (1533 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3065 / 2048) globalCoverNode09732 globalCoverNode09733

theorem globalCoverNode09735 : (⟨(1835 / 2048), (3671 / 4096), (383 / 256), (6129 / 4096)⟩ : Rectangle).Covered :=
  globalBox4876 globalEscape2462

theorem globalCoverNode09736 : (⟨(1835 / 2048), (3671 / 4096), (6129 / 4096), (3065 / 2048)⟩ : Rectangle).Covered :=
  globalBox4877 globalEscape2463

end Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalParameterCover
