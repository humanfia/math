import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_first_quadrant_high.RegionCoverGlue021

namespace Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalParameterCover

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalCoverNode10761 : (⟨(239 / 256), (15 / 16), (105 / 64), (421 / 256)⟩ : Rectangle).Covered :=
  globalBox5387 globalRepelling2491

theorem globalCoverNode10762 : (⟨(239 / 256), (15 / 16), (421 / 256), (211 / 128)⟩ : Rectangle).Covered :=
  globalBox5388 globalEscape2742

theorem globalCoverNode10763 : (⟨(239 / 256), (15 / 16), (105 / 64), (211 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (421 / 256) globalCoverNode10761 globalCoverNode10762

theorem globalCoverNode10764 : (⟨(119 / 128), (15 / 16), (105 / 64), (211 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (239 / 256) globalCoverNode10760 globalCoverNode10763

theorem globalCoverNode10765 : (⟨(119 / 128), (239 / 256), (211 / 128), (423 / 256)⟩ : Rectangle).Covered :=
  globalBox5389 globalEscape2743

theorem globalCoverNode10766 : (⟨(119 / 128), (239 / 256), (423 / 256), (53 / 32)⟩ : Rectangle).Covered :=
  globalBox5390 globalEscape2744

theorem globalCoverNode10767 : (⟨(119 / 128), (239 / 256), (211 / 128), (53 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (423 / 256) globalCoverNode10765 globalCoverNode10766

theorem globalCoverNode10768 : (⟨(239 / 256), (15 / 16), (211 / 128), (423 / 256)⟩ : Rectangle).Covered :=
  globalBox5391 globalEscape2745

theorem globalCoverNode10769 : (⟨(239 / 256), (15 / 16), (423 / 256), (53 / 32)⟩ : Rectangle).Covered :=
  globalBox5392 globalEscape2746

theorem globalCoverNode10770 : (⟨(239 / 256), (15 / 16), (211 / 128), (53 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (423 / 256) globalCoverNode10768 globalCoverNode10769

theorem globalCoverNode10771 : (⟨(119 / 128), (15 / 16), (211 / 128), (53 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (239 / 256) globalCoverNode10767 globalCoverNode10770

theorem globalCoverNode10772 : (⟨(119 / 128), (15 / 16), (105 / 64), (53 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (211 / 128) globalCoverNode10764 globalCoverNode10771

theorem globalCoverNode10773 : (⟨(59 / 64), (15 / 16), (105 / 64), (53 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (119 / 128) globalCoverNode10757 globalCoverNode10772

theorem globalCoverNode10774 : (⟨(59 / 64), (15 / 16), (13 / 8), (53 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (105 / 64) globalCoverNode10750 globalCoverNode10773

theorem globalCoverNode10775 : (⟨(29 / 32), (15 / 16), (13 / 8), (53 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (59 / 64) globalCoverNode10671 globalCoverNode10774

theorem globalCoverNode10776 : (⟨(29 / 32), (117 / 128), (53 / 32), (107 / 64)⟩ : Rectangle).Covered :=
  globalBox5393 globalEscape2747

theorem globalCoverNode10777 : (⟨(117 / 128), (59 / 64), (53 / 32), (213 / 128)⟩ : Rectangle).Covered :=
  globalBox5394 globalEscape2748

theorem globalCoverNode10778 : (⟨(117 / 128), (59 / 64), (213 / 128), (107 / 64)⟩ : Rectangle).Covered :=
  globalBox5395 globalEscape2749

theorem globalCoverNode10779 : (⟨(117 / 128), (59 / 64), (53 / 32), (107 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (213 / 128) globalCoverNode10777 globalCoverNode10778

theorem globalCoverNode10780 : (⟨(29 / 32), (59 / 64), (53 / 32), (107 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (117 / 128) globalCoverNode10776 globalCoverNode10779

theorem globalCoverNode10781 : (⟨(29 / 32), (59 / 64), (107 / 64), (27 / 16)⟩ : Rectangle).Covered :=
  globalBox5396 globalEscape2750

theorem globalCoverNode10782 : (⟨(29 / 32), (59 / 64), (53 / 32), (27 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (107 / 64) globalCoverNode10780 globalCoverNode10781

theorem globalCoverNode10783 : (⟨(59 / 64), (119 / 128), (53 / 32), (213 / 128)⟩ : Rectangle).Covered :=
  globalBox5397 globalEscape2751

theorem globalCoverNode10784 : (⟨(59 / 64), (119 / 128), (213 / 128), (107 / 64)⟩ : Rectangle).Covered :=
  globalBox5398 globalEscape2752

theorem globalCoverNode10785 : (⟨(59 / 64), (119 / 128), (53 / 32), (107 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (213 / 128) globalCoverNode10783 globalCoverNode10784

theorem globalCoverNode10786 : (⟨(119 / 128), (15 / 16), (53 / 32), (213 / 128)⟩ : Rectangle).Covered :=
  globalBox5399 globalRepelling2492

theorem globalCoverNode10787 : (⟨(119 / 128), (15 / 16), (213 / 128), (107 / 64)⟩ : Rectangle).Covered :=
  globalBox5400 globalEscape2753

theorem globalCoverNode10788 : (⟨(119 / 128), (15 / 16), (53 / 32), (107 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (213 / 128) globalCoverNode10786 globalCoverNode10787

theorem globalCoverNode10789 : (⟨(59 / 64), (15 / 16), (53 / 32), (107 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (119 / 128) globalCoverNode10785 globalCoverNode10788

theorem globalCoverNode10790 : (⟨(59 / 64), (15 / 16), (107 / 64), (27 / 16)⟩ : Rectangle).Covered :=
  globalBox5401 globalRepelling2493

theorem globalCoverNode10791 : (⟨(59 / 64), (15 / 16), (53 / 32), (27 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (107 / 64) globalCoverNode10789 globalCoverNode10790

theorem globalCoverNode10792 : (⟨(29 / 32), (15 / 16), (53 / 32), (27 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (59 / 64) globalCoverNode10782 globalCoverNode10791

theorem globalCoverNode10793 : (⟨(29 / 32), (15 / 16), (13 / 8), (27 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (53 / 32) globalCoverNode10775 globalCoverNode10792

theorem globalCoverNode10794 : (⟨(7 / 8), (15 / 16), (13 / 8), (27 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (29 / 32) globalCoverNode10656 globalCoverNode10793

theorem globalCoverNode10795 : (⟨(7 / 8), (29 / 32), (27 / 16), (55 / 32)⟩ : Rectangle).Covered :=
  globalBox5402 globalEscape2754

theorem globalCoverNode10796 : (⟨(7 / 8), (29 / 32), (55 / 32), (7 / 4)⟩ : Rectangle).Covered :=
  globalBox5403 globalEscape2755

theorem globalCoverNode10797 : (⟨(7 / 8), (29 / 32), (27 / 16), (7 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (55 / 32) globalCoverNode10795 globalCoverNode10796

theorem globalCoverNode10798 : (⟨(29 / 32), (59 / 64), (27 / 16), (109 / 64)⟩ : Rectangle).Covered :=
  globalBox5404 globalEscape2756

theorem globalCoverNode10799 : (⟨(29 / 32), (59 / 64), (109 / 64), (55 / 32)⟩ : Rectangle).Covered :=
  globalBox5405 globalEscape2757

theorem globalCoverNode10800 : (⟨(29 / 32), (59 / 64), (27 / 16), (55 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (109 / 64) globalCoverNode10798 globalCoverNode10799

theorem globalCoverNode10801 : (⟨(59 / 64), (15 / 16), (27 / 16), (109 / 64)⟩ : Rectangle).Covered :=
  globalBox5406 globalEscape2758

theorem globalCoverNode10802 : (⟨(59 / 64), (15 / 16), (109 / 64), (55 / 32)⟩ : Rectangle).Covered :=
  globalBox5407 globalEscape2759

theorem globalCoverNode10803 : (⟨(59 / 64), (15 / 16), (27 / 16), (55 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (109 / 64) globalCoverNode10801 globalCoverNode10802

theorem globalCoverNode10804 : (⟨(29 / 32), (15 / 16), (27 / 16), (55 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (59 / 64) globalCoverNode10800 globalCoverNode10803

theorem globalCoverNode10805 : (⟨(29 / 32), (59 / 64), (55 / 32), (7 / 4)⟩ : Rectangle).Covered :=
  globalBox5408 globalEscape2760

theorem globalCoverNode10806 : (⟨(59 / 64), (15 / 16), (55 / 32), (7 / 4)⟩ : Rectangle).Covered :=
  globalBox5409 globalEscape2761

theorem globalCoverNode10807 : (⟨(29 / 32), (15 / 16), (55 / 32), (7 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (59 / 64) globalCoverNode10805 globalCoverNode10806

theorem globalCoverNode10808 : (⟨(29 / 32), (15 / 16), (27 / 16), (7 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (55 / 32) globalCoverNode10804 globalCoverNode10807

theorem globalCoverNode10809 : (⟨(7 / 8), (15 / 16), (27 / 16), (7 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (29 / 32) globalCoverNode10797 globalCoverNode10808

theorem globalCoverNode10810 : (⟨(7 / 8), (15 / 16), (13 / 8), (7 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (27 / 16) globalCoverNode10794 globalCoverNode10809

theorem globalCoverNode10811 : (⟨(15 / 16), (481 / 512), (13 / 8), (833 / 512)⟩ : Rectangle).Covered :=
  globalBox5410 globalRepelling2494

theorem globalCoverNode10812 : (⟨(15 / 16), (961 / 1024), (833 / 512), (1667 / 1024)⟩ : Rectangle).Covered :=
  globalBox5411 globalRepelling2495

theorem globalCoverNode10813 : (⟨(15 / 16), (961 / 1024), (1667 / 1024), (417 / 256)⟩ : Rectangle).Covered :=
  globalBox5412 globalRepelling2496

theorem globalCoverNode10814 : (⟨(15 / 16), (961 / 1024), (833 / 512), (417 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1667 / 1024) globalCoverNode10812 globalCoverNode10813

theorem globalCoverNode10815 : (⟨(961 / 1024), (481 / 512), (833 / 512), (1667 / 1024)⟩ : Rectangle).Covered :=
  globalBox5413 globalRepelling2497

theorem globalCoverNode10816 : (⟨(961 / 1024), (481 / 512), (1667 / 1024), (417 / 256)⟩ : Rectangle).Covered :=
  globalBox5414 globalRepelling2498

theorem globalCoverNode10817 : (⟨(961 / 1024), (481 / 512), (833 / 512), (417 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1667 / 1024) globalCoverNode10815 globalCoverNode10816

theorem globalCoverNode10818 : (⟨(15 / 16), (481 / 512), (833 / 512), (417 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (961 / 1024) globalCoverNode10814 globalCoverNode10817

theorem globalCoverNode10819 : (⟨(15 / 16), (481 / 512), (13 / 8), (417 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (833 / 512) globalCoverNode10811 globalCoverNode10818

theorem globalCoverNode10820 : (⟨(481 / 512), (241 / 256), (13 / 8), (833 / 512)⟩ : Rectangle).Covered :=
  globalBox5415 globalRepelling2499

theorem globalCoverNode10821 : (⟨(481 / 512), (963 / 1024), (833 / 512), (1667 / 1024)⟩ : Rectangle).Covered :=
  globalBox5416 globalRepelling2500

theorem globalCoverNode10822 : (⟨(481 / 512), (963 / 1024), (1667 / 1024), (417 / 256)⟩ : Rectangle).Covered :=
  globalBox5417 globalRepelling2501

theorem globalCoverNode10823 : (⟨(481 / 512), (963 / 1024), (833 / 512), (417 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1667 / 1024) globalCoverNode10821 globalCoverNode10822

theorem globalCoverNode10824 : (⟨(963 / 1024), (241 / 256), (833 / 512), (1667 / 1024)⟩ : Rectangle).Covered :=
  globalBox5418 globalRepelling2502

theorem globalCoverNode10825 : (⟨(963 / 1024), (241 / 256), (1667 / 1024), (417 / 256)⟩ : Rectangle).Covered :=
  globalBox5419 globalRepelling2503

theorem globalCoverNode10826 : (⟨(963 / 1024), (241 / 256), (833 / 512), (417 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1667 / 1024) globalCoverNode10824 globalCoverNode10825

theorem globalCoverNode10827 : (⟨(481 / 512), (241 / 256), (833 / 512), (417 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (963 / 1024) globalCoverNode10823 globalCoverNode10826

theorem globalCoverNode10828 : (⟨(481 / 512), (241 / 256), (13 / 8), (417 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (833 / 512) globalCoverNode10820 globalCoverNode10827

theorem globalCoverNode10829 : (⟨(15 / 16), (241 / 256), (13 / 8), (417 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (481 / 512) globalCoverNode10819 globalCoverNode10828

theorem globalCoverNode10830 : (⟨(15 / 16), (1921 / 2048), (417 / 256), (3337 / 2048)⟩ : Rectangle).Covered :=
  globalBox5420 globalEscape2762

theorem globalCoverNode10831 : (⟨(15 / 16), (1921 / 2048), (3337 / 2048), (1669 / 1024)⟩ : Rectangle).Covered :=
  globalBox5421 globalEscape2763

theorem globalCoverNode10832 : (⟨(15 / 16), (1921 / 2048), (417 / 256), (1669 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3337 / 2048) globalCoverNode10830 globalCoverNode10831

theorem globalCoverNode10833 : (⟨(1921 / 2048), (961 / 1024), (417 / 256), (3337 / 2048)⟩ : Rectangle).Covered :=
  globalBox5422 globalEscape2764

theorem globalCoverNode10834 : (⟨(1921 / 2048), (961 / 1024), (3337 / 2048), (1669 / 1024)⟩ : Rectangle).Covered :=
  globalBox5423 globalEscape2765

theorem globalCoverNode10835 : (⟨(1921 / 2048), (961 / 1024), (417 / 256), (1669 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3337 / 2048) globalCoverNode10833 globalCoverNode10834

theorem globalCoverNode10836 : (⟨(15 / 16), (961 / 1024), (417 / 256), (1669 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1921 / 2048) globalCoverNode10832 globalCoverNode10835

theorem globalCoverNode10837 : (⟨(15 / 16), (1921 / 2048), (1669 / 1024), (835 / 512)⟩ : Rectangle).Covered :=
  globalBox5424 globalEscape2766

theorem globalCoverNode10838 : (⟨(1921 / 2048), (961 / 1024), (1669 / 1024), (3339 / 2048)⟩ : Rectangle).Covered :=
  globalBox5425 globalEscape2767

theorem globalCoverNode10839 : (⟨(1921 / 2048), (961 / 1024), (3339 / 2048), (835 / 512)⟩ : Rectangle).Covered :=
  globalBox5426 globalEscape2768

theorem globalCoverNode10840 : (⟨(1921 / 2048), (961 / 1024), (1669 / 1024), (835 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3339 / 2048) globalCoverNode10838 globalCoverNode10839

theorem globalCoverNode10841 : (⟨(15 / 16), (961 / 1024), (1669 / 1024), (835 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1921 / 2048) globalCoverNode10837 globalCoverNode10840

theorem globalCoverNode10842 : (⟨(15 / 16), (961 / 1024), (417 / 256), (835 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1669 / 1024) globalCoverNode10836 globalCoverNode10841

theorem globalCoverNode10843 : (⟨(961 / 1024), (1923 / 2048), (417 / 256), (3337 / 2048)⟩ : Rectangle).Covered :=
  globalBox5427 globalRepelling2504

theorem globalCoverNode10844 : (⟨(961 / 1024), (1923 / 2048), (3337 / 2048), (1669 / 1024)⟩ : Rectangle).Covered :=
  globalBox5428 globalEscape2769

theorem globalCoverNode10845 : (⟨(961 / 1024), (1923 / 2048), (417 / 256), (1669 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3337 / 2048) globalCoverNode10843 globalCoverNode10844

theorem globalCoverNode10846 : (⟨(1923 / 2048), (481 / 512), (417 / 256), (3337 / 2048)⟩ : Rectangle).Covered :=
  globalBox5429 globalRepelling2505

theorem globalCoverNode10847 : (⟨(1923 / 2048), (3847 / 4096), (3337 / 2048), (1669 / 1024)⟩ : Rectangle).Covered :=
  globalBox5430 globalEscape2770

theorem globalCoverNode10848 : (⟨(3847 / 4096), (481 / 512), (3337 / 2048), (6675 / 4096)⟩ : Rectangle).Covered :=
  globalBox5431 globalEscape2771

theorem globalCoverNode10849 : (⟨(3847 / 4096), (481 / 512), (6675 / 4096), (1669 / 1024)⟩ : Rectangle).Covered :=
  globalBox5432 globalEscape2772

theorem globalCoverNode10850 : (⟨(3847 / 4096), (481 / 512), (3337 / 2048), (1669 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (6675 / 4096) globalCoverNode10848 globalCoverNode10849

theorem globalCoverNode10851 : (⟨(1923 / 2048), (481 / 512), (3337 / 2048), (1669 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (3847 / 4096) globalCoverNode10847 globalCoverNode10850

theorem globalCoverNode10852 : (⟨(1923 / 2048), (481 / 512), (417 / 256), (1669 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3337 / 2048) globalCoverNode10846 globalCoverNode10851

theorem globalCoverNode10853 : (⟨(961 / 1024), (481 / 512), (417 / 256), (1669 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1923 / 2048) globalCoverNode10845 globalCoverNode10852

theorem globalCoverNode10854 : (⟨(961 / 1024), (1923 / 2048), (1669 / 1024), (3339 / 2048)⟩ : Rectangle).Covered :=
  globalBox5433 globalEscape2773

theorem globalCoverNode10855 : (⟨(961 / 1024), (1923 / 2048), (3339 / 2048), (835 / 512)⟩ : Rectangle).Covered :=
  globalBox5434 globalEscape2774

theorem globalCoverNode10856 : (⟨(961 / 1024), (1923 / 2048), (1669 / 1024), (835 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3339 / 2048) globalCoverNode10854 globalCoverNode10855

theorem globalCoverNode10857 : (⟨(1923 / 2048), (3847 / 4096), (1669 / 1024), (3339 / 2048)⟩ : Rectangle).Covered :=
  globalBox5435 globalEscape2775

theorem globalCoverNode10858 : (⟨(3847 / 4096), (481 / 512), (1669 / 1024), (3339 / 2048)⟩ : Rectangle).Covered :=
  globalBox5436 globalEscape2776

theorem globalCoverNode10859 : (⟨(1923 / 2048), (481 / 512), (1669 / 1024), (3339 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (3847 / 4096) globalCoverNode10857 globalCoverNode10858

theorem globalCoverNode10860 : (⟨(1923 / 2048), (481 / 512), (3339 / 2048), (835 / 512)⟩ : Rectangle).Covered :=
  globalBox5437 globalEscape2777

theorem globalCoverNode10861 : (⟨(1923 / 2048), (481 / 512), (1669 / 1024), (835 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3339 / 2048) globalCoverNode10859 globalCoverNode10860

theorem globalCoverNode10862 : (⟨(961 / 1024), (481 / 512), (1669 / 1024), (835 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1923 / 2048) globalCoverNode10856 globalCoverNode10861

theorem globalCoverNode10863 : (⟨(961 / 1024), (481 / 512), (417 / 256), (835 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1669 / 1024) globalCoverNode10853 globalCoverNode10862

theorem globalCoverNode10864 : (⟨(15 / 16), (481 / 512), (417 / 256), (835 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (961 / 1024) globalCoverNode10842 globalCoverNode10863

theorem globalCoverNode10865 : (⟨(15 / 16), (961 / 1024), (835 / 512), (1671 / 1024)⟩ : Rectangle).Covered :=
  globalBox5438 globalEscape2778

theorem globalCoverNode10866 : (⟨(15 / 16), (961 / 1024), (1671 / 1024), (209 / 128)⟩ : Rectangle).Covered :=
  globalBox5439 globalEscape2779

theorem globalCoverNode10867 : (⟨(15 / 16), (961 / 1024), (835 / 512), (209 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1671 / 1024) globalCoverNode10865 globalCoverNode10866

theorem globalCoverNode10868 : (⟨(961 / 1024), (1923 / 2048), (835 / 512), (1671 / 1024)⟩ : Rectangle).Covered :=
  globalBox5440 globalEscape2780

theorem globalCoverNode10869 : (⟨(1923 / 2048), (481 / 512), (835 / 512), (3341 / 2048)⟩ : Rectangle).Covered :=
  globalBox5441 globalEscape2781

theorem globalCoverNode10870 : (⟨(1923 / 2048), (481 / 512), (3341 / 2048), (1671 / 1024)⟩ : Rectangle).Covered :=
  globalBox5442 globalEscape2782

theorem globalCoverNode10871 : (⟨(1923 / 2048), (481 / 512), (835 / 512), (1671 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3341 / 2048) globalCoverNode10869 globalCoverNode10870

theorem globalCoverNode10872 : (⟨(961 / 1024), (481 / 512), (835 / 512), (1671 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1923 / 2048) globalCoverNode10868 globalCoverNode10871

theorem globalCoverNode10873 : (⟨(961 / 1024), (481 / 512), (1671 / 1024), (209 / 128)⟩ : Rectangle).Covered :=
  globalBox5443 globalEscape2783

theorem globalCoverNode10874 : (⟨(961 / 1024), (481 / 512), (835 / 512), (209 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1671 / 1024) globalCoverNode10872 globalCoverNode10873

theorem globalCoverNode10875 : (⟨(15 / 16), (481 / 512), (835 / 512), (209 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (961 / 1024) globalCoverNode10867 globalCoverNode10874

theorem globalCoverNode10876 : (⟨(15 / 16), (481 / 512), (417 / 256), (209 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (835 / 512) globalCoverNode10864 globalCoverNode10875

theorem globalCoverNode10877 : (⟨(481 / 512), (1925 / 2048), (417 / 256), (3337 / 2048)⟩ : Rectangle).Covered :=
  globalBox5444 globalRepelling2506

theorem globalCoverNode10878 : (⟨(481 / 512), (3849 / 4096), (3337 / 2048), (6675 / 4096)⟩ : Rectangle).Covered :=
  globalBox5445 globalEscape2784

theorem globalCoverNode10879 : (⟨(481 / 512), (3849 / 4096), (6675 / 4096), (1669 / 1024)⟩ : Rectangle).Covered :=
  globalBox5446 globalEscape2785

theorem globalCoverNode10880 : (⟨(481 / 512), (3849 / 4096), (3337 / 2048), (1669 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (6675 / 4096) globalCoverNode10878 globalCoverNode10879

theorem globalCoverNode10881 : (⟨(3849 / 4096), (1925 / 2048), (3337 / 2048), (6675 / 4096)⟩ : Rectangle).Covered :=
  globalBox5447 globalEscape2786

theorem globalCoverNode10882 : (⟨(3849 / 4096), (1925 / 2048), (6675 / 4096), (1669 / 1024)⟩ : Rectangle).Covered :=
  globalBox5448 globalEscape2787

theorem globalCoverNode10883 : (⟨(3849 / 4096), (1925 / 2048), (3337 / 2048), (1669 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (6675 / 4096) globalCoverNode10881 globalCoverNode10882

theorem globalCoverNode10884 : (⟨(481 / 512), (1925 / 2048), (3337 / 2048), (1669 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (3849 / 4096) globalCoverNode10880 globalCoverNode10883

theorem globalCoverNode10885 : (⟨(481 / 512), (1925 / 2048), (417 / 256), (1669 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3337 / 2048) globalCoverNode10877 globalCoverNode10884

theorem globalCoverNode10886 : (⟨(1925 / 2048), (963 / 1024), (417 / 256), (3337 / 2048)⟩ : Rectangle).Covered :=
  globalBox5449 globalRepelling2507

theorem globalCoverNode10887 : (⟨(1925 / 2048), (3851 / 4096), (3337 / 2048), (6675 / 4096)⟩ : Rectangle).Covered :=
  globalBox5450 globalRepelling2508

theorem globalCoverNode10888 : (⟨(1925 / 2048), (7701 / 8192), (6675 / 4096), (1669 / 1024)⟩ : Rectangle).Covered :=
  globalBox5451 globalEscape2788

end Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalParameterCover
