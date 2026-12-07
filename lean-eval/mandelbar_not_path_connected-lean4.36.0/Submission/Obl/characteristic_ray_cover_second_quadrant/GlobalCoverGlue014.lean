import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_second_quadrant.GlobalCoverGlue013

open Submission.Obl.relative_characteristic_wake
open Submission.Obl.localized_attachment_neutral_data

namespace Submission.Obl.characteristic_ray_cover_second_quadrant.GlobalParameterCover

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalCoverNode03584 : (⟨(-75 / 64), (-149 / 128), (11 / 64), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (23 / 128) globalCoverNode03518 globalCoverNode03583

theorem globalCoverNode03585 : (⟨(-149 / 128), (-297 / 256), (11 / 64), (45 / 256)⟩ : Rectangle).Covered :=
  globalBox1797 globalRepelling0843

theorem globalCoverNode03586 : (⟨(-149 / 128), (-595 / 512), (45 / 256), (91 / 512)⟩ : Rectangle).Covered :=
  globalBox1798 globalRepelling0844

theorem globalCoverNode03587 : (⟨(-149 / 128), (-2383 / 2048), (91 / 512), (365 / 2048)⟩ : Rectangle).Covered :=
  globalBox1799 globalRepelling0845

theorem globalCoverNode03588 : (⟨(-149 / 128), (-2383 / 2048), (365 / 2048), (183 / 1024)⟩ : Rectangle).Covered :=
  globalBox1800 globalRepelling0846

theorem globalCoverNode03589 : (⟨(-149 / 128), (-2383 / 2048), (91 / 512), (183 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (365 / 2048) globalCoverNode03587 globalCoverNode03588

theorem globalCoverNode03590 : (⟨(-2383 / 2048), (-1191 / 1024), (91 / 512), (365 / 2048)⟩ : Rectangle).Covered :=
  globalBox1801 globalRepelling0847

theorem globalCoverNode03591 : (⟨(-2383 / 2048), (-1191 / 1024), (365 / 2048), (183 / 1024)⟩ : Rectangle).Covered :=
  globalBox1802 globalRepelling0848

theorem globalCoverNode03592 : (⟨(-2383 / 2048), (-1191 / 1024), (91 / 512), (183 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (365 / 2048) globalCoverNode03590 globalCoverNode03591

theorem globalCoverNode03593 : (⟨(-149 / 128), (-1191 / 1024), (91 / 512), (183 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-2383 / 2048) globalCoverNode03589 globalCoverNode03592

theorem globalCoverNode03594 : (⟨(-149 / 128), (-4767 / 4096), (183 / 1024), (733 / 4096)⟩ : Rectangle).Covered :=
  globalBox1803 globalEscape0888

theorem globalCoverNode03595 : (⟨(-149 / 128), (-9535 / 8192), (733 / 4096), (367 / 2048)⟩ : Rectangle).Covered :=
  globalBox1804 globalEscape0889

theorem globalCoverNode03596 : (⟨(-9535 / 8192), (-4767 / 4096), (733 / 4096), (367 / 2048)⟩ : Rectangle).Covered :=
  globalBox1805 globalEscape0890

theorem globalCoverNode03597 : (⟨(-149 / 128), (-4767 / 4096), (733 / 4096), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-9535 / 8192) globalCoverNode03595 globalCoverNode03596

theorem globalCoverNode03598 : (⟨(-149 / 128), (-4767 / 4096), (183 / 1024), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (733 / 4096) globalCoverNode03594 globalCoverNode03597

theorem globalCoverNode03599 : (⟨(-4767 / 4096), (-2383 / 2048), (183 / 1024), (733 / 4096)⟩ : Rectangle).Covered :=
  globalBox1806 globalEscape0891

theorem globalCoverNode03600 : (⟨(-4767 / 4096), (-2383 / 2048), (733 / 4096), (367 / 2048)⟩ : Rectangle).Covered :=
  globalBox1807 globalEscape0892

theorem globalCoverNode03601 : (⟨(-4767 / 4096), (-2383 / 2048), (183 / 1024), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (733 / 4096) globalCoverNode03599 globalCoverNode03600

theorem globalCoverNode03602 : (⟨(-149 / 128), (-2383 / 2048), (183 / 1024), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-4767 / 4096) globalCoverNode03598 globalCoverNode03601

theorem globalCoverNode03603 : (⟨(-149 / 128), (-9535 / 8192), (367 / 2048), (735 / 4096)⟩ : Rectangle).Covered :=
  globalBox1808 globalEscape0893

theorem globalCoverNode03604 : (⟨(-9535 / 8192), (-4767 / 4096), (367 / 2048), (735 / 4096)⟩ : Rectangle).Covered :=
  globalBox1809 globalEscape0894

theorem globalCoverNode03605 : (⟨(-149 / 128), (-4767 / 4096), (367 / 2048), (735 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-9535 / 8192) globalCoverNode03603 globalCoverNode03604

theorem globalCoverNode03606 : (⟨(-149 / 128), (-4767 / 4096), (735 / 4096), (23 / 128)⟩ : Rectangle).Covered :=
  globalBox1810 globalRepelling0849

theorem globalCoverNode03607 : (⟨(-149 / 128), (-4767 / 4096), (367 / 2048), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (735 / 4096) globalCoverNode03605 globalCoverNode03606

theorem globalCoverNode03608 : (⟨(-4767 / 4096), (-9533 / 8192), (367 / 2048), (735 / 4096)⟩ : Rectangle).Covered :=
  globalBox1811 globalEscape0895

theorem globalCoverNode03609 : (⟨(-9533 / 8192), (-2383 / 2048), (367 / 2048), (735 / 4096)⟩ : Rectangle).Covered :=
  globalBox1812 globalEscape0896

theorem globalCoverNode03610 : (⟨(-4767 / 4096), (-2383 / 2048), (367 / 2048), (735 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-9533 / 8192) globalCoverNode03608 globalCoverNode03609

theorem globalCoverNode03611 : (⟨(-4767 / 4096), (-2383 / 2048), (735 / 4096), (23 / 128)⟩ : Rectangle).Covered :=
  globalBox1813 globalRepelling0850

theorem globalCoverNode03612 : (⟨(-4767 / 4096), (-2383 / 2048), (367 / 2048), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (735 / 4096) globalCoverNode03610 globalCoverNode03611

theorem globalCoverNode03613 : (⟨(-149 / 128), (-2383 / 2048), (367 / 2048), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-4767 / 4096) globalCoverNode03607 globalCoverNode03612

theorem globalCoverNode03614 : (⟨(-149 / 128), (-2383 / 2048), (183 / 1024), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (367 / 2048) globalCoverNode03602 globalCoverNode03613

theorem globalCoverNode03615 : (⟨(-2383 / 2048), (-4765 / 4096), (183 / 1024), (733 / 4096)⟩ : Rectangle).Covered :=
  globalBox1814 globalEscape0897

theorem globalCoverNode03616 : (⟨(-2383 / 2048), (-4765 / 4096), (733 / 4096), (367 / 2048)⟩ : Rectangle).Covered :=
  globalBox1815 globalEscape0898

theorem globalCoverNode03617 : (⟨(-2383 / 2048), (-4765 / 4096), (183 / 1024), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (733 / 4096) globalCoverNode03615 globalCoverNode03616

theorem globalCoverNode03618 : (⟨(-4765 / 4096), (-1191 / 1024), (183 / 1024), (733 / 4096)⟩ : Rectangle).Covered :=
  globalBox1816 globalEscape0899

theorem globalCoverNode03619 : (⟨(-4765 / 4096), (-1191 / 1024), (733 / 4096), (367 / 2048)⟩ : Rectangle).Covered :=
  globalBox1817 globalEscape0900

theorem globalCoverNode03620 : (⟨(-4765 / 4096), (-1191 / 1024), (183 / 1024), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (733 / 4096) globalCoverNode03618 globalCoverNode03619

theorem globalCoverNode03621 : (⟨(-2383 / 2048), (-1191 / 1024), (183 / 1024), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-4765 / 4096) globalCoverNode03617 globalCoverNode03620

theorem globalCoverNode03622 : (⟨(-2383 / 2048), (-4765 / 4096), (367 / 2048), (735 / 4096)⟩ : Rectangle).Covered :=
  globalBox1818 globalEscape0901

theorem globalCoverNode03623 : (⟨(-2383 / 2048), (-4765 / 4096), (735 / 4096), (23 / 128)⟩ : Rectangle).Covered :=
  globalBox1819 globalRepelling0851

theorem globalCoverNode03624 : (⟨(-2383 / 2048), (-4765 / 4096), (367 / 2048), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (735 / 4096) globalCoverNode03622 globalCoverNode03623

theorem globalCoverNode03625 : (⟨(-4765 / 4096), (-1191 / 1024), (367 / 2048), (735 / 4096)⟩ : Rectangle).Covered :=
  globalBox1820 globalEscape0902

theorem globalCoverNode03626 : (⟨(-4765 / 4096), (-1191 / 1024), (735 / 4096), (23 / 128)⟩ : Rectangle).Covered :=
  globalBox1821 globalEscape0903

theorem globalCoverNode03627 : (⟨(-4765 / 4096), (-1191 / 1024), (367 / 2048), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (735 / 4096) globalCoverNode03625 globalCoverNode03626

theorem globalCoverNode03628 : (⟨(-2383 / 2048), (-1191 / 1024), (367 / 2048), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-4765 / 4096) globalCoverNode03624 globalCoverNode03627

theorem globalCoverNode03629 : (⟨(-2383 / 2048), (-1191 / 1024), (183 / 1024), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (367 / 2048) globalCoverNode03621 globalCoverNode03628

theorem globalCoverNode03630 : (⟨(-149 / 128), (-1191 / 1024), (183 / 1024), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-2383 / 2048) globalCoverNode03614 globalCoverNode03629

theorem globalCoverNode03631 : (⟨(-149 / 128), (-1191 / 1024), (91 / 512), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (183 / 1024) globalCoverNode03593 globalCoverNode03630

theorem globalCoverNode03632 : (⟨(-1191 / 1024), (-595 / 512), (91 / 512), (183 / 1024)⟩ : Rectangle).Covered :=
  globalBox1822 globalRepelling0852

theorem globalCoverNode03633 : (⟨(-1191 / 1024), (-4763 / 4096), (183 / 1024), (733 / 4096)⟩ : Rectangle).Covered :=
  globalBox1823 globalEscape0904

theorem globalCoverNode03634 : (⟨(-1191 / 1024), (-4763 / 4096), (733 / 4096), (367 / 2048)⟩ : Rectangle).Covered :=
  globalBox1824 globalEscape0905

theorem globalCoverNode03635 : (⟨(-1191 / 1024), (-4763 / 4096), (183 / 1024), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (733 / 4096) globalCoverNode03633 globalCoverNode03634

theorem globalCoverNode03636 : (⟨(-4763 / 4096), (-2381 / 2048), (183 / 1024), (733 / 4096)⟩ : Rectangle).Covered :=
  globalBox1825 globalEscape0906

theorem globalCoverNode03637 : (⟨(-4763 / 4096), (-2381 / 2048), (733 / 4096), (367 / 2048)⟩ : Rectangle).Covered :=
  globalBox1826 globalEscape0907

theorem globalCoverNode03638 : (⟨(-4763 / 4096), (-2381 / 2048), (183 / 1024), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (733 / 4096) globalCoverNode03636 globalCoverNode03637

theorem globalCoverNode03639 : (⟨(-1191 / 1024), (-2381 / 2048), (183 / 1024), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-4763 / 4096) globalCoverNode03635 globalCoverNode03638

theorem globalCoverNode03640 : (⟨(-1191 / 1024), (-4763 / 4096), (367 / 2048), (735 / 4096)⟩ : Rectangle).Covered :=
  globalBox1827 globalEscape0908

theorem globalCoverNode03641 : (⟨(-1191 / 1024), (-4763 / 4096), (735 / 4096), (23 / 128)⟩ : Rectangle).Covered :=
  globalBox1828 globalEscape0909

theorem globalCoverNode03642 : (⟨(-1191 / 1024), (-4763 / 4096), (367 / 2048), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (735 / 4096) globalCoverNode03640 globalCoverNode03641

theorem globalCoverNode03643 : (⟨(-4763 / 4096), (-2381 / 2048), (367 / 2048), (735 / 4096)⟩ : Rectangle).Covered :=
  globalBox1829 globalEscape0910

theorem globalCoverNode03644 : (⟨(-4763 / 4096), (-2381 / 2048), (735 / 4096), (23 / 128)⟩ : Rectangle).Covered :=
  globalBox1830 globalEscape0911

theorem globalCoverNode03645 : (⟨(-4763 / 4096), (-2381 / 2048), (367 / 2048), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (735 / 4096) globalCoverNode03643 globalCoverNode03644

theorem globalCoverNode03646 : (⟨(-1191 / 1024), (-2381 / 2048), (367 / 2048), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-4763 / 4096) globalCoverNode03642 globalCoverNode03645

theorem globalCoverNode03647 : (⟨(-1191 / 1024), (-2381 / 2048), (183 / 1024), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (367 / 2048) globalCoverNode03639 globalCoverNode03646

theorem globalCoverNode03648 : (⟨(-2381 / 2048), (-4761 / 4096), (183 / 1024), (733 / 4096)⟩ : Rectangle).Covered :=
  globalBox1831 globalEscape0912

theorem globalCoverNode03649 : (⟨(-2381 / 2048), (-4761 / 4096), (733 / 4096), (367 / 2048)⟩ : Rectangle).Covered :=
  globalBox1832 globalEscape0913

theorem globalCoverNode03650 : (⟨(-2381 / 2048), (-4761 / 4096), (183 / 1024), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (733 / 4096) globalCoverNode03648 globalCoverNode03649

theorem globalCoverNode03651 : (⟨(-4761 / 4096), (-595 / 512), (183 / 1024), (733 / 4096)⟩ : Rectangle).Covered :=
  globalBox1833 globalEscape0914

theorem globalCoverNode03652 : (⟨(-4761 / 4096), (-595 / 512), (733 / 4096), (367 / 2048)⟩ : Rectangle).Covered :=
  globalBox1834 globalEscape0915

theorem globalCoverNode03653 : (⟨(-4761 / 4096), (-595 / 512), (183 / 1024), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (733 / 4096) globalCoverNode03651 globalCoverNode03652

theorem globalCoverNode03654 : (⟨(-2381 / 2048), (-595 / 512), (183 / 1024), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-4761 / 4096) globalCoverNode03650 globalCoverNode03653

theorem globalCoverNode03655 : (⟨(-2381 / 2048), (-4761 / 4096), (367 / 2048), (735 / 4096)⟩ : Rectangle).Covered :=
  globalBox1835 globalEscape0916

theorem globalCoverNode03656 : (⟨(-2381 / 2048), (-4761 / 4096), (735 / 4096), (23 / 128)⟩ : Rectangle).Covered :=
  globalBox1836 globalEscape0917

theorem globalCoverNode03657 : (⟨(-2381 / 2048), (-4761 / 4096), (367 / 2048), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (735 / 4096) globalCoverNode03655 globalCoverNode03656

theorem globalCoverNode03658 : (⟨(-4761 / 4096), (-595 / 512), (367 / 2048), (735 / 4096)⟩ : Rectangle).Covered :=
  globalBox1837 globalEscape0918

theorem globalCoverNode03659 : (⟨(-4761 / 4096), (-595 / 512), (735 / 4096), (23 / 128)⟩ : Rectangle).Covered :=
  globalBox1838 globalEscape0919

theorem globalCoverNode03660 : (⟨(-4761 / 4096), (-595 / 512), (367 / 2048), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (735 / 4096) globalCoverNode03658 globalCoverNode03659

theorem globalCoverNode03661 : (⟨(-2381 / 2048), (-595 / 512), (367 / 2048), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-4761 / 4096) globalCoverNode03657 globalCoverNode03660

theorem globalCoverNode03662 : (⟨(-2381 / 2048), (-595 / 512), (183 / 1024), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (367 / 2048) globalCoverNode03654 globalCoverNode03661

theorem globalCoverNode03663 : (⟨(-1191 / 1024), (-595 / 512), (183 / 1024), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-2381 / 2048) globalCoverNode03647 globalCoverNode03662

theorem globalCoverNode03664 : (⟨(-1191 / 1024), (-595 / 512), (91 / 512), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (183 / 1024) globalCoverNode03632 globalCoverNode03663

theorem globalCoverNode03665 : (⟨(-149 / 128), (-595 / 512), (91 / 512), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1191 / 1024) globalCoverNode03631 globalCoverNode03664

theorem globalCoverNode03666 : (⟨(-149 / 128), (-595 / 512), (45 / 256), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (91 / 512) globalCoverNode03586 globalCoverNode03665

theorem globalCoverNode03667 : (⟨(-595 / 512), (-297 / 256), (45 / 256), (91 / 512)⟩ : Rectangle).Covered :=
  globalBox1839 globalRepelling0853

theorem globalCoverNode03668 : (⟨(-595 / 512), (-1189 / 1024), (91 / 512), (183 / 1024)⟩ : Rectangle).Covered :=
  globalBox1840 globalRepelling0854

theorem globalCoverNode03669 : (⟨(-595 / 512), (-4759 / 4096), (183 / 1024), (733 / 4096)⟩ : Rectangle).Covered :=
  globalBox1841 globalEscape0920

theorem globalCoverNode03670 : (⟨(-595 / 512), (-4759 / 4096), (733 / 4096), (367 / 2048)⟩ : Rectangle).Covered :=
  globalBox1842 globalEscape0921

theorem globalCoverNode03671 : (⟨(-595 / 512), (-4759 / 4096), (183 / 1024), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (733 / 4096) globalCoverNode03669 globalCoverNode03670

theorem globalCoverNode03672 : (⟨(-4759 / 4096), (-2379 / 2048), (183 / 1024), (733 / 4096)⟩ : Rectangle).Covered :=
  globalBox1843 globalEscape0922

theorem globalCoverNode03673 : (⟨(-4759 / 4096), (-2379 / 2048), (733 / 4096), (367 / 2048)⟩ : Rectangle).Covered :=
  globalBox1844 globalEscape0923

theorem globalCoverNode03674 : (⟨(-4759 / 4096), (-2379 / 2048), (183 / 1024), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (733 / 4096) globalCoverNode03672 globalCoverNode03673

theorem globalCoverNode03675 : (⟨(-595 / 512), (-2379 / 2048), (183 / 1024), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-4759 / 4096) globalCoverNode03671 globalCoverNode03674

theorem globalCoverNode03676 : (⟨(-595 / 512), (-4759 / 4096), (367 / 2048), (735 / 4096)⟩ : Rectangle).Covered :=
  globalBox1845 globalEscape0924

theorem globalCoverNode03677 : (⟨(-595 / 512), (-4759 / 4096), (735 / 4096), (23 / 128)⟩ : Rectangle).Covered :=
  globalBox1846 globalEscape0925

theorem globalCoverNode03678 : (⟨(-595 / 512), (-4759 / 4096), (367 / 2048), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (735 / 4096) globalCoverNode03676 globalCoverNode03677

theorem globalCoverNode03679 : (⟨(-4759 / 4096), (-2379 / 2048), (367 / 2048), (735 / 4096)⟩ : Rectangle).Covered :=
  globalBox1847 globalEscape0926

theorem globalCoverNode03680 : (⟨(-4759 / 4096), (-2379 / 2048), (735 / 4096), (23 / 128)⟩ : Rectangle).Covered :=
  globalBox1848 globalEscape0927

theorem globalCoverNode03681 : (⟨(-4759 / 4096), (-2379 / 2048), (367 / 2048), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (735 / 4096) globalCoverNode03679 globalCoverNode03680

theorem globalCoverNode03682 : (⟨(-595 / 512), (-2379 / 2048), (367 / 2048), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-4759 / 4096) globalCoverNode03678 globalCoverNode03681

theorem globalCoverNode03683 : (⟨(-595 / 512), (-2379 / 2048), (183 / 1024), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (367 / 2048) globalCoverNode03675 globalCoverNode03682

theorem globalCoverNode03684 : (⟨(-2379 / 2048), (-1189 / 1024), (183 / 1024), (367 / 2048)⟩ : Rectangle).Covered :=
  globalBox1849 globalRepelling0855

theorem globalCoverNode03685 : (⟨(-2379 / 2048), (-4757 / 4096), (367 / 2048), (735 / 4096)⟩ : Rectangle).Covered :=
  globalBox1850 globalEscape0928

theorem globalCoverNode03686 : (⟨(-2379 / 2048), (-4757 / 4096), (735 / 4096), (23 / 128)⟩ : Rectangle).Covered :=
  globalBox1851 globalEscape0929

theorem globalCoverNode03687 : (⟨(-2379 / 2048), (-4757 / 4096), (367 / 2048), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (735 / 4096) globalCoverNode03685 globalCoverNode03686

theorem globalCoverNode03688 : (⟨(-4757 / 4096), (-1189 / 1024), (367 / 2048), (23 / 128)⟩ : Rectangle).Covered :=
  globalBox1852 globalEscape0930

theorem globalCoverNode03689 : (⟨(-2379 / 2048), (-1189 / 1024), (367 / 2048), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-4757 / 4096) globalCoverNode03687 globalCoverNode03688

theorem globalCoverNode03690 : (⟨(-2379 / 2048), (-1189 / 1024), (183 / 1024), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (367 / 2048) globalCoverNode03684 globalCoverNode03689

theorem globalCoverNode03691 : (⟨(-595 / 512), (-1189 / 1024), (183 / 1024), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-2379 / 2048) globalCoverNode03683 globalCoverNode03690

theorem globalCoverNode03692 : (⟨(-595 / 512), (-1189 / 1024), (91 / 512), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (183 / 1024) globalCoverNode03668 globalCoverNode03691

theorem globalCoverNode03693 : (⟨(-1189 / 1024), (-297 / 256), (91 / 512), (183 / 1024)⟩ : Rectangle).Covered :=
  globalBox1853 globalRepelling0856

theorem globalCoverNode03694 : (⟨(-1189 / 1024), (-2377 / 2048), (183 / 1024), (367 / 2048)⟩ : Rectangle).Covered :=
  globalBox1854 globalRepelling0857

theorem globalCoverNode03695 : (⟨(-1189 / 1024), (-4755 / 4096), (367 / 2048), (23 / 128)⟩ : Rectangle).Covered :=
  globalBox1855 globalEscape0931

theorem globalCoverNode03696 : (⟨(-4755 / 4096), (-2377 / 2048), (367 / 2048), (23 / 128)⟩ : Rectangle).Covered :=
  globalBox1856 globalEscape0932

theorem globalCoverNode03697 : (⟨(-1189 / 1024), (-2377 / 2048), (367 / 2048), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-4755 / 4096) globalCoverNode03695 globalCoverNode03696

theorem globalCoverNode03698 : (⟨(-1189 / 1024), (-2377 / 2048), (183 / 1024), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (367 / 2048) globalCoverNode03694 globalCoverNode03697

theorem globalCoverNode03699 : (⟨(-2377 / 2048), (-297 / 256), (183 / 1024), (367 / 2048)⟩ : Rectangle).Covered :=
  globalBox1857 globalRepelling0858

theorem globalCoverNode03700 : (⟨(-2377 / 2048), (-4753 / 4096), (367 / 2048), (23 / 128)⟩ : Rectangle).Covered :=
  globalBox1858 globalEscape0933

theorem globalCoverNode03701 : (⟨(-4753 / 4096), (-297 / 256), (367 / 2048), (23 / 128)⟩ : Rectangle).Covered :=
  globalBox1859 globalEscape0934

theorem globalCoverNode03702 : (⟨(-2377 / 2048), (-297 / 256), (367 / 2048), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-4753 / 4096) globalCoverNode03700 globalCoverNode03701

theorem globalCoverNode03703 : (⟨(-2377 / 2048), (-297 / 256), (183 / 1024), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (367 / 2048) globalCoverNode03699 globalCoverNode03702

theorem globalCoverNode03704 : (⟨(-1189 / 1024), (-297 / 256), (183 / 1024), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-2377 / 2048) globalCoverNode03698 globalCoverNode03703

theorem globalCoverNode03705 : (⟨(-1189 / 1024), (-297 / 256), (91 / 512), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (183 / 1024) globalCoverNode03693 globalCoverNode03704

theorem globalCoverNode03706 : (⟨(-595 / 512), (-297 / 256), (91 / 512), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1189 / 1024) globalCoverNode03692 globalCoverNode03705

theorem globalCoverNode03707 : (⟨(-595 / 512), (-297 / 256), (45 / 256), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (91 / 512) globalCoverNode03667 globalCoverNode03706

theorem globalCoverNode03708 : (⟨(-149 / 128), (-297 / 256), (45 / 256), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-595 / 512) globalCoverNode03666 globalCoverNode03707

theorem globalCoverNode03709 : (⟨(-149 / 128), (-297 / 256), (11 / 64), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (45 / 256) globalCoverNode03585 globalCoverNode03708

theorem globalCoverNode03710 : (⟨(-297 / 256), (-37 / 32), (11 / 64), (45 / 256)⟩ : Rectangle).Covered :=
  globalBox1860 globalRepelling0859

theorem globalCoverNode03711 : (⟨(-297 / 256), (-593 / 512), (45 / 256), (91 / 512)⟩ : Rectangle).Covered :=
  globalBox1861 globalRepelling0860

theorem globalCoverNode03712 : (⟨(-297 / 256), (-1187 / 1024), (91 / 512), (183 / 1024)⟩ : Rectangle).Covered :=
  globalBox1862 globalRepelling0861

theorem globalCoverNode03713 : (⟨(-297 / 256), (-2375 / 2048), (183 / 1024), (367 / 2048)⟩ : Rectangle).Covered :=
  globalBox1863 globalRepelling0862

theorem globalCoverNode03714 : (⟨(-297 / 256), (-4751 / 4096), (367 / 2048), (23 / 128)⟩ : Rectangle).Covered :=
  globalBox1864 globalEscape0935

theorem globalCoverNode03715 : (⟨(-4751 / 4096), (-2375 / 2048), (367 / 2048), (23 / 128)⟩ : Rectangle).Covered :=
  globalBox1865 globalEscape0936

theorem globalCoverNode03716 : (⟨(-297 / 256), (-2375 / 2048), (367 / 2048), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-4751 / 4096) globalCoverNode03714 globalCoverNode03715

theorem globalCoverNode03717 : (⟨(-297 / 256), (-2375 / 2048), (183 / 1024), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (367 / 2048) globalCoverNode03713 globalCoverNode03716

theorem globalCoverNode03718 : (⟨(-2375 / 2048), (-1187 / 1024), (183 / 1024), (367 / 2048)⟩ : Rectangle).Covered :=
  globalBox1866 globalRepelling0863

theorem globalCoverNode03719 : (⟨(-2375 / 2048), (-4749 / 4096), (367 / 2048), (23 / 128)⟩ : Rectangle).Covered :=
  globalBox1867 globalEscape0937

theorem globalCoverNode03720 : (⟨(-4749 / 4096), (-1187 / 1024), (367 / 2048), (23 / 128)⟩ : Rectangle).Covered :=
  globalBox1868 globalEscape0938

theorem globalCoverNode03721 : (⟨(-2375 / 2048), (-1187 / 1024), (367 / 2048), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-4749 / 4096) globalCoverNode03719 globalCoverNode03720

theorem globalCoverNode03722 : (⟨(-2375 / 2048), (-1187 / 1024), (183 / 1024), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (367 / 2048) globalCoverNode03718 globalCoverNode03721

theorem globalCoverNode03723 : (⟨(-297 / 256), (-1187 / 1024), (183 / 1024), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-2375 / 2048) globalCoverNode03717 globalCoverNode03722

theorem globalCoverNode03724 : (⟨(-297 / 256), (-1187 / 1024), (91 / 512), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (183 / 1024) globalCoverNode03712 globalCoverNode03723

theorem globalCoverNode03725 : (⟨(-1187 / 1024), (-593 / 512), (91 / 512), (183 / 1024)⟩ : Rectangle).Covered :=
  globalBox1869 globalRepelling0864

theorem globalCoverNode03726 : (⟨(-1187 / 1024), (-2373 / 2048), (183 / 1024), (367 / 2048)⟩ : Rectangle).Covered :=
  globalBox1870 globalEscape0939

theorem globalCoverNode03727 : (⟨(-1187 / 1024), (-2373 / 2048), (367 / 2048), (23 / 128)⟩ : Rectangle).Covered :=
  globalBox1871 globalEscape0940

theorem globalCoverNode03728 : (⟨(-1187 / 1024), (-2373 / 2048), (183 / 1024), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (367 / 2048) globalCoverNode03726 globalCoverNode03727

theorem globalCoverNode03729 : (⟨(-2373 / 2048), (-593 / 512), (183 / 1024), (367 / 2048)⟩ : Rectangle).Covered :=
  globalBox1872 globalEscape0941

theorem globalCoverNode03730 : (⟨(-2373 / 2048), (-593 / 512), (367 / 2048), (23 / 128)⟩ : Rectangle).Covered :=
  globalBox1873 globalEscape0942

theorem globalCoverNode03731 : (⟨(-2373 / 2048), (-593 / 512), (183 / 1024), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (367 / 2048) globalCoverNode03729 globalCoverNode03730

theorem globalCoverNode03732 : (⟨(-1187 / 1024), (-593 / 512), (183 / 1024), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-2373 / 2048) globalCoverNode03728 globalCoverNode03731

theorem globalCoverNode03733 : (⟨(-1187 / 1024), (-593 / 512), (91 / 512), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (183 / 1024) globalCoverNode03725 globalCoverNode03732

theorem globalCoverNode03734 : (⟨(-297 / 256), (-593 / 512), (91 / 512), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1187 / 1024) globalCoverNode03724 globalCoverNode03733

theorem globalCoverNode03735 : (⟨(-297 / 256), (-593 / 512), (45 / 256), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (91 / 512) globalCoverNode03711 globalCoverNode03734

theorem globalCoverNode03736 : (⟨(-593 / 512), (-37 / 32), (45 / 256), (91 / 512)⟩ : Rectangle).Covered :=
  globalBox1874 globalRepelling0865

theorem globalCoverNode03737 : (⟨(-593 / 512), (-1185 / 1024), (91 / 512), (183 / 1024)⟩ : Rectangle).Covered :=
  globalBox1875 globalRepelling0866

theorem globalCoverNode03738 : (⟨(-593 / 512), (-1185 / 1024), (183 / 1024), (23 / 128)⟩ : Rectangle).Covered :=
  globalBox1876 globalRepelling0867

theorem globalCoverNode03739 : (⟨(-593 / 512), (-1185 / 1024), (91 / 512), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (183 / 1024) globalCoverNode03737 globalCoverNode03738

theorem globalCoverNode03740 : (⟨(-1185 / 1024), (-37 / 32), (91 / 512), (183 / 1024)⟩ : Rectangle).Covered :=
  globalBox1877 globalRepelling0868

theorem globalCoverNode03741 : (⟨(-1185 / 1024), (-37 / 32), (183 / 1024), (23 / 128)⟩ : Rectangle).Covered :=
  globalBox1878 globalRepelling0869

theorem globalCoverNode03742 : (⟨(-1185 / 1024), (-37 / 32), (91 / 512), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (183 / 1024) globalCoverNode03740 globalCoverNode03741

theorem globalCoverNode03743 : (⟨(-593 / 512), (-37 / 32), (91 / 512), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1185 / 1024) globalCoverNode03739 globalCoverNode03742

theorem globalCoverNode03744 : (⟨(-593 / 512), (-37 / 32), (45 / 256), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (91 / 512) globalCoverNode03736 globalCoverNode03743

theorem globalCoverNode03745 : (⟨(-297 / 256), (-37 / 32), (45 / 256), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-593 / 512) globalCoverNode03735 globalCoverNode03744

theorem globalCoverNode03746 : (⟨(-297 / 256), (-37 / 32), (11 / 64), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (45 / 256) globalCoverNode03710 globalCoverNode03745

theorem globalCoverNode03747 : (⟨(-149 / 128), (-37 / 32), (11 / 64), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-297 / 256) globalCoverNode03709 globalCoverNode03746

theorem globalCoverNode03748 : (⟨(-149 / 128), (-2383 / 2048), (23 / 128), (369 / 2048)⟩ : Rectangle).Covered :=
  globalBox1879 globalRepelling0870

theorem globalCoverNode03749 : (⟨(-149 / 128), (-2383 / 2048), (369 / 2048), (185 / 1024)⟩ : Rectangle).Covered :=
  globalBox1880 globalRepelling0871

theorem globalCoverNode03750 : (⟨(-149 / 128), (-2383 / 2048), (23 / 128), (185 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (369 / 2048) globalCoverNode03748 globalCoverNode03749

theorem globalCoverNode03751 : (⟨(-2383 / 2048), (-1191 / 1024), (23 / 128), (369 / 2048)⟩ : Rectangle).Covered :=
  globalBox1881 globalRepelling0872

theorem globalCoverNode03752 : (⟨(-2383 / 2048), (-1191 / 1024), (369 / 2048), (185 / 1024)⟩ : Rectangle).Covered :=
  globalBox1882 globalRepelling0873

theorem globalCoverNode03753 : (⟨(-2383 / 2048), (-1191 / 1024), (23 / 128), (185 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (369 / 2048) globalCoverNode03751 globalCoverNode03752

theorem globalCoverNode03754 : (⟨(-149 / 128), (-1191 / 1024), (23 / 128), (185 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-2383 / 2048) globalCoverNode03750 globalCoverNode03753

theorem globalCoverNode03755 : (⟨(-149 / 128), (-1191 / 1024), (185 / 1024), (93 / 512)⟩ : Rectangle).Covered :=
  globalBox1883 globalRepelling0874

theorem globalCoverNode03756 : (⟨(-149 / 128), (-1191 / 1024), (23 / 128), (93 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (185 / 1024) globalCoverNode03754 globalCoverNode03755

theorem globalCoverNode03757 : (⟨(-1191 / 1024), (-2381 / 2048), (23 / 128), (369 / 2048)⟩ : Rectangle).Covered :=
  globalBox1884 globalRepelling0875

theorem globalCoverNode03758 : (⟨(-1191 / 1024), (-2381 / 2048), (369 / 2048), (185 / 1024)⟩ : Rectangle).Covered :=
  globalBox1885 globalRepelling0876

theorem globalCoverNode03759 : (⟨(-1191 / 1024), (-2381 / 2048), (23 / 128), (185 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (369 / 2048) globalCoverNode03757 globalCoverNode03758

theorem globalCoverNode03760 : (⟨(-2381 / 2048), (-595 / 512), (23 / 128), (369 / 2048)⟩ : Rectangle).Covered :=
  globalBox1886 globalRepelling0877

theorem globalCoverNode03761 : (⟨(-2381 / 2048), (-595 / 512), (369 / 2048), (185 / 1024)⟩ : Rectangle).Covered :=
  globalBox1887 globalRepelling0878

theorem globalCoverNode03762 : (⟨(-2381 / 2048), (-595 / 512), (23 / 128), (185 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (369 / 2048) globalCoverNode03760 globalCoverNode03761

theorem globalCoverNode03763 : (⟨(-1191 / 1024), (-595 / 512), (23 / 128), (185 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-2381 / 2048) globalCoverNode03759 globalCoverNode03762

theorem globalCoverNode03764 : (⟨(-1191 / 1024), (-595 / 512), (185 / 1024), (93 / 512)⟩ : Rectangle).Covered :=
  globalBox1888 globalRepelling0879

theorem globalCoverNode03765 : (⟨(-1191 / 1024), (-595 / 512), (23 / 128), (93 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (185 / 1024) globalCoverNode03763 globalCoverNode03764

theorem globalCoverNode03766 : (⟨(-149 / 128), (-595 / 512), (23 / 128), (93 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1191 / 1024) globalCoverNode03756 globalCoverNode03765

theorem globalCoverNode03767 : (⟨(-149 / 128), (-1191 / 1024), (93 / 512), (187 / 1024)⟩ : Rectangle).Covered :=
  globalBox1889 globalRepelling0880

theorem globalCoverNode03768 : (⟨(-149 / 128), (-1191 / 1024), (187 / 1024), (47 / 256)⟩ : Rectangle).Covered :=
  globalBox1890 globalRepelling0881

theorem globalCoverNode03769 : (⟨(-149 / 128), (-1191 / 1024), (93 / 512), (47 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (187 / 1024) globalCoverNode03767 globalCoverNode03768

theorem globalCoverNode03770 : (⟨(-1191 / 1024), (-595 / 512), (93 / 512), (187 / 1024)⟩ : Rectangle).Covered :=
  globalBox1891 globalRepelling0882

theorem globalCoverNode03771 : (⟨(-1191 / 1024), (-595 / 512), (187 / 1024), (47 / 256)⟩ : Rectangle).Covered :=
  globalBox1892 globalRepelling0883

theorem globalCoverNode03772 : (⟨(-1191 / 1024), (-595 / 512), (93 / 512), (47 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (187 / 1024) globalCoverNode03770 globalCoverNode03771

theorem globalCoverNode03773 : (⟨(-149 / 128), (-595 / 512), (93 / 512), (47 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1191 / 1024) globalCoverNode03769 globalCoverNode03772

theorem globalCoverNode03774 : (⟨(-149 / 128), (-595 / 512), (23 / 128), (47 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (93 / 512) globalCoverNode03766 globalCoverNode03773

theorem globalCoverNode03775 : (⟨(-595 / 512), (-4759 / 4096), (23 / 128), (737 / 4096)⟩ : Rectangle).Covered :=
  globalBox1893 globalEscape0943

theorem globalCoverNode03776 : (⟨(-595 / 512), (-4759 / 4096), (737 / 4096), (369 / 2048)⟩ : Rectangle).Covered :=
  globalBox1894 globalEscape0944

theorem globalCoverNode03777 : (⟨(-595 / 512), (-4759 / 4096), (23 / 128), (369 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (737 / 4096) globalCoverNode03775 globalCoverNode03776

theorem globalCoverNode03778 : (⟨(-4759 / 4096), (-2379 / 2048), (23 / 128), (737 / 4096)⟩ : Rectangle).Covered :=
  globalBox1895 globalEscape0945

theorem globalCoverNode03779 : (⟨(-4759 / 4096), (-2379 / 2048), (737 / 4096), (369 / 2048)⟩ : Rectangle).Covered :=
  globalBox1896 globalEscape0946

theorem globalCoverNode03780 : (⟨(-4759 / 4096), (-2379 / 2048), (23 / 128), (369 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (737 / 4096) globalCoverNode03778 globalCoverNode03779

theorem globalCoverNode03781 : (⟨(-595 / 512), (-2379 / 2048), (23 / 128), (369 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-4759 / 4096) globalCoverNode03777 globalCoverNode03780

theorem globalCoverNode03782 : (⟨(-595 / 512), (-2379 / 2048), (369 / 2048), (185 / 1024)⟩ : Rectangle).Covered :=
  globalBox1897 globalRepelling0884

theorem globalCoverNode03783 : (⟨(-595 / 512), (-2379 / 2048), (23 / 128), (185 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (369 / 2048) globalCoverNode03781 globalCoverNode03782

theorem globalCoverNode03784 : (⟨(-2379 / 2048), (-4757 / 4096), (23 / 128), (737 / 4096)⟩ : Rectangle).Covered :=
  globalBox1898 globalEscape0947

theorem globalCoverNode03785 : (⟨(-2379 / 2048), (-4757 / 4096), (737 / 4096), (369 / 2048)⟩ : Rectangle).Covered :=
  globalBox1899 globalEscape0948

theorem globalCoverNode03786 : (⟨(-2379 / 2048), (-4757 / 4096), (23 / 128), (369 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (737 / 4096) globalCoverNode03784 globalCoverNode03785

theorem globalCoverNode03787 : (⟨(-4757 / 4096), (-1189 / 1024), (23 / 128), (369 / 2048)⟩ : Rectangle).Covered :=
  globalBox1900 globalEscape0949

theorem globalCoverNode03788 : (⟨(-2379 / 2048), (-1189 / 1024), (23 / 128), (369 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-4757 / 4096) globalCoverNode03786 globalCoverNode03787

theorem globalCoverNode03789 : (⟨(-2379 / 2048), (-1189 / 1024), (369 / 2048), (185 / 1024)⟩ : Rectangle).Covered :=
  globalBox1901 globalRepelling0885

theorem globalCoverNode03790 : (⟨(-2379 / 2048), (-1189 / 1024), (23 / 128), (185 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (369 / 2048) globalCoverNode03788 globalCoverNode03789

theorem globalCoverNode03791 : (⟨(-595 / 512), (-1189 / 1024), (23 / 128), (185 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-2379 / 2048) globalCoverNode03783 globalCoverNode03790

theorem globalCoverNode03792 : (⟨(-595 / 512), (-1189 / 1024), (185 / 1024), (93 / 512)⟩ : Rectangle).Covered :=
  globalBox1902 globalRepelling0886

theorem globalCoverNode03793 : (⟨(-595 / 512), (-1189 / 1024), (23 / 128), (93 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (185 / 1024) globalCoverNode03791 globalCoverNode03792

theorem globalCoverNode03794 : (⟨(-1189 / 1024), (-4755 / 4096), (23 / 128), (369 / 2048)⟩ : Rectangle).Covered :=
  globalBox1903 globalEscape0950

theorem globalCoverNode03795 : (⟨(-4755 / 4096), (-2377 / 2048), (23 / 128), (369 / 2048)⟩ : Rectangle).Covered :=
  globalBox1904 globalEscape0951

theorem globalCoverNode03796 : (⟨(-1189 / 1024), (-2377 / 2048), (23 / 128), (369 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-4755 / 4096) globalCoverNode03794 globalCoverNode03795

theorem globalCoverNode03797 : (⟨(-1189 / 1024), (-2377 / 2048), (369 / 2048), (185 / 1024)⟩ : Rectangle).Covered :=
  globalBox1905 globalRepelling0887

theorem globalCoverNode03798 : (⟨(-1189 / 1024), (-2377 / 2048), (23 / 128), (185 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (369 / 2048) globalCoverNode03796 globalCoverNode03797

theorem globalCoverNode03799 : (⟨(-2377 / 2048), (-4753 / 4096), (23 / 128), (369 / 2048)⟩ : Rectangle).Covered :=
  globalBox1906 globalEscape0952

theorem globalCoverNode03800 : (⟨(-4753 / 4096), (-297 / 256), (23 / 128), (369 / 2048)⟩ : Rectangle).Covered :=
  globalBox1907 globalEscape0953

theorem globalCoverNode03801 : (⟨(-2377 / 2048), (-297 / 256), (23 / 128), (369 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-4753 / 4096) globalCoverNode03799 globalCoverNode03800

theorem globalCoverNode03802 : (⟨(-2377 / 2048), (-297 / 256), (369 / 2048), (185 / 1024)⟩ : Rectangle).Covered :=
  globalBox1908 globalRepelling0888

theorem globalCoverNode03803 : (⟨(-2377 / 2048), (-297 / 256), (23 / 128), (185 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (369 / 2048) globalCoverNode03801 globalCoverNode03802

theorem globalCoverNode03804 : (⟨(-1189 / 1024), (-297 / 256), (23 / 128), (185 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-2377 / 2048) globalCoverNode03798 globalCoverNode03803

theorem globalCoverNode03805 : (⟨(-1189 / 1024), (-297 / 256), (185 / 1024), (93 / 512)⟩ : Rectangle).Covered :=
  globalBox1909 globalRepelling0889

theorem globalCoverNode03806 : (⟨(-1189 / 1024), (-297 / 256), (23 / 128), (93 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (185 / 1024) globalCoverNode03804 globalCoverNode03805

theorem globalCoverNode03807 : (⟨(-595 / 512), (-297 / 256), (23 / 128), (93 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1189 / 1024) globalCoverNode03793 globalCoverNode03806

theorem globalCoverNode03808 : (⟨(-595 / 512), (-297 / 256), (93 / 512), (47 / 256)⟩ : Rectangle).Covered :=
  globalBox1910 globalRepelling0890

theorem globalCoverNode03809 : (⟨(-595 / 512), (-297 / 256), (23 / 128), (47 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (93 / 512) globalCoverNode03807 globalCoverNode03808

theorem globalCoverNode03810 : (⟨(-149 / 128), (-297 / 256), (23 / 128), (47 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-595 / 512) globalCoverNode03774 globalCoverNode03809

theorem globalCoverNode03811 : (⟨(-149 / 128), (-595 / 512), (47 / 256), (95 / 512)⟩ : Rectangle).Covered :=
  globalBox1911 globalRepelling0891

theorem globalCoverNode03812 : (⟨(-149 / 128), (-595 / 512), (95 / 512), (3 / 16)⟩ : Rectangle).Covered :=
  globalBox1912 globalRepelling0892

theorem globalCoverNode03813 : (⟨(-149 / 128), (-595 / 512), (47 / 256), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (95 / 512) globalCoverNode03811 globalCoverNode03812

theorem globalCoverNode03814 : (⟨(-595 / 512), (-297 / 256), (47 / 256), (95 / 512)⟩ : Rectangle).Covered :=
  globalBox1913 globalRepelling0893

theorem globalCoverNode03815 : (⟨(-595 / 512), (-297 / 256), (95 / 512), (3 / 16)⟩ : Rectangle).Covered :=
  globalBox1914 globalRepelling0894

theorem globalCoverNode03816 : (⟨(-595 / 512), (-297 / 256), (47 / 256), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (95 / 512) globalCoverNode03814 globalCoverNode03815

theorem globalCoverNode03817 : (⟨(-149 / 128), (-297 / 256), (47 / 256), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-595 / 512) globalCoverNode03813 globalCoverNode03816

theorem globalCoverNode03818 : (⟨(-149 / 128), (-297 / 256), (23 / 128), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (47 / 256) globalCoverNode03810 globalCoverNode03817

theorem globalCoverNode03819 : (⟨(-297 / 256), (-4751 / 4096), (23 / 128), (369 / 2048)⟩ : Rectangle).Covered :=
  globalBox1915 globalEscape0954

theorem globalCoverNode03820 : (⟨(-4751 / 4096), (-2375 / 2048), (23 / 128), (369 / 2048)⟩ : Rectangle).Covered :=
  globalBox1916 globalEscape0955

theorem globalCoverNode03821 : (⟨(-297 / 256), (-2375 / 2048), (23 / 128), (369 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-4751 / 4096) globalCoverNode03819 globalCoverNode03820

theorem globalCoverNode03822 : (⟨(-297 / 256), (-4751 / 4096), (369 / 2048), (185 / 1024)⟩ : Rectangle).Covered :=
  globalBox1917 globalEscape0956

theorem globalCoverNode03823 : (⟨(-4751 / 4096), (-2375 / 2048), (369 / 2048), (185 / 1024)⟩ : Rectangle).Covered :=
  globalBox1918 globalEscape0957

theorem globalCoverNode03824 : (⟨(-297 / 256), (-2375 / 2048), (369 / 2048), (185 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-4751 / 4096) globalCoverNode03822 globalCoverNode03823

theorem globalCoverNode03825 : (⟨(-297 / 256), (-2375 / 2048), (23 / 128), (185 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (369 / 2048) globalCoverNode03821 globalCoverNode03824

theorem globalCoverNode03826 : (⟨(-2375 / 2048), (-4749 / 4096), (23 / 128), (369 / 2048)⟩ : Rectangle).Covered :=
  globalBox1919 globalEscape0958

theorem globalCoverNode03827 : (⟨(-4749 / 4096), (-1187 / 1024), (23 / 128), (369 / 2048)⟩ : Rectangle).Covered :=
  globalBox1920 globalEscape0959

theorem globalCoverNode03828 : (⟨(-2375 / 2048), (-1187 / 1024), (23 / 128), (369 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-4749 / 4096) globalCoverNode03826 globalCoverNode03827

theorem globalCoverNode03829 : (⟨(-2375 / 2048), (-4749 / 4096), (369 / 2048), (185 / 1024)⟩ : Rectangle).Covered :=
  globalBox1921 globalEscape0960

theorem globalCoverNode03830 : (⟨(-4749 / 4096), (-1187 / 1024), (369 / 2048), (185 / 1024)⟩ : Rectangle).Covered :=
  globalBox1922 globalEscape0961

theorem globalCoverNode03831 : (⟨(-2375 / 2048), (-1187 / 1024), (369 / 2048), (185 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-4749 / 4096) globalCoverNode03829 globalCoverNode03830

theorem globalCoverNode03832 : (⟨(-2375 / 2048), (-1187 / 1024), (23 / 128), (185 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (369 / 2048) globalCoverNode03828 globalCoverNode03831

theorem globalCoverNode03833 : (⟨(-297 / 256), (-1187 / 1024), (23 / 128), (185 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-2375 / 2048) globalCoverNode03825 globalCoverNode03832

theorem globalCoverNode03834 : (⟨(-297 / 256), (-1187 / 1024), (185 / 1024), (93 / 512)⟩ : Rectangle).Covered :=
  globalBox1923 globalRepelling0895

theorem globalCoverNode03835 : (⟨(-297 / 256), (-1187 / 1024), (23 / 128), (93 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (185 / 1024) globalCoverNode03833 globalCoverNode03834

theorem globalCoverNode03836 : (⟨(-1187 / 1024), (-4747 / 4096), (23 / 128), (369 / 2048)⟩ : Rectangle).Covered :=
  globalBox1924 globalEscape0962

theorem globalCoverNode03837 : (⟨(-4747 / 4096), (-2373 / 2048), (23 / 128), (369 / 2048)⟩ : Rectangle).Covered :=
  globalBox1925 globalEscape0963

theorem globalCoverNode03838 : (⟨(-1187 / 1024), (-2373 / 2048), (23 / 128), (369 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-4747 / 4096) globalCoverNode03836 globalCoverNode03837

theorem globalCoverNode03839 : (⟨(-1187 / 1024), (-2373 / 2048), (369 / 2048), (185 / 1024)⟩ : Rectangle).Covered :=
  globalBox1926 globalEscape0964

end Submission.Obl.characteristic_ray_cover_second_quadrant.GlobalParameterCover
