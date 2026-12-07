import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_first_quadrant_high.RegionCoverGlue005

namespace Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalParameterCover

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalCoverNode08713 : (⟨(1861 / 4096), (3723 / 8192), (589 / 512), (4713 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (9425 / 8192) globalCoverNode08711 globalCoverNode08712

theorem globalCoverNode08714 : (⟨(3723 / 8192), (931 / 2048), (589 / 512), (4713 / 4096)⟩ : Rectangle).Covered :=
  globalBox4364 globalEscape2145

theorem globalCoverNode08715 : (⟨(1861 / 4096), (931 / 2048), (589 / 512), (4713 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (3723 / 8192) globalCoverNode08713 globalCoverNode08714

theorem globalCoverNode08716 : (⟨(1861 / 4096), (3723 / 8192), (4713 / 4096), (9427 / 8192)⟩ : Rectangle).Covered :=
  globalBox4365 globalEscape2146

theorem globalCoverNode08717 : (⟨(1861 / 4096), (3723 / 8192), (9427 / 8192), (2357 / 2048)⟩ : Rectangle).Covered :=
  globalBox4366 globalEscape2147

theorem globalCoverNode08718 : (⟨(1861 / 4096), (3723 / 8192), (4713 / 4096), (2357 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (9427 / 8192) globalCoverNode08716 globalCoverNode08717

theorem globalCoverNode08719 : (⟨(3723 / 8192), (931 / 2048), (4713 / 4096), (9427 / 8192)⟩ : Rectangle).Covered :=
  globalBox4367 globalEscape2148

theorem globalCoverNode08720 : (⟨(3723 / 8192), (931 / 2048), (9427 / 8192), (2357 / 2048)⟩ : Rectangle).Covered :=
  globalBox4368 globalEscape2149

theorem globalCoverNode08721 : (⟨(3723 / 8192), (931 / 2048), (4713 / 4096), (2357 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (9427 / 8192) globalCoverNode08719 globalCoverNode08720

theorem globalCoverNode08722 : (⟨(1861 / 4096), (931 / 2048), (4713 / 4096), (2357 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (3723 / 8192) globalCoverNode08718 globalCoverNode08721

theorem globalCoverNode08723 : (⟨(1861 / 4096), (931 / 2048), (589 / 512), (2357 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (4713 / 4096) globalCoverNode08715 globalCoverNode08722

theorem globalCoverNode08724 : (⟨(465 / 1024), (931 / 2048), (589 / 512), (2357 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1861 / 4096) globalCoverNode08710 globalCoverNode08723

theorem globalCoverNode08725 : (⟨(465 / 1024), (1861 / 4096), (2357 / 2048), (4715 / 4096)⟩ : Rectangle).Covered :=
  globalBox4369 globalRepelling2073

theorem globalCoverNode08726 : (⟨(465 / 1024), (1861 / 4096), (4715 / 4096), (1179 / 1024)⟩ : Rectangle).Covered :=
  globalBox4370 globalRepelling2074

theorem globalCoverNode08727 : (⟨(465 / 1024), (1861 / 4096), (2357 / 2048), (1179 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (4715 / 4096) globalCoverNode08725 globalCoverNode08726

theorem globalCoverNode08728 : (⟨(1861 / 4096), (931 / 2048), (2357 / 2048), (4715 / 4096)⟩ : Rectangle).Covered :=
  globalBox4371 globalRepelling2075

theorem globalCoverNode08729 : (⟨(1861 / 4096), (931 / 2048), (4715 / 4096), (1179 / 1024)⟩ : Rectangle).Covered :=
  globalBox4372 globalRepelling2076

theorem globalCoverNode08730 : (⟨(1861 / 4096), (931 / 2048), (2357 / 2048), (1179 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (4715 / 4096) globalCoverNode08728 globalCoverNode08729

theorem globalCoverNode08731 : (⟨(465 / 1024), (931 / 2048), (2357 / 2048), (1179 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1861 / 4096) globalCoverNode08727 globalCoverNode08730

theorem globalCoverNode08732 : (⟨(465 / 1024), (931 / 2048), (589 / 512), (1179 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (2357 / 2048) globalCoverNode08724 globalCoverNode08731

theorem globalCoverNode08733 : (⟨(931 / 2048), (3725 / 8192), (589 / 512), (4713 / 4096)⟩ : Rectangle).Covered :=
  globalBox4373 globalEscape2150

theorem globalCoverNode08734 : (⟨(3725 / 8192), (1863 / 4096), (589 / 512), (4713 / 4096)⟩ : Rectangle).Covered :=
  globalBox4374 globalEscape2151

theorem globalCoverNode08735 : (⟨(931 / 2048), (1863 / 4096), (589 / 512), (4713 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (3725 / 8192) globalCoverNode08733 globalCoverNode08734

theorem globalCoverNode08736 : (⟨(931 / 2048), (3725 / 8192), (4713 / 4096), (2357 / 2048)⟩ : Rectangle).Covered :=
  globalBox4375 globalEscape2152

theorem globalCoverNode08737 : (⟨(3725 / 8192), (1863 / 4096), (4713 / 4096), (2357 / 2048)⟩ : Rectangle).Covered :=
  globalBox4376 globalEscape2153

theorem globalCoverNode08738 : (⟨(931 / 2048), (1863 / 4096), (4713 / 4096), (2357 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (3725 / 8192) globalCoverNode08736 globalCoverNode08737

theorem globalCoverNode08739 : (⟨(931 / 2048), (1863 / 4096), (589 / 512), (2357 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (4713 / 4096) globalCoverNode08735 globalCoverNode08738

theorem globalCoverNode08740 : (⟨(1863 / 4096), (233 / 512), (589 / 512), (4713 / 4096)⟩ : Rectangle).Covered :=
  globalBox4377 globalEscape2154

theorem globalCoverNode08741 : (⟨(1863 / 4096), (3727 / 8192), (4713 / 4096), (2357 / 2048)⟩ : Rectangle).Covered :=
  globalBox4378 globalEscape2155

theorem globalCoverNode08742 : (⟨(3727 / 8192), (233 / 512), (4713 / 4096), (2357 / 2048)⟩ : Rectangle).Covered :=
  globalBox4379 globalEscape2156

theorem globalCoverNode08743 : (⟨(1863 / 4096), (233 / 512), (4713 / 4096), (2357 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (3727 / 8192) globalCoverNode08741 globalCoverNode08742

theorem globalCoverNode08744 : (⟨(1863 / 4096), (233 / 512), (589 / 512), (2357 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (4713 / 4096) globalCoverNode08740 globalCoverNode08743

theorem globalCoverNode08745 : (⟨(931 / 2048), (233 / 512), (589 / 512), (2357 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1863 / 4096) globalCoverNode08739 globalCoverNode08744

theorem globalCoverNode08746 : (⟨(931 / 2048), (1863 / 4096), (2357 / 2048), (4715 / 4096)⟩ : Rectangle).Covered :=
  globalBox4380 globalRepelling2077

theorem globalCoverNode08747 : (⟨(931 / 2048), (1863 / 4096), (4715 / 4096), (1179 / 1024)⟩ : Rectangle).Covered :=
  globalBox4381 globalRepelling2078

theorem globalCoverNode08748 : (⟨(931 / 2048), (1863 / 4096), (2357 / 2048), (1179 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (4715 / 4096) globalCoverNode08746 globalCoverNode08747

theorem globalCoverNode08749 : (⟨(1863 / 4096), (233 / 512), (2357 / 2048), (4715 / 4096)⟩ : Rectangle).Covered :=
  globalBox4382 globalRepelling2079

theorem globalCoverNode08750 : (⟨(1863 / 4096), (233 / 512), (4715 / 4096), (1179 / 1024)⟩ : Rectangle).Covered :=
  globalBox4383 globalRepelling2080

theorem globalCoverNode08751 : (⟨(1863 / 4096), (233 / 512), (2357 / 2048), (1179 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (4715 / 4096) globalCoverNode08749 globalCoverNode08750

theorem globalCoverNode08752 : (⟨(931 / 2048), (233 / 512), (2357 / 2048), (1179 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1863 / 4096) globalCoverNode08748 globalCoverNode08751

theorem globalCoverNode08753 : (⟨(931 / 2048), (233 / 512), (589 / 512), (1179 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (2357 / 2048) globalCoverNode08745 globalCoverNode08752

theorem globalCoverNode08754 : (⟨(465 / 1024), (233 / 512), (589 / 512), (1179 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (931 / 2048) globalCoverNode08732 globalCoverNode08753

theorem globalCoverNode08755 : (⟨(465 / 1024), (931 / 2048), (1179 / 1024), (2359 / 2048)⟩ : Rectangle).Covered :=
  globalBox4384 globalRepelling2081

theorem globalCoverNode08756 : (⟨(465 / 1024), (931 / 2048), (2359 / 2048), (295 / 256)⟩ : Rectangle).Covered :=
  globalBox4385 globalRepelling2082

theorem globalCoverNode08757 : (⟨(465 / 1024), (931 / 2048), (1179 / 1024), (295 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (2359 / 2048) globalCoverNode08755 globalCoverNode08756

theorem globalCoverNode08758 : (⟨(931 / 2048), (233 / 512), (1179 / 1024), (2359 / 2048)⟩ : Rectangle).Covered :=
  globalBox4386 globalRepelling2083

theorem globalCoverNode08759 : (⟨(931 / 2048), (233 / 512), (2359 / 2048), (295 / 256)⟩ : Rectangle).Covered :=
  globalBox4387 globalRepelling2084

theorem globalCoverNode08760 : (⟨(931 / 2048), (233 / 512), (1179 / 1024), (295 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (2359 / 2048) globalCoverNode08758 globalCoverNode08759

theorem globalCoverNode08761 : (⟨(465 / 1024), (233 / 512), (1179 / 1024), (295 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (931 / 2048) globalCoverNode08757 globalCoverNode08760

theorem globalCoverNode08762 : (⟨(465 / 1024), (233 / 512), (589 / 512), (295 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1179 / 1024) globalCoverNode08754 globalCoverNode08761

theorem globalCoverNode08763 : (⟨(29 / 64), (233 / 512), (589 / 512), (295 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (465 / 1024) globalCoverNode08695 globalCoverNode08762

theorem globalCoverNode08764 : (⟨(29 / 64), (233 / 512), (147 / 128), (295 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (589 / 512) globalCoverNode08654 globalCoverNode08763

theorem globalCoverNode08765 : (⟨(233 / 512), (467 / 1024), (147 / 128), (1177 / 1024)⟩ : Rectangle).Covered :=
  globalBox4388 globalRepelling2085

theorem globalCoverNode08766 : (⟨(233 / 512), (933 / 2048), (1177 / 1024), (2355 / 2048)⟩ : Rectangle).Covered :=
  globalBox4389 globalRepelling2086

theorem globalCoverNode08767 : (⟨(233 / 512), (1865 / 4096), (2355 / 2048), (4711 / 4096)⟩ : Rectangle).Covered :=
  globalBox4390 globalEscape2157

theorem globalCoverNode08768 : (⟨(233 / 512), (1865 / 4096), (4711 / 4096), (589 / 512)⟩ : Rectangle).Covered :=
  globalBox4391 globalEscape2158

theorem globalCoverNode08769 : (⟨(233 / 512), (1865 / 4096), (2355 / 2048), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (4711 / 4096) globalCoverNode08767 globalCoverNode08768

theorem globalCoverNode08770 : (⟨(1865 / 4096), (933 / 2048), (2355 / 2048), (4711 / 4096)⟩ : Rectangle).Covered :=
  globalBox4392 globalEscape2159

theorem globalCoverNode08771 : (⟨(1865 / 4096), (933 / 2048), (4711 / 4096), (589 / 512)⟩ : Rectangle).Covered :=
  globalBox4393 globalEscape2160

theorem globalCoverNode08772 : (⟨(1865 / 4096), (933 / 2048), (2355 / 2048), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (4711 / 4096) globalCoverNode08770 globalCoverNode08771

theorem globalCoverNode08773 : (⟨(233 / 512), (933 / 2048), (2355 / 2048), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1865 / 4096) globalCoverNode08769 globalCoverNode08772

theorem globalCoverNode08774 : (⟨(233 / 512), (933 / 2048), (1177 / 1024), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (2355 / 2048) globalCoverNode08766 globalCoverNode08773

theorem globalCoverNode08775 : (⟨(933 / 2048), (467 / 1024), (1177 / 1024), (2355 / 2048)⟩ : Rectangle).Covered :=
  globalBox4394 globalRepelling2087

theorem globalCoverNode08776 : (⟨(933 / 2048), (1867 / 4096), (2355 / 2048), (4711 / 4096)⟩ : Rectangle).Covered :=
  globalBox4395 globalEscape2161

theorem globalCoverNode08777 : (⟨(933 / 2048), (1867 / 4096), (4711 / 4096), (589 / 512)⟩ : Rectangle).Covered :=
  globalBox4396 globalEscape2162

theorem globalCoverNode08778 : (⟨(933 / 2048), (1867 / 4096), (2355 / 2048), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (4711 / 4096) globalCoverNode08776 globalCoverNode08777

theorem globalCoverNode08779 : (⟨(1867 / 4096), (467 / 1024), (2355 / 2048), (589 / 512)⟩ : Rectangle).Covered :=
  globalBox4397 globalEscape2163

theorem globalCoverNode08780 : (⟨(933 / 2048), (467 / 1024), (2355 / 2048), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1867 / 4096) globalCoverNode08778 globalCoverNode08779

theorem globalCoverNode08781 : (⟨(933 / 2048), (467 / 1024), (1177 / 1024), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (2355 / 2048) globalCoverNode08775 globalCoverNode08780

theorem globalCoverNode08782 : (⟨(233 / 512), (467 / 1024), (1177 / 1024), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (933 / 2048) globalCoverNode08774 globalCoverNode08781

theorem globalCoverNode08783 : (⟨(233 / 512), (467 / 1024), (147 / 128), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1177 / 1024) globalCoverNode08765 globalCoverNode08782

theorem globalCoverNode08784 : (⟨(467 / 1024), (117 / 256), (147 / 128), (1177 / 1024)⟩ : Rectangle).Covered :=
  globalBox4398 globalRepelling2088

theorem globalCoverNode08785 : (⟨(467 / 1024), (935 / 2048), (1177 / 1024), (2355 / 2048)⟩ : Rectangle).Covered :=
  globalBox4399 globalEscape2164

theorem globalCoverNode08786 : (⟨(467 / 1024), (1869 / 4096), (2355 / 2048), (589 / 512)⟩ : Rectangle).Covered :=
  globalBox4400 globalEscape2165

theorem globalCoverNode08787 : (⟨(1869 / 4096), (935 / 2048), (2355 / 2048), (589 / 512)⟩ : Rectangle).Covered :=
  globalBox4401 globalEscape2166

theorem globalCoverNode08788 : (⟨(467 / 1024), (935 / 2048), (2355 / 2048), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1869 / 4096) globalCoverNode08786 globalCoverNode08787

theorem globalCoverNode08789 : (⟨(467 / 1024), (935 / 2048), (1177 / 1024), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (2355 / 2048) globalCoverNode08785 globalCoverNode08788

theorem globalCoverNode08790 : (⟨(935 / 2048), (117 / 256), (1177 / 1024), (2355 / 2048)⟩ : Rectangle).Covered :=
  globalBox4402 globalEscape2167

theorem globalCoverNode08791 : (⟨(935 / 2048), (117 / 256), (2355 / 2048), (589 / 512)⟩ : Rectangle).Covered :=
  globalBox4403 globalEscape2168

theorem globalCoverNode08792 : (⟨(935 / 2048), (117 / 256), (1177 / 1024), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (2355 / 2048) globalCoverNode08790 globalCoverNode08791

theorem globalCoverNode08793 : (⟨(467 / 1024), (117 / 256), (1177 / 1024), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (935 / 2048) globalCoverNode08789 globalCoverNode08792

theorem globalCoverNode08794 : (⟨(467 / 1024), (117 / 256), (147 / 128), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1177 / 1024) globalCoverNode08784 globalCoverNode08793

theorem globalCoverNode08795 : (⟨(233 / 512), (117 / 256), (147 / 128), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (467 / 1024) globalCoverNode08783 globalCoverNode08794

theorem globalCoverNode08796 : (⟨(233 / 512), (1865 / 4096), (589 / 512), (4713 / 4096)⟩ : Rectangle).Covered :=
  globalBox4404 globalEscape2169

theorem globalCoverNode08797 : (⟨(233 / 512), (1865 / 4096), (4713 / 4096), (2357 / 2048)⟩ : Rectangle).Covered :=
  globalBox4405 globalEscape2170

theorem globalCoverNode08798 : (⟨(233 / 512), (1865 / 4096), (589 / 512), (2357 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (4713 / 4096) globalCoverNode08796 globalCoverNode08797

theorem globalCoverNode08799 : (⟨(1865 / 4096), (933 / 2048), (589 / 512), (4713 / 4096)⟩ : Rectangle).Covered :=
  globalBox4406 globalEscape2171

theorem globalCoverNode08800 : (⟨(1865 / 4096), (933 / 2048), (4713 / 4096), (2357 / 2048)⟩ : Rectangle).Covered :=
  globalBox4407 globalEscape2172

theorem globalCoverNode08801 : (⟨(1865 / 4096), (933 / 2048), (589 / 512), (2357 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (4713 / 4096) globalCoverNode08799 globalCoverNode08800

theorem globalCoverNode08802 : (⟨(233 / 512), (933 / 2048), (589 / 512), (2357 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1865 / 4096) globalCoverNode08798 globalCoverNode08801

theorem globalCoverNode08803 : (⟨(233 / 512), (1865 / 4096), (2357 / 2048), (4715 / 4096)⟩ : Rectangle).Covered :=
  globalBox4408 globalRepelling2089

theorem globalCoverNode08804 : (⟨(233 / 512), (1865 / 4096), (4715 / 4096), (1179 / 1024)⟩ : Rectangle).Covered :=
  globalBox4409 globalRepelling2090

theorem globalCoverNode08805 : (⟨(233 / 512), (1865 / 4096), (2357 / 2048), (1179 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (4715 / 4096) globalCoverNode08803 globalCoverNode08804

theorem globalCoverNode08806 : (⟨(1865 / 4096), (933 / 2048), (2357 / 2048), (4715 / 4096)⟩ : Rectangle).Covered :=
  globalBox4410 globalEscape2173

theorem globalCoverNode08807 : (⟨(1865 / 4096), (933 / 2048), (4715 / 4096), (1179 / 1024)⟩ : Rectangle).Covered :=
  globalBox4411 globalRepelling2091

theorem globalCoverNode08808 : (⟨(1865 / 4096), (933 / 2048), (2357 / 2048), (1179 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (4715 / 4096) globalCoverNode08806 globalCoverNode08807

theorem globalCoverNode08809 : (⟨(233 / 512), (933 / 2048), (2357 / 2048), (1179 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1865 / 4096) globalCoverNode08805 globalCoverNode08808

theorem globalCoverNode08810 : (⟨(233 / 512), (933 / 2048), (589 / 512), (1179 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (2357 / 2048) globalCoverNode08802 globalCoverNode08809

theorem globalCoverNode08811 : (⟨(933 / 2048), (1867 / 4096), (589 / 512), (4713 / 4096)⟩ : Rectangle).Covered :=
  globalBox4412 globalEscape2174

theorem globalCoverNode08812 : (⟨(933 / 2048), (1867 / 4096), (4713 / 4096), (2357 / 2048)⟩ : Rectangle).Covered :=
  globalBox4413 globalEscape2175

theorem globalCoverNode08813 : (⟨(933 / 2048), (1867 / 4096), (589 / 512), (2357 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (4713 / 4096) globalCoverNode08811 globalCoverNode08812

theorem globalCoverNode08814 : (⟨(1867 / 4096), (467 / 1024), (589 / 512), (4713 / 4096)⟩ : Rectangle).Covered :=
  globalBox4414 globalEscape2176

theorem globalCoverNode08815 : (⟨(1867 / 4096), (467 / 1024), (4713 / 4096), (2357 / 2048)⟩ : Rectangle).Covered :=
  globalBox4415 globalEscape2177

theorem globalCoverNode08816 : (⟨(1867 / 4096), (467 / 1024), (589 / 512), (2357 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (4713 / 4096) globalCoverNode08814 globalCoverNode08815

theorem globalCoverNode08817 : (⟨(933 / 2048), (467 / 1024), (589 / 512), (2357 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1867 / 4096) globalCoverNode08813 globalCoverNode08816

theorem globalCoverNode08818 : (⟨(933 / 2048), (1867 / 4096), (2357 / 2048), (4715 / 4096)⟩ : Rectangle).Covered :=
  globalBox4416 globalEscape2178

theorem globalCoverNode08819 : (⟨(933 / 2048), (1867 / 4096), (4715 / 4096), (1179 / 1024)⟩ : Rectangle).Covered :=
  globalBox4417 globalEscape2179

theorem globalCoverNode08820 : (⟨(933 / 2048), (1867 / 4096), (2357 / 2048), (1179 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (4715 / 4096) globalCoverNode08818 globalCoverNode08819

theorem globalCoverNode08821 : (⟨(1867 / 4096), (467 / 1024), (2357 / 2048), (4715 / 4096)⟩ : Rectangle).Covered :=
  globalBox4418 globalEscape2180

theorem globalCoverNode08822 : (⟨(1867 / 4096), (467 / 1024), (4715 / 4096), (1179 / 1024)⟩ : Rectangle).Covered :=
  globalBox4419 globalEscape2181

theorem globalCoverNode08823 : (⟨(1867 / 4096), (467 / 1024), (2357 / 2048), (1179 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (4715 / 4096) globalCoverNode08821 globalCoverNode08822

theorem globalCoverNode08824 : (⟨(933 / 2048), (467 / 1024), (2357 / 2048), (1179 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1867 / 4096) globalCoverNode08820 globalCoverNode08823

theorem globalCoverNode08825 : (⟨(933 / 2048), (467 / 1024), (589 / 512), (1179 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (2357 / 2048) globalCoverNode08817 globalCoverNode08824

theorem globalCoverNode08826 : (⟨(233 / 512), (467 / 1024), (589 / 512), (1179 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (933 / 2048) globalCoverNode08810 globalCoverNode08825

theorem globalCoverNode08827 : (⟨(233 / 512), (933 / 2048), (1179 / 1024), (2359 / 2048)⟩ : Rectangle).Covered :=
  globalBox4420 globalRepelling2092

theorem globalCoverNode08828 : (⟨(233 / 512), (933 / 2048), (2359 / 2048), (295 / 256)⟩ : Rectangle).Covered :=
  globalBox4421 globalRepelling2093

theorem globalCoverNode08829 : (⟨(233 / 512), (933 / 2048), (1179 / 1024), (295 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (2359 / 2048) globalCoverNode08827 globalCoverNode08828

theorem globalCoverNode08830 : (⟨(933 / 2048), (467 / 1024), (1179 / 1024), (2359 / 2048)⟩ : Rectangle).Covered :=
  globalBox4422 globalRepelling2094

theorem globalCoverNode08831 : (⟨(933 / 2048), (467 / 1024), (2359 / 2048), (295 / 256)⟩ : Rectangle).Covered :=
  globalBox4423 globalRepelling2095

theorem globalCoverNode08832 : (⟨(933 / 2048), (467 / 1024), (1179 / 1024), (295 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (2359 / 2048) globalCoverNode08830 globalCoverNode08831

theorem globalCoverNode08833 : (⟨(233 / 512), (467 / 1024), (1179 / 1024), (295 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (933 / 2048) globalCoverNode08829 globalCoverNode08832

theorem globalCoverNode08834 : (⟨(233 / 512), (467 / 1024), (589 / 512), (295 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1179 / 1024) globalCoverNode08826 globalCoverNode08833

theorem globalCoverNode08835 : (⟨(467 / 1024), (1869 / 4096), (589 / 512), (4713 / 4096)⟩ : Rectangle).Covered :=
  globalBox4424 globalEscape2182

theorem globalCoverNode08836 : (⟨(467 / 1024), (1869 / 4096), (4713 / 4096), (2357 / 2048)⟩ : Rectangle).Covered :=
  globalBox4425 globalEscape2183

theorem globalCoverNode08837 : (⟨(467 / 1024), (1869 / 4096), (589 / 512), (2357 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (4713 / 4096) globalCoverNode08835 globalCoverNode08836

theorem globalCoverNode08838 : (⟨(1869 / 4096), (935 / 2048), (589 / 512), (2357 / 2048)⟩ : Rectangle).Covered :=
  globalBox4426 globalEscape2184

theorem globalCoverNode08839 : (⟨(467 / 1024), (935 / 2048), (589 / 512), (2357 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1869 / 4096) globalCoverNode08837 globalCoverNode08838

theorem globalCoverNode08840 : (⟨(467 / 1024), (1869 / 4096), (2357 / 2048), (4715 / 4096)⟩ : Rectangle).Covered :=
  globalBox4427 globalEscape2185

end Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalParameterCover
