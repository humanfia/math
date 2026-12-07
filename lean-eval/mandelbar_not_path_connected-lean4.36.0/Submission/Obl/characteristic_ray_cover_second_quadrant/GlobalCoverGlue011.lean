import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_second_quadrant.GlobalCoverGlue010

open Submission.Obl.relative_characteristic_wake
open Submission.Obl.localized_attachment_neutral_data

namespace Submission.Obl.characteristic_ray_cover_second_quadrant.GlobalParameterCover

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalCoverNode02816 : (⟨(-77 / 64), (-19 / 16), (11 / 64), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-153 / 128) globalCoverNode02800 globalCoverNode02815

theorem globalCoverNode02817 : (⟨(-77 / 64), (-19 / 16), (5 / 32), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (11 / 64) globalCoverNode02791 globalCoverNode02816

theorem globalCoverNode02818 : (⟨(-39 / 32), (-19 / 16), (5 / 32), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-77 / 64) globalCoverNode02674 globalCoverNode02817

theorem globalCoverNode02819 : (⟨(-39 / 32), (-19 / 16), (1 / 8), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (5 / 32) globalCoverNode02641 globalCoverNode02818

theorem globalCoverNode02820 : (⟨(-5 / 4), (-19 / 16), (1 / 8), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-39 / 32) globalCoverNode02596 globalCoverNode02819

theorem globalCoverNode02821 : (⟨(-5 / 4), (-39 / 32), (3 / 16), (7 / 32)⟩ : Rectangle).Covered :=
  globalBox1413 globalRepelling0673

theorem globalCoverNode02822 : (⟨(-5 / 4), (-39 / 32), (7 / 32), (1 / 4)⟩ : Rectangle).Covered :=
  globalBox1414 globalRepelling0674

theorem globalCoverNode02823 : (⟨(-5 / 4), (-39 / 32), (3 / 16), (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7 / 32) globalCoverNode02821 globalCoverNode02822

theorem globalCoverNode02824 : (⟨(-39 / 32), (-77 / 64), (3 / 16), (13 / 64)⟩ : Rectangle).Covered :=
  globalBox1415 globalRepelling0675

theorem globalCoverNode02825 : (⟨(-39 / 32), (-77 / 64), (13 / 64), (7 / 32)⟩ : Rectangle).Covered :=
  globalBox1416 globalRepelling0676

theorem globalCoverNode02826 : (⟨(-39 / 32), (-77 / 64), (3 / 16), (7 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (13 / 64) globalCoverNode02824 globalCoverNode02825

theorem globalCoverNode02827 : (⟨(-77 / 64), (-19 / 16), (3 / 16), (13 / 64)⟩ : Rectangle).Covered :=
  globalBox1417 globalRepelling0677

theorem globalCoverNode02828 : (⟨(-77 / 64), (-19 / 16), (13 / 64), (7 / 32)⟩ : Rectangle).Covered :=
  globalBox1418 globalRepelling0678

theorem globalCoverNode02829 : (⟨(-77 / 64), (-19 / 16), (3 / 16), (7 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (13 / 64) globalCoverNode02827 globalCoverNode02828

theorem globalCoverNode02830 : (⟨(-39 / 32), (-19 / 16), (3 / 16), (7 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-77 / 64) globalCoverNode02826 globalCoverNode02829

theorem globalCoverNode02831 : (⟨(-39 / 32), (-19 / 16), (7 / 32), (1 / 4)⟩ : Rectangle).Covered :=
  globalBox1419 globalRepelling0679

theorem globalCoverNode02832 : (⟨(-39 / 32), (-19 / 16), (3 / 16), (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7 / 32) globalCoverNode02830 globalCoverNode02831

theorem globalCoverNode02833 : (⟨(-5 / 4), (-19 / 16), (3 / 16), (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-39 / 32) globalCoverNode02823 globalCoverNode02832

theorem globalCoverNode02834 : (⟨(-5 / 4), (-19 / 16), (1 / 8), (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 16) globalCoverNode02820 globalCoverNode02833

theorem globalCoverNode02835 : (⟨(-19 / 16), (-75 / 64), (1 / 8), (9 / 64)⟩ : Rectangle).Covered :=
  globalBox1420 globalRepelling0680

theorem globalCoverNode02836 : (⟨(-19 / 16), (-151 / 128), (9 / 64), (19 / 128)⟩ : Rectangle).Covered :=
  globalBox1421 globalRepelling0681

theorem globalCoverNode02837 : (⟨(-19 / 16), (-151 / 128), (19 / 128), (5 / 32)⟩ : Rectangle).Covered :=
  globalBox1422 globalRepelling0682

theorem globalCoverNode02838 : (⟨(-19 / 16), (-151 / 128), (9 / 64), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (19 / 128) globalCoverNode02836 globalCoverNode02837

theorem globalCoverNode02839 : (⟨(-151 / 128), (-75 / 64), (9 / 64), (19 / 128)⟩ : Rectangle).Covered :=
  globalBox1423 globalRepelling0683

theorem globalCoverNode02840 : (⟨(-151 / 128), (-75 / 64), (19 / 128), (5 / 32)⟩ : Rectangle).Covered :=
  globalBox1424 globalRepelling0684

theorem globalCoverNode02841 : (⟨(-151 / 128), (-75 / 64), (9 / 64), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (19 / 128) globalCoverNode02839 globalCoverNode02840

theorem globalCoverNode02842 : (⟨(-19 / 16), (-75 / 64), (9 / 64), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-151 / 128) globalCoverNode02838 globalCoverNode02841

theorem globalCoverNode02843 : (⟨(-19 / 16), (-75 / 64), (1 / 8), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (9 / 64) globalCoverNode02835 globalCoverNode02842

theorem globalCoverNode02844 : (⟨(-75 / 64), (-37 / 32), (1 / 8), (9 / 64)⟩ : Rectangle).Covered :=
  globalBox1425 globalRepelling0685

theorem globalCoverNode02845 : (⟨(-75 / 64), (-37 / 32), (9 / 64), (5 / 32)⟩ : Rectangle).Covered :=
  globalBox1426 globalRepelling0686

theorem globalCoverNode02846 : (⟨(-75 / 64), (-37 / 32), (1 / 8), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (9 / 64) globalCoverNode02844 globalCoverNode02845

theorem globalCoverNode02847 : (⟨(-19 / 16), (-37 / 32), (1 / 8), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-75 / 64) globalCoverNode02843 globalCoverNode02846

theorem globalCoverNode02848 : (⟨(-19 / 16), (-303 / 256), (5 / 32), (41 / 256)⟩ : Rectangle).Covered :=
  globalBox1427 globalRepelling0687

theorem globalCoverNode02849 : (⟨(-19 / 16), (-607 / 512), (41 / 256), (83 / 512)⟩ : Rectangle).Covered :=
  globalBox1428 globalEscape0703

theorem globalCoverNode02850 : (⟨(-19 / 16), (-1215 / 1024), (83 / 512), (21 / 128)⟩ : Rectangle).Covered :=
  globalBox1429 globalEscape0704

theorem globalCoverNode02851 : (⟨(-1215 / 1024), (-607 / 512), (83 / 512), (167 / 1024)⟩ : Rectangle).Covered :=
  globalBox1430 globalEscape0705

theorem globalCoverNode02852 : (⟨(-1215 / 1024), (-607 / 512), (167 / 1024), (21 / 128)⟩ : Rectangle).Covered :=
  globalBox1431 globalEscape0706

theorem globalCoverNode02853 : (⟨(-1215 / 1024), (-607 / 512), (83 / 512), (21 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (167 / 1024) globalCoverNode02851 globalCoverNode02852

theorem globalCoverNode02854 : (⟨(-19 / 16), (-607 / 512), (83 / 512), (21 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1215 / 1024) globalCoverNode02850 globalCoverNode02853

theorem globalCoverNode02855 : (⟨(-19 / 16), (-607 / 512), (41 / 256), (21 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (83 / 512) globalCoverNode02849 globalCoverNode02854

theorem globalCoverNode02856 : (⟨(-607 / 512), (-303 / 256), (41 / 256), (83 / 512)⟩ : Rectangle).Covered :=
  globalBox1432 globalEscape0707

theorem globalCoverNode02857 : (⟨(-607 / 512), (-1213 / 1024), (83 / 512), (167 / 1024)⟩ : Rectangle).Covered :=
  globalBox1433 globalEscape0708

theorem globalCoverNode02858 : (⟨(-607 / 512), (-1213 / 1024), (167 / 1024), (21 / 128)⟩ : Rectangle).Covered :=
  globalBox1434 globalEscape0709

theorem globalCoverNode02859 : (⟨(-607 / 512), (-1213 / 1024), (83 / 512), (21 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (167 / 1024) globalCoverNode02857 globalCoverNode02858

theorem globalCoverNode02860 : (⟨(-1213 / 1024), (-303 / 256), (83 / 512), (167 / 1024)⟩ : Rectangle).Covered :=
  globalBox1435 globalEscape0710

theorem globalCoverNode02861 : (⟨(-1213 / 1024), (-303 / 256), (167 / 1024), (21 / 128)⟩ : Rectangle).Covered :=
  globalBox1436 globalEscape0711

theorem globalCoverNode02862 : (⟨(-1213 / 1024), (-303 / 256), (83 / 512), (21 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (167 / 1024) globalCoverNode02860 globalCoverNode02861

theorem globalCoverNode02863 : (⟨(-607 / 512), (-303 / 256), (83 / 512), (21 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1213 / 1024) globalCoverNode02859 globalCoverNode02862

theorem globalCoverNode02864 : (⟨(-607 / 512), (-303 / 256), (41 / 256), (21 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (83 / 512) globalCoverNode02856 globalCoverNode02863

theorem globalCoverNode02865 : (⟨(-19 / 16), (-303 / 256), (41 / 256), (21 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-607 / 512) globalCoverNode02855 globalCoverNode02864

theorem globalCoverNode02866 : (⟨(-19 / 16), (-303 / 256), (5 / 32), (21 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (41 / 256) globalCoverNode02848 globalCoverNode02865

theorem globalCoverNode02867 : (⟨(-303 / 256), (-151 / 128), (5 / 32), (41 / 256)⟩ : Rectangle).Covered :=
  globalBox1437 globalRepelling0688

theorem globalCoverNode02868 : (⟨(-303 / 256), (-605 / 512), (41 / 256), (83 / 512)⟩ : Rectangle).Covered :=
  globalBox1438 globalRepelling0689

theorem globalCoverNode02869 : (⟨(-303 / 256), (-605 / 512), (83 / 512), (21 / 128)⟩ : Rectangle).Covered :=
  globalBox1439 globalRepelling0690

theorem globalCoverNode02870 : (⟨(-303 / 256), (-605 / 512), (41 / 256), (21 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (83 / 512) globalCoverNode02868 globalCoverNode02869

theorem globalCoverNode02871 : (⟨(-605 / 512), (-151 / 128), (41 / 256), (83 / 512)⟩ : Rectangle).Covered :=
  globalBox1440 globalRepelling0691

theorem globalCoverNode02872 : (⟨(-605 / 512), (-151 / 128), (83 / 512), (21 / 128)⟩ : Rectangle).Covered :=
  globalBox1441 globalRepelling0692

theorem globalCoverNode02873 : (⟨(-605 / 512), (-151 / 128), (41 / 256), (21 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (83 / 512) globalCoverNode02871 globalCoverNode02872

theorem globalCoverNode02874 : (⟨(-303 / 256), (-151 / 128), (41 / 256), (21 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-605 / 512) globalCoverNode02870 globalCoverNode02873

theorem globalCoverNode02875 : (⟨(-303 / 256), (-151 / 128), (5 / 32), (21 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (41 / 256) globalCoverNode02867 globalCoverNode02874

theorem globalCoverNode02876 : (⟨(-19 / 16), (-151 / 128), (5 / 32), (21 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-303 / 256) globalCoverNode02866 globalCoverNode02875

theorem globalCoverNode02877 : (⟨(-19 / 16), (-1215 / 1024), (21 / 128), (169 / 1024)⟩ : Rectangle).Covered :=
  globalBox1442 globalEscape0712

theorem globalCoverNode02878 : (⟨(-19 / 16), (-1215 / 1024), (169 / 1024), (85 / 512)⟩ : Rectangle).Covered :=
  globalBox1443 globalEscape0713

theorem globalCoverNode02879 : (⟨(-19 / 16), (-1215 / 1024), (21 / 128), (85 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (169 / 1024) globalCoverNode02877 globalCoverNode02878

theorem globalCoverNode02880 : (⟨(-1215 / 1024), (-607 / 512), (21 / 128), (169 / 1024)⟩ : Rectangle).Covered :=
  globalBox1444 globalEscape0714

theorem globalCoverNode02881 : (⟨(-1215 / 1024), (-607 / 512), (169 / 1024), (85 / 512)⟩ : Rectangle).Covered :=
  globalBox1445 globalEscape0715

theorem globalCoverNode02882 : (⟨(-1215 / 1024), (-607 / 512), (21 / 128), (85 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (169 / 1024) globalCoverNode02880 globalCoverNode02881

theorem globalCoverNode02883 : (⟨(-19 / 16), (-607 / 512), (21 / 128), (85 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1215 / 1024) globalCoverNode02879 globalCoverNode02882

theorem globalCoverNode02884 : (⟨(-19 / 16), (-2431 / 2048), (85 / 512), (171 / 1024)⟩ : Rectangle).Covered :=
  globalBox1446 globalEscape0716

theorem globalCoverNode02885 : (⟨(-2431 / 2048), (-1215 / 1024), (85 / 512), (171 / 1024)⟩ : Rectangle).Covered :=
  globalBox1447 globalEscape0717

theorem globalCoverNode02886 : (⟨(-19 / 16), (-1215 / 1024), (85 / 512), (171 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-2431 / 2048) globalCoverNode02884 globalCoverNode02885

theorem globalCoverNode02887 : (⟨(-19 / 16), (-1215 / 1024), (171 / 1024), (43 / 256)⟩ : Rectangle).Covered :=
  globalBox1448 globalRepelling0693

theorem globalCoverNode02888 : (⟨(-19 / 16), (-1215 / 1024), (85 / 512), (43 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (171 / 1024) globalCoverNode02886 globalCoverNode02887

theorem globalCoverNode02889 : (⟨(-1215 / 1024), (-607 / 512), (85 / 512), (171 / 1024)⟩ : Rectangle).Covered :=
  globalBox1449 globalEscape0718

theorem globalCoverNode02890 : (⟨(-1215 / 1024), (-2429 / 2048), (171 / 1024), (343 / 2048)⟩ : Rectangle).Covered :=
  globalBox1450 globalEscape0719

theorem globalCoverNode02891 : (⟨(-1215 / 1024), (-2429 / 2048), (343 / 2048), (43 / 256)⟩ : Rectangle).Covered :=
  globalBox1451 globalEscape0720

theorem globalCoverNode02892 : (⟨(-1215 / 1024), (-2429 / 2048), (171 / 1024), (43 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (343 / 2048) globalCoverNode02890 globalCoverNode02891

theorem globalCoverNode02893 : (⟨(-2429 / 2048), (-607 / 512), (171 / 1024), (343 / 2048)⟩ : Rectangle).Covered :=
  globalBox1452 globalEscape0721

theorem globalCoverNode02894 : (⟨(-2429 / 2048), (-607 / 512), (343 / 2048), (43 / 256)⟩ : Rectangle).Covered :=
  globalBox1453 globalEscape0722

theorem globalCoverNode02895 : (⟨(-2429 / 2048), (-607 / 512), (171 / 1024), (43 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (343 / 2048) globalCoverNode02893 globalCoverNode02894

theorem globalCoverNode02896 : (⟨(-1215 / 1024), (-607 / 512), (171 / 1024), (43 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-2429 / 2048) globalCoverNode02892 globalCoverNode02895

theorem globalCoverNode02897 : (⟨(-1215 / 1024), (-607 / 512), (85 / 512), (43 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (171 / 1024) globalCoverNode02889 globalCoverNode02896

theorem globalCoverNode02898 : (⟨(-19 / 16), (-607 / 512), (85 / 512), (43 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1215 / 1024) globalCoverNode02888 globalCoverNode02897

theorem globalCoverNode02899 : (⟨(-19 / 16), (-607 / 512), (21 / 128), (43 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (85 / 512) globalCoverNode02883 globalCoverNode02898

theorem globalCoverNode02900 : (⟨(-607 / 512), (-1213 / 1024), (21 / 128), (169 / 1024)⟩ : Rectangle).Covered :=
  globalBox1454 globalEscape0723

theorem globalCoverNode02901 : (⟨(-607 / 512), (-1213 / 1024), (169 / 1024), (85 / 512)⟩ : Rectangle).Covered :=
  globalBox1455 globalEscape0724

theorem globalCoverNode02902 : (⟨(-607 / 512), (-1213 / 1024), (21 / 128), (85 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (169 / 1024) globalCoverNode02900 globalCoverNode02901

theorem globalCoverNode02903 : (⟨(-1213 / 1024), (-303 / 256), (21 / 128), (169 / 1024)⟩ : Rectangle).Covered :=
  globalBox1456 globalEscape0725

theorem globalCoverNode02904 : (⟨(-1213 / 1024), (-303 / 256), (169 / 1024), (85 / 512)⟩ : Rectangle).Covered :=
  globalBox1457 globalEscape0726

theorem globalCoverNode02905 : (⟨(-1213 / 1024), (-303 / 256), (21 / 128), (85 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (169 / 1024) globalCoverNode02903 globalCoverNode02904

theorem globalCoverNode02906 : (⟨(-607 / 512), (-303 / 256), (21 / 128), (85 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1213 / 1024) globalCoverNode02902 globalCoverNode02905

theorem globalCoverNode02907 : (⟨(-607 / 512), (-1213 / 1024), (85 / 512), (171 / 1024)⟩ : Rectangle).Covered :=
  globalBox1458 globalEscape0727

theorem globalCoverNode02908 : (⟨(-607 / 512), (-2427 / 2048), (171 / 1024), (343 / 2048)⟩ : Rectangle).Covered :=
  globalBox1459 globalEscape0728

theorem globalCoverNode02909 : (⟨(-607 / 512), (-2427 / 2048), (343 / 2048), (43 / 256)⟩ : Rectangle).Covered :=
  globalBox1460 globalEscape0729

theorem globalCoverNode02910 : (⟨(-607 / 512), (-2427 / 2048), (171 / 1024), (43 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (343 / 2048) globalCoverNode02908 globalCoverNode02909

theorem globalCoverNode02911 : (⟨(-2427 / 2048), (-1213 / 1024), (171 / 1024), (343 / 2048)⟩ : Rectangle).Covered :=
  globalBox1461 globalEscape0730

theorem globalCoverNode02912 : (⟨(-2427 / 2048), (-1213 / 1024), (343 / 2048), (43 / 256)⟩ : Rectangle).Covered :=
  globalBox1462 globalEscape0731

theorem globalCoverNode02913 : (⟨(-2427 / 2048), (-1213 / 1024), (171 / 1024), (43 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (343 / 2048) globalCoverNode02911 globalCoverNode02912

theorem globalCoverNode02914 : (⟨(-607 / 512), (-1213 / 1024), (171 / 1024), (43 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-2427 / 2048) globalCoverNode02910 globalCoverNode02913

theorem globalCoverNode02915 : (⟨(-607 / 512), (-1213 / 1024), (85 / 512), (43 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (171 / 1024) globalCoverNode02907 globalCoverNode02914

theorem globalCoverNode02916 : (⟨(-1213 / 1024), (-303 / 256), (85 / 512), (171 / 1024)⟩ : Rectangle).Covered :=
  globalBox1463 globalEscape0732

theorem globalCoverNode02917 : (⟨(-1213 / 1024), (-2425 / 2048), (171 / 1024), (43 / 256)⟩ : Rectangle).Covered :=
  globalBox1464 globalEscape0733

theorem globalCoverNode02918 : (⟨(-2425 / 2048), (-303 / 256), (171 / 1024), (43 / 256)⟩ : Rectangle).Covered :=
  globalBox1465 globalEscape0734

theorem globalCoverNode02919 : (⟨(-1213 / 1024), (-303 / 256), (171 / 1024), (43 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-2425 / 2048) globalCoverNode02917 globalCoverNode02918

theorem globalCoverNode02920 : (⟨(-1213 / 1024), (-303 / 256), (85 / 512), (43 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (171 / 1024) globalCoverNode02916 globalCoverNode02919

theorem globalCoverNode02921 : (⟨(-607 / 512), (-303 / 256), (85 / 512), (43 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1213 / 1024) globalCoverNode02915 globalCoverNode02920

theorem globalCoverNode02922 : (⟨(-607 / 512), (-303 / 256), (21 / 128), (43 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (85 / 512) globalCoverNode02906 globalCoverNode02921

theorem globalCoverNode02923 : (⟨(-19 / 16), (-303 / 256), (21 / 128), (43 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-607 / 512) globalCoverNode02899 globalCoverNode02922

theorem globalCoverNode02924 : (⟨(-19 / 16), (-1215 / 1024), (43 / 256), (173 / 1024)⟩ : Rectangle).Covered :=
  globalBox1466 globalRepelling0694

theorem globalCoverNode02925 : (⟨(-19 / 16), (-1215 / 1024), (173 / 1024), (87 / 512)⟩ : Rectangle).Covered :=
  globalBox1467 globalRepelling0695

theorem globalCoverNode02926 : (⟨(-19 / 16), (-1215 / 1024), (43 / 256), (87 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (173 / 1024) globalCoverNode02924 globalCoverNode02925

theorem globalCoverNode02927 : (⟨(-1215 / 1024), (-607 / 512), (43 / 256), (173 / 1024)⟩ : Rectangle).Covered :=
  globalBox1468 globalRepelling0696

theorem globalCoverNode02928 : (⟨(-1215 / 1024), (-607 / 512), (173 / 1024), (87 / 512)⟩ : Rectangle).Covered :=
  globalBox1469 globalRepelling0697

theorem globalCoverNode02929 : (⟨(-1215 / 1024), (-607 / 512), (43 / 256), (87 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (173 / 1024) globalCoverNode02927 globalCoverNode02928

theorem globalCoverNode02930 : (⟨(-19 / 16), (-607 / 512), (43 / 256), (87 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1215 / 1024) globalCoverNode02926 globalCoverNode02929

theorem globalCoverNode02931 : (⟨(-19 / 16), (-607 / 512), (87 / 512), (11 / 64)⟩ : Rectangle).Covered :=
  globalBox1470 globalRepelling0698

theorem globalCoverNode02932 : (⟨(-19 / 16), (-607 / 512), (43 / 256), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (87 / 512) globalCoverNode02930 globalCoverNode02931

theorem globalCoverNode02933 : (⟨(-607 / 512), (-2427 / 2048), (43 / 256), (345 / 2048)⟩ : Rectangle).Covered :=
  globalBox1471 globalEscape0735

theorem globalCoverNode02934 : (⟨(-607 / 512), (-2427 / 2048), (345 / 2048), (173 / 1024)⟩ : Rectangle).Covered :=
  globalBox1472 globalEscape0736

theorem globalCoverNode02935 : (⟨(-607 / 512), (-2427 / 2048), (43 / 256), (173 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (345 / 2048) globalCoverNode02933 globalCoverNode02934

theorem globalCoverNode02936 : (⟨(-2427 / 2048), (-1213 / 1024), (43 / 256), (345 / 2048)⟩ : Rectangle).Covered :=
  globalBox1473 globalEscape0737

theorem globalCoverNode02937 : (⟨(-2427 / 2048), (-1213 / 1024), (345 / 2048), (173 / 1024)⟩ : Rectangle).Covered :=
  globalBox1474 globalEscape0738

theorem globalCoverNode02938 : (⟨(-2427 / 2048), (-1213 / 1024), (43 / 256), (173 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (345 / 2048) globalCoverNode02936 globalCoverNode02937

theorem globalCoverNode02939 : (⟨(-607 / 512), (-1213 / 1024), (43 / 256), (173 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-2427 / 2048) globalCoverNode02935 globalCoverNode02938

theorem globalCoverNode02940 : (⟨(-607 / 512), (-1213 / 1024), (173 / 1024), (87 / 512)⟩ : Rectangle).Covered :=
  globalBox1475 globalRepelling0699

theorem globalCoverNode02941 : (⟨(-607 / 512), (-1213 / 1024), (43 / 256), (87 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (173 / 1024) globalCoverNode02939 globalCoverNode02940

theorem globalCoverNode02942 : (⟨(-1213 / 1024), (-2425 / 2048), (43 / 256), (345 / 2048)⟩ : Rectangle).Covered :=
  globalBox1476 globalEscape0739

theorem globalCoverNode02943 : (⟨(-1213 / 1024), (-2425 / 2048), (345 / 2048), (173 / 1024)⟩ : Rectangle).Covered :=
  globalBox1477 globalEscape0740

theorem globalCoverNode02944 : (⟨(-1213 / 1024), (-2425 / 2048), (43 / 256), (173 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (345 / 2048) globalCoverNode02942 globalCoverNode02943

theorem globalCoverNode02945 : (⟨(-2425 / 2048), (-303 / 256), (43 / 256), (345 / 2048)⟩ : Rectangle).Covered :=
  globalBox1478 globalEscape0741

theorem globalCoverNode02946 : (⟨(-2425 / 2048), (-303 / 256), (345 / 2048), (173 / 1024)⟩ : Rectangle).Covered :=
  globalBox1479 globalEscape0742

theorem globalCoverNode02947 : (⟨(-2425 / 2048), (-303 / 256), (43 / 256), (173 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (345 / 2048) globalCoverNode02945 globalCoverNode02946

theorem globalCoverNode02948 : (⟨(-1213 / 1024), (-303 / 256), (43 / 256), (173 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-2425 / 2048) globalCoverNode02944 globalCoverNode02947

theorem globalCoverNode02949 : (⟨(-1213 / 1024), (-2425 / 2048), (173 / 1024), (347 / 2048)⟩ : Rectangle).Covered :=
  globalBox1480 globalRepelling0700

theorem globalCoverNode02950 : (⟨(-1213 / 1024), (-2425 / 2048), (347 / 2048), (87 / 512)⟩ : Rectangle).Covered :=
  globalBox1481 globalRepelling0701

theorem globalCoverNode02951 : (⟨(-1213 / 1024), (-2425 / 2048), (173 / 1024), (87 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (347 / 2048) globalCoverNode02949 globalCoverNode02950

theorem globalCoverNode02952 : (⟨(-2425 / 2048), (-303 / 256), (173 / 1024), (347 / 2048)⟩ : Rectangle).Covered :=
  globalBox1482 globalEscape0743

theorem globalCoverNode02953 : (⟨(-2425 / 2048), (-303 / 256), (347 / 2048), (87 / 512)⟩ : Rectangle).Covered :=
  globalBox1483 globalRepelling0702

theorem globalCoverNode02954 : (⟨(-2425 / 2048), (-303 / 256), (173 / 1024), (87 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (347 / 2048) globalCoverNode02952 globalCoverNode02953

theorem globalCoverNode02955 : (⟨(-1213 / 1024), (-303 / 256), (173 / 1024), (87 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-2425 / 2048) globalCoverNode02951 globalCoverNode02954

theorem globalCoverNode02956 : (⟨(-1213 / 1024), (-303 / 256), (43 / 256), (87 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (173 / 1024) globalCoverNode02948 globalCoverNode02955

theorem globalCoverNode02957 : (⟨(-607 / 512), (-303 / 256), (43 / 256), (87 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1213 / 1024) globalCoverNode02941 globalCoverNode02956

theorem globalCoverNode02958 : (⟨(-607 / 512), (-1213 / 1024), (87 / 512), (175 / 1024)⟩ : Rectangle).Covered :=
  globalBox1484 globalRepelling0703

theorem globalCoverNode02959 : (⟨(-607 / 512), (-1213 / 1024), (175 / 1024), (11 / 64)⟩ : Rectangle).Covered :=
  globalBox1485 globalRepelling0704

theorem globalCoverNode02960 : (⟨(-607 / 512), (-1213 / 1024), (87 / 512), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (175 / 1024) globalCoverNode02958 globalCoverNode02959

theorem globalCoverNode02961 : (⟨(-1213 / 1024), (-303 / 256), (87 / 512), (175 / 1024)⟩ : Rectangle).Covered :=
  globalBox1486 globalRepelling0705

theorem globalCoverNode02962 : (⟨(-1213 / 1024), (-303 / 256), (175 / 1024), (11 / 64)⟩ : Rectangle).Covered :=
  globalBox1487 globalRepelling0706

theorem globalCoverNode02963 : (⟨(-1213 / 1024), (-303 / 256), (87 / 512), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (175 / 1024) globalCoverNode02961 globalCoverNode02962

theorem globalCoverNode02964 : (⟨(-607 / 512), (-303 / 256), (87 / 512), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1213 / 1024) globalCoverNode02960 globalCoverNode02963

theorem globalCoverNode02965 : (⟨(-607 / 512), (-303 / 256), (43 / 256), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (87 / 512) globalCoverNode02957 globalCoverNode02964

theorem globalCoverNode02966 : (⟨(-19 / 16), (-303 / 256), (43 / 256), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-607 / 512) globalCoverNode02932 globalCoverNode02965

theorem globalCoverNode02967 : (⟨(-19 / 16), (-303 / 256), (21 / 128), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (43 / 256) globalCoverNode02923 globalCoverNode02966

theorem globalCoverNode02968 : (⟨(-303 / 256), (-1211 / 1024), (21 / 128), (169 / 1024)⟩ : Rectangle).Covered :=
  globalBox1488 globalEscape0744

theorem globalCoverNode02969 : (⟨(-303 / 256), (-1211 / 1024), (169 / 1024), (85 / 512)⟩ : Rectangle).Covered :=
  globalBox1489 globalEscape0745

theorem globalCoverNode02970 : (⟨(-303 / 256), (-1211 / 1024), (21 / 128), (85 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (169 / 1024) globalCoverNode02968 globalCoverNode02969

theorem globalCoverNode02971 : (⟨(-1211 / 1024), (-605 / 512), (21 / 128), (169 / 1024)⟩ : Rectangle).Covered :=
  globalBox1490 globalEscape0746

theorem globalCoverNode02972 : (⟨(-1211 / 1024), (-605 / 512), (169 / 1024), (85 / 512)⟩ : Rectangle).Covered :=
  globalBox1491 globalEscape0747

theorem globalCoverNode02973 : (⟨(-1211 / 1024), (-605 / 512), (21 / 128), (85 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (169 / 1024) globalCoverNode02971 globalCoverNode02972

theorem globalCoverNode02974 : (⟨(-303 / 256), (-605 / 512), (21 / 128), (85 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1211 / 1024) globalCoverNode02970 globalCoverNode02973

theorem globalCoverNode02975 : (⟨(-303 / 256), (-1211 / 1024), (85 / 512), (171 / 1024)⟩ : Rectangle).Covered :=
  globalBox1492 globalEscape0748

theorem globalCoverNode02976 : (⟨(-303 / 256), (-2423 / 2048), (171 / 1024), (43 / 256)⟩ : Rectangle).Covered :=
  globalBox1493 globalEscape0749

theorem globalCoverNode02977 : (⟨(-2423 / 2048), (-1211 / 1024), (171 / 1024), (43 / 256)⟩ : Rectangle).Covered :=
  globalBox1494 globalEscape0750

theorem globalCoverNode02978 : (⟨(-303 / 256), (-1211 / 1024), (171 / 1024), (43 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-2423 / 2048) globalCoverNode02976 globalCoverNode02977

theorem globalCoverNode02979 : (⟨(-303 / 256), (-1211 / 1024), (85 / 512), (43 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (171 / 1024) globalCoverNode02975 globalCoverNode02978

theorem globalCoverNode02980 : (⟨(-1211 / 1024), (-605 / 512), (85 / 512), (171 / 1024)⟩ : Rectangle).Covered :=
  globalBox1495 globalEscape0751

theorem globalCoverNode02981 : (⟨(-1211 / 1024), (-2421 / 2048), (171 / 1024), (43 / 256)⟩ : Rectangle).Covered :=
  globalBox1496 globalEscape0752

theorem globalCoverNode02982 : (⟨(-2421 / 2048), (-605 / 512), (171 / 1024), (43 / 256)⟩ : Rectangle).Covered :=
  globalBox1497 globalEscape0753

theorem globalCoverNode02983 : (⟨(-1211 / 1024), (-605 / 512), (171 / 1024), (43 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-2421 / 2048) globalCoverNode02981 globalCoverNode02982

theorem globalCoverNode02984 : (⟨(-1211 / 1024), (-605 / 512), (85 / 512), (43 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (171 / 1024) globalCoverNode02980 globalCoverNode02983

theorem globalCoverNode02985 : (⟨(-303 / 256), (-605 / 512), (85 / 512), (43 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1211 / 1024) globalCoverNode02979 globalCoverNode02984

theorem globalCoverNode02986 : (⟨(-303 / 256), (-605 / 512), (21 / 128), (43 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (85 / 512) globalCoverNode02974 globalCoverNode02985

theorem globalCoverNode02987 : (⟨(-605 / 512), (-151 / 128), (21 / 128), (85 / 512)⟩ : Rectangle).Covered :=
  globalBox1498 globalRepelling0707

theorem globalCoverNode02988 : (⟨(-605 / 512), (-1209 / 1024), (85 / 512), (171 / 1024)⟩ : Rectangle).Covered :=
  globalBox1499 globalEscape0754

theorem globalCoverNode02989 : (⟨(-605 / 512), (-2419 / 2048), (171 / 1024), (43 / 256)⟩ : Rectangle).Covered :=
  globalBox1500 globalEscape0755

theorem globalCoverNode02990 : (⟨(-2419 / 2048), (-1209 / 1024), (171 / 1024), (43 / 256)⟩ : Rectangle).Covered :=
  globalBox1501 globalEscape0756

theorem globalCoverNode02991 : (⟨(-605 / 512), (-1209 / 1024), (171 / 1024), (43 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-2419 / 2048) globalCoverNode02989 globalCoverNode02990

theorem globalCoverNode02992 : (⟨(-605 / 512), (-1209 / 1024), (85 / 512), (43 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (171 / 1024) globalCoverNode02988 globalCoverNode02991

theorem globalCoverNode02993 : (⟨(-1209 / 1024), (-151 / 128), (85 / 512), (171 / 1024)⟩ : Rectangle).Covered :=
  globalBox1502 globalEscape0757

theorem globalCoverNode02994 : (⟨(-1209 / 1024), (-151 / 128), (171 / 1024), (43 / 256)⟩ : Rectangle).Covered :=
  globalBox1503 globalRepelling0708

theorem globalCoverNode02995 : (⟨(-1209 / 1024), (-151 / 128), (85 / 512), (43 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (171 / 1024) globalCoverNode02993 globalCoverNode02994

theorem globalCoverNode02996 : (⟨(-605 / 512), (-151 / 128), (85 / 512), (43 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1209 / 1024) globalCoverNode02992 globalCoverNode02995

theorem globalCoverNode02997 : (⟨(-605 / 512), (-151 / 128), (21 / 128), (43 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (85 / 512) globalCoverNode02987 globalCoverNode02996

theorem globalCoverNode02998 : (⟨(-303 / 256), (-151 / 128), (21 / 128), (43 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-605 / 512) globalCoverNode02986 globalCoverNode02997

theorem globalCoverNode02999 : (⟨(-303 / 256), (-2423 / 2048), (43 / 256), (345 / 2048)⟩ : Rectangle).Covered :=
  globalBox1504 globalEscape0758

theorem globalCoverNode03000 : (⟨(-303 / 256), (-2423 / 2048), (345 / 2048), (173 / 1024)⟩ : Rectangle).Covered :=
  globalBox1505 globalEscape0759

theorem globalCoverNode03001 : (⟨(-303 / 256), (-2423 / 2048), (43 / 256), (173 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (345 / 2048) globalCoverNode02999 globalCoverNode03000

theorem globalCoverNode03002 : (⟨(-2423 / 2048), (-1211 / 1024), (43 / 256), (345 / 2048)⟩ : Rectangle).Covered :=
  globalBox1506 globalEscape0760

theorem globalCoverNode03003 : (⟨(-2423 / 2048), (-1211 / 1024), (345 / 2048), (173 / 1024)⟩ : Rectangle).Covered :=
  globalBox1507 globalEscape0761

theorem globalCoverNode03004 : (⟨(-2423 / 2048), (-1211 / 1024), (43 / 256), (173 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (345 / 2048) globalCoverNode03002 globalCoverNode03003

theorem globalCoverNode03005 : (⟨(-303 / 256), (-1211 / 1024), (43 / 256), (173 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-2423 / 2048) globalCoverNode03001 globalCoverNode03004

theorem globalCoverNode03006 : (⟨(-303 / 256), (-2423 / 2048), (173 / 1024), (347 / 2048)⟩ : Rectangle).Covered :=
  globalBox1508 globalEscape0762

theorem globalCoverNode03007 : (⟨(-303 / 256), (-2423 / 2048), (347 / 2048), (87 / 512)⟩ : Rectangle).Covered :=
  globalBox1509 globalRepelling0709

theorem globalCoverNode03008 : (⟨(-303 / 256), (-2423 / 2048), (173 / 1024), (87 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (347 / 2048) globalCoverNode03006 globalCoverNode03007

theorem globalCoverNode03009 : (⟨(-2423 / 2048), (-1211 / 1024), (173 / 1024), (347 / 2048)⟩ : Rectangle).Covered :=
  globalBox1510 globalEscape0763

theorem globalCoverNode03010 : (⟨(-2423 / 2048), (-4845 / 4096), (347 / 2048), (87 / 512)⟩ : Rectangle).Covered :=
  globalBox1511 globalEscape0764

theorem globalCoverNode03011 : (⟨(-4845 / 4096), (-1211 / 1024), (347 / 2048), (87 / 512)⟩ : Rectangle).Covered :=
  globalBox1512 globalEscape0765

theorem globalCoverNode03012 : (⟨(-2423 / 2048), (-1211 / 1024), (347 / 2048), (87 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-4845 / 4096) globalCoverNode03010 globalCoverNode03011

theorem globalCoverNode03013 : (⟨(-2423 / 2048), (-1211 / 1024), (173 / 1024), (87 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (347 / 2048) globalCoverNode03009 globalCoverNode03012

theorem globalCoverNode03014 : (⟨(-303 / 256), (-1211 / 1024), (173 / 1024), (87 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-2423 / 2048) globalCoverNode03008 globalCoverNode03013

theorem globalCoverNode03015 : (⟨(-303 / 256), (-1211 / 1024), (43 / 256), (87 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (173 / 1024) globalCoverNode03005 globalCoverNode03014

theorem globalCoverNode03016 : (⟨(-1211 / 1024), (-2421 / 2048), (43 / 256), (345 / 2048)⟩ : Rectangle).Covered :=
  globalBox1513 globalEscape0766

theorem globalCoverNode03017 : (⟨(-1211 / 1024), (-2421 / 2048), (345 / 2048), (173 / 1024)⟩ : Rectangle).Covered :=
  globalBox1514 globalEscape0767

theorem globalCoverNode03018 : (⟨(-1211 / 1024), (-2421 / 2048), (43 / 256), (173 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (345 / 2048) globalCoverNode03016 globalCoverNode03017

theorem globalCoverNode03019 : (⟨(-2421 / 2048), (-605 / 512), (43 / 256), (345 / 2048)⟩ : Rectangle).Covered :=
  globalBox1515 globalEscape0768

theorem globalCoverNode03020 : (⟨(-2421 / 2048), (-605 / 512), (345 / 2048), (173 / 1024)⟩ : Rectangle).Covered :=
  globalBox1516 globalEscape0769

theorem globalCoverNode03021 : (⟨(-2421 / 2048), (-605 / 512), (43 / 256), (173 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (345 / 2048) globalCoverNode03019 globalCoverNode03020

theorem globalCoverNode03022 : (⟨(-1211 / 1024), (-605 / 512), (43 / 256), (173 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-2421 / 2048) globalCoverNode03018 globalCoverNode03021

theorem globalCoverNode03023 : (⟨(-1211 / 1024), (-2421 / 2048), (173 / 1024), (347 / 2048)⟩ : Rectangle).Covered :=
  globalBox1517 globalEscape0770

theorem globalCoverNode03024 : (⟨(-1211 / 1024), (-4843 / 4096), (347 / 2048), (87 / 512)⟩ : Rectangle).Covered :=
  globalBox1518 globalEscape0771

theorem globalCoverNode03025 : (⟨(-4843 / 4096), (-2421 / 2048), (347 / 2048), (87 / 512)⟩ : Rectangle).Covered :=
  globalBox1519 globalEscape0772

theorem globalCoverNode03026 : (⟨(-1211 / 1024), (-2421 / 2048), (347 / 2048), (87 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-4843 / 4096) globalCoverNode03024 globalCoverNode03025

theorem globalCoverNode03027 : (⟨(-1211 / 1024), (-2421 / 2048), (173 / 1024), (87 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (347 / 2048) globalCoverNode03023 globalCoverNode03026

theorem globalCoverNode03028 : (⟨(-2421 / 2048), (-605 / 512), (173 / 1024), (347 / 2048)⟩ : Rectangle).Covered :=
  globalBox1520 globalEscape0773

theorem globalCoverNode03029 : (⟨(-2421 / 2048), (-4841 / 4096), (347 / 2048), (87 / 512)⟩ : Rectangle).Covered :=
  globalBox1521 globalEscape0774

theorem globalCoverNode03030 : (⟨(-4841 / 4096), (-605 / 512), (347 / 2048), (87 / 512)⟩ : Rectangle).Covered :=
  globalBox1522 globalEscape0775

theorem globalCoverNode03031 : (⟨(-2421 / 2048), (-605 / 512), (347 / 2048), (87 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-4841 / 4096) globalCoverNode03029 globalCoverNode03030

theorem globalCoverNode03032 : (⟨(-2421 / 2048), (-605 / 512), (173 / 1024), (87 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (347 / 2048) globalCoverNode03028 globalCoverNode03031

theorem globalCoverNode03033 : (⟨(-1211 / 1024), (-605 / 512), (173 / 1024), (87 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-2421 / 2048) globalCoverNode03027 globalCoverNode03032

theorem globalCoverNode03034 : (⟨(-1211 / 1024), (-605 / 512), (43 / 256), (87 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (173 / 1024) globalCoverNode03022 globalCoverNode03033

theorem globalCoverNode03035 : (⟨(-303 / 256), (-605 / 512), (43 / 256), (87 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1211 / 1024) globalCoverNode03015 globalCoverNode03034

theorem globalCoverNode03036 : (⟨(-303 / 256), (-2423 / 2048), (87 / 512), (349 / 2048)⟩ : Rectangle).Covered :=
  globalBox1523 globalRepelling0710

theorem globalCoverNode03037 : (⟨(-303 / 256), (-2423 / 2048), (349 / 2048), (175 / 1024)⟩ : Rectangle).Covered :=
  globalBox1524 globalRepelling0711

theorem globalCoverNode03038 : (⟨(-303 / 256), (-2423 / 2048), (87 / 512), (175 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (349 / 2048) globalCoverNode03036 globalCoverNode03037

theorem globalCoverNode03039 : (⟨(-2423 / 2048), (-1211 / 1024), (87 / 512), (349 / 2048)⟩ : Rectangle).Covered :=
  globalBox1525 globalRepelling0712

theorem globalCoverNode03040 : (⟨(-2423 / 2048), (-1211 / 1024), (349 / 2048), (175 / 1024)⟩ : Rectangle).Covered :=
  globalBox1526 globalRepelling0713

theorem globalCoverNode03041 : (⟨(-2423 / 2048), (-1211 / 1024), (87 / 512), (175 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (349 / 2048) globalCoverNode03039 globalCoverNode03040

theorem globalCoverNode03042 : (⟨(-303 / 256), (-1211 / 1024), (87 / 512), (175 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-2423 / 2048) globalCoverNode03038 globalCoverNode03041

theorem globalCoverNode03043 : (⟨(-303 / 256), (-1211 / 1024), (175 / 1024), (11 / 64)⟩ : Rectangle).Covered :=
  globalBox1527 globalRepelling0714

theorem globalCoverNode03044 : (⟨(-303 / 256), (-1211 / 1024), (87 / 512), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (175 / 1024) globalCoverNode03042 globalCoverNode03043

theorem globalCoverNode03045 : (⟨(-1211 / 1024), (-4843 / 4096), (87 / 512), (349 / 2048)⟩ : Rectangle).Covered :=
  globalBox1528 globalEscape0776

theorem globalCoverNode03046 : (⟨(-4843 / 4096), (-2421 / 2048), (87 / 512), (349 / 2048)⟩ : Rectangle).Covered :=
  globalBox1529 globalEscape0777

theorem globalCoverNode03047 : (⟨(-1211 / 1024), (-2421 / 2048), (87 / 512), (349 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-4843 / 4096) globalCoverNode03045 globalCoverNode03046

theorem globalCoverNode03048 : (⟨(-1211 / 1024), (-2421 / 2048), (349 / 2048), (175 / 1024)⟩ : Rectangle).Covered :=
  globalBox1530 globalRepelling0715

theorem globalCoverNode03049 : (⟨(-1211 / 1024), (-2421 / 2048), (87 / 512), (175 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (349 / 2048) globalCoverNode03047 globalCoverNode03048

theorem globalCoverNode03050 : (⟨(-2421 / 2048), (-4841 / 4096), (87 / 512), (349 / 2048)⟩ : Rectangle).Covered :=
  globalBox1531 globalEscape0778

theorem globalCoverNode03051 : (⟨(-4841 / 4096), (-605 / 512), (87 / 512), (349 / 2048)⟩ : Rectangle).Covered :=
  globalBox1532 globalEscape0779

theorem globalCoverNode03052 : (⟨(-2421 / 2048), (-605 / 512), (87 / 512), (349 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-4841 / 4096) globalCoverNode03050 globalCoverNode03051

theorem globalCoverNode03053 : (⟨(-2421 / 2048), (-4841 / 4096), (349 / 2048), (175 / 1024)⟩ : Rectangle).Covered :=
  globalBox1533 globalEscape0780

theorem globalCoverNode03054 : (⟨(-4841 / 4096), (-605 / 512), (349 / 2048), (175 / 1024)⟩ : Rectangle).Covered :=
  globalBox1534 globalEscape0781

theorem globalCoverNode03055 : (⟨(-2421 / 2048), (-605 / 512), (349 / 2048), (175 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-4841 / 4096) globalCoverNode03053 globalCoverNode03054

theorem globalCoverNode03056 : (⟨(-2421 / 2048), (-605 / 512), (87 / 512), (175 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (349 / 2048) globalCoverNode03052 globalCoverNode03055

theorem globalCoverNode03057 : (⟨(-1211 / 1024), (-605 / 512), (87 / 512), (175 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-2421 / 2048) globalCoverNode03049 globalCoverNode03056

theorem globalCoverNode03058 : (⟨(-1211 / 1024), (-2421 / 2048), (175 / 1024), (351 / 2048)⟩ : Rectangle).Covered :=
  globalBox1535 globalRepelling0716

theorem globalCoverNode03059 : (⟨(-1211 / 1024), (-2421 / 2048), (351 / 2048), (11 / 64)⟩ : Rectangle).Covered :=
  globalBox1536

theorem globalCoverNode03060 : (⟨(-1211 / 1024), (-2421 / 2048), (175 / 1024), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (351 / 2048) globalCoverNode03058 globalCoverNode03059

theorem globalCoverNode03061 : (⟨(-2421 / 2048), (-605 / 512), (175 / 1024), (11 / 64)⟩ : Rectangle).Covered :=
  globalBox1537

theorem globalCoverNode03062 : (⟨(-1211 / 1024), (-605 / 512), (175 / 1024), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-2421 / 2048) globalCoverNode03060 globalCoverNode03061

theorem globalCoverNode03063 : (⟨(-1211 / 1024), (-605 / 512), (87 / 512), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (175 / 1024) globalCoverNode03057 globalCoverNode03062

theorem globalCoverNode03064 : (⟨(-303 / 256), (-605 / 512), (87 / 512), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1211 / 1024) globalCoverNode03044 globalCoverNode03063

theorem globalCoverNode03065 : (⟨(-303 / 256), (-605 / 512), (43 / 256), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (87 / 512) globalCoverNode03035 globalCoverNode03064

theorem globalCoverNode03066 : (⟨(-605 / 512), (-2419 / 2048), (43 / 256), (345 / 2048)⟩ : Rectangle).Covered :=
  globalBox1538 globalEscape0782

theorem globalCoverNode03067 : (⟨(-605 / 512), (-2419 / 2048), (345 / 2048), (173 / 1024)⟩ : Rectangle).Covered :=
  globalBox1539 globalEscape0783

theorem globalCoverNode03068 : (⟨(-605 / 512), (-2419 / 2048), (43 / 256), (173 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (345 / 2048) globalCoverNode03066 globalCoverNode03067

theorem globalCoverNode03069 : (⟨(-2419 / 2048), (-1209 / 1024), (43 / 256), (345 / 2048)⟩ : Rectangle).Covered :=
  globalBox1540 globalEscape0784

theorem globalCoverNode03070 : (⟨(-2419 / 2048), (-1209 / 1024), (345 / 2048), (173 / 1024)⟩ : Rectangle).Covered :=
  globalBox1541 globalEscape0785

theorem globalCoverNode03071 : (⟨(-2419 / 2048), (-1209 / 1024), (43 / 256), (173 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (345 / 2048) globalCoverNode03069 globalCoverNode03070

end Submission.Obl.characteristic_ray_cover_second_quadrant.GlobalParameterCover
