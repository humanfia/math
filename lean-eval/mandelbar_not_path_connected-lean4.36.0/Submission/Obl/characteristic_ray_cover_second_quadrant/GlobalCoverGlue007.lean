import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_second_quadrant.GlobalCoverGlue006

open Submission.Obl.relative_characteristic_wake
open Submission.Obl.localized_attachment_neutral_data

namespace Submission.Obl.characteristic_ray_cover_second_quadrant.GlobalParameterCover

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalCoverNode01792 : (⟨(-473 / 256), (-3783 / 2048), (1 / 512), (3 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (5 / 2048) globalCoverNode01790 globalCoverNode01791

theorem globalCoverNode01793 : (⟨(-3783 / 2048), (-1891 / 1024), (1 / 512), (5 / 2048)⟩ : Rectangle).Covered :=
  globalBox0900 globalEscape0395

theorem globalCoverNode01794 : (⟨(-3783 / 2048), (-1891 / 1024), (5 / 2048), (3 / 1024)⟩ : Rectangle).Covered :=
  globalBox0901 globalEscape0396

theorem globalCoverNode01795 : (⟨(-3783 / 2048), (-1891 / 1024), (1 / 512), (3 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (5 / 2048) globalCoverNode01793 globalCoverNode01794

theorem globalCoverNode01796 : (⟨(-473 / 256), (-1891 / 1024), (1 / 512), (3 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-3783 / 2048) globalCoverNode01792 globalCoverNode01795

theorem globalCoverNode01797 : (⟨(-473 / 256), (-3783 / 2048), (3 / 1024), (1 / 256)⟩ : Rectangle).Covered :=
  globalBox0902 globalEscape0397

theorem globalCoverNode01798 : (⟨(-3783 / 2048), (-1891 / 1024), (3 / 1024), (1 / 256)⟩ : Rectangle).Covered :=
  globalBox0903 globalEscape0398

theorem globalCoverNode01799 : (⟨(-473 / 256), (-1891 / 1024), (3 / 1024), (1 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-3783 / 2048) globalCoverNode01797 globalCoverNode01798

theorem globalCoverNode01800 : (⟨(-473 / 256), (-1891 / 1024), (1 / 512), (1 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 1024) globalCoverNode01796 globalCoverNode01799

theorem globalCoverNode01801 : (⟨(-1891 / 1024), (-3781 / 2048), (1 / 512), (5 / 2048)⟩ : Rectangle).Covered :=
  globalBox0904 globalEscape0399

theorem globalCoverNode01802 : (⟨(-1891 / 1024), (-3781 / 2048), (5 / 2048), (3 / 1024)⟩ : Rectangle).Covered :=
  globalBox0905 globalEscape0400

theorem globalCoverNode01803 : (⟨(-1891 / 1024), (-3781 / 2048), (1 / 512), (3 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (5 / 2048) globalCoverNode01801 globalCoverNode01802

theorem globalCoverNode01804 : (⟨(-3781 / 2048), (-945 / 512), (1 / 512), (5 / 2048)⟩ : Rectangle).Covered :=
  globalBox0906 globalEscape0401

theorem globalCoverNode01805 : (⟨(-3781 / 2048), (-945 / 512), (5 / 2048), (3 / 1024)⟩ : Rectangle).Covered :=
  globalBox0907 globalEscape0402

theorem globalCoverNode01806 : (⟨(-3781 / 2048), (-945 / 512), (1 / 512), (3 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (5 / 2048) globalCoverNode01804 globalCoverNode01805

theorem globalCoverNode01807 : (⟨(-1891 / 1024), (-945 / 512), (1 / 512), (3 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-3781 / 2048) globalCoverNode01803 globalCoverNode01806

theorem globalCoverNode01808 : (⟨(-1891 / 1024), (-3781 / 2048), (3 / 1024), (1 / 256)⟩ : Rectangle).Covered :=
  globalBox0908 globalEscape0403

theorem globalCoverNode01809 : (⟨(-3781 / 2048), (-945 / 512), (3 / 1024), (1 / 256)⟩ : Rectangle).Covered :=
  globalBox0909 globalEscape0404

theorem globalCoverNode01810 : (⟨(-1891 / 1024), (-945 / 512), (3 / 1024), (1 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-3781 / 2048) globalCoverNode01808 globalCoverNode01809

theorem globalCoverNode01811 : (⟨(-1891 / 1024), (-945 / 512), (1 / 512), (1 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 1024) globalCoverNode01807 globalCoverNode01810

theorem globalCoverNode01812 : (⟨(-473 / 256), (-945 / 512), (1 / 512), (1 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1891 / 1024) globalCoverNode01800 globalCoverNode01811

theorem globalCoverNode01813 : (⟨(-473 / 256), (-945 / 512), 0, (1 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 512) globalCoverNode01789 globalCoverNode01812

theorem globalCoverNode01814 : (⟨(-945 / 512), (-7559 / 4096), 0, (1 / 4096)⟩ : Rectangle).Covered :=
  globalBox0910 globalRepelling0468

theorem globalCoverNode01815 : (⟨(-945 / 512), (-7559 / 4096), (1 / 4096), (1 / 2048)⟩ : Rectangle).Covered :=
  globalBox0911 globalRepelling0469

theorem globalCoverNode01816 : (⟨(-945 / 512), (-7559 / 4096), 0, (1 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 4096) globalCoverNode01814 globalCoverNode01815

theorem globalCoverNode01817 : (⟨(-7559 / 4096), (-3779 / 2048), 0, (1 / 4096)⟩ : Rectangle).Covered :=
  globalBox0912 globalRepelling0470

theorem globalCoverNode01818 : (⟨(-7559 / 4096), (-3779 / 2048), (1 / 4096), (1 / 2048)⟩ : Rectangle).Covered :=
  globalBox0913 globalRepelling0471

theorem globalCoverNode01819 : (⟨(-7559 / 4096), (-3779 / 2048), 0, (1 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 4096) globalCoverNode01817 globalCoverNode01818

theorem globalCoverNode01820 : (⟨(-945 / 512), (-3779 / 2048), 0, (1 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-7559 / 4096) globalCoverNode01816 globalCoverNode01819

theorem globalCoverNode01821 : (⟨(-945 / 512), (-7559 / 4096), (1 / 2048), (3 / 4096)⟩ : Rectangle).Covered :=
  globalBox0914 globalRepelling0472

theorem globalCoverNode01822 : (⟨(-945 / 512), (-15119 / 8192), (3 / 4096), (1 / 1024)⟩ : Rectangle).Covered :=
  globalBox0915 globalEscape0405

theorem globalCoverNode01823 : (⟨(-15119 / 8192), (-7559 / 4096), (3 / 4096), (1 / 1024)⟩ : Rectangle).Covered :=
  globalBox0916 globalEscape0406

theorem globalCoverNode01824 : (⟨(-945 / 512), (-7559 / 4096), (3 / 4096), (1 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-15119 / 8192) globalCoverNode01822 globalCoverNode01823

theorem globalCoverNode01825 : (⟨(-945 / 512), (-7559 / 4096), (1 / 2048), (1 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 4096) globalCoverNode01821 globalCoverNode01824

theorem globalCoverNode01826 : (⟨(-7559 / 4096), (-3779 / 2048), (1 / 2048), (3 / 4096)⟩ : Rectangle).Covered :=
  globalBox0917 globalRepelling0473

theorem globalCoverNode01827 : (⟨(-7559 / 4096), (-3779 / 2048), (3 / 4096), (1 / 1024)⟩ : Rectangle).Covered :=
  globalBox0918 globalRepelling0474

theorem globalCoverNode01828 : (⟨(-7559 / 4096), (-3779 / 2048), (1 / 2048), (1 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 4096) globalCoverNode01826 globalCoverNode01827

theorem globalCoverNode01829 : (⟨(-945 / 512), (-3779 / 2048), (1 / 2048), (1 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-7559 / 4096) globalCoverNode01825 globalCoverNode01828

theorem globalCoverNode01830 : (⟨(-945 / 512), (-3779 / 2048), 0, (1 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 2048) globalCoverNode01820 globalCoverNode01829

theorem globalCoverNode01831 : (⟨(-3779 / 2048), (-1889 / 1024), 0, (1 / 2048)⟩ : Rectangle).Covered :=
  globalBox0919 globalRepelling0475

theorem globalCoverNode01832 : (⟨(-3779 / 2048), (-1889 / 1024), (1 / 2048), (1 / 1024)⟩ : Rectangle).Covered :=
  globalBox0920 globalRepelling0476

theorem globalCoverNode01833 : (⟨(-3779 / 2048), (-1889 / 1024), 0, (1 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 2048) globalCoverNode01831 globalCoverNode01832

theorem globalCoverNode01834 : (⟨(-945 / 512), (-1889 / 1024), 0, (1 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-3779 / 2048) globalCoverNode01830 globalCoverNode01833

theorem globalCoverNode01835 : (⟨(-945 / 512), (-7559 / 4096), (1 / 1024), (5 / 4096)⟩ : Rectangle).Covered :=
  globalBox0921 globalEscape0407

theorem globalCoverNode01836 : (⟨(-945 / 512), (-7559 / 4096), (5 / 4096), (3 / 2048)⟩ : Rectangle).Covered :=
  globalBox0922 globalEscape0408

theorem globalCoverNode01837 : (⟨(-945 / 512), (-7559 / 4096), (1 / 1024), (3 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (5 / 4096) globalCoverNode01835 globalCoverNode01836

theorem globalCoverNode01838 : (⟨(-7559 / 4096), (-3779 / 2048), (1 / 1024), (5 / 4096)⟩ : Rectangle).Covered :=
  globalBox0923 globalEscape0409

theorem globalCoverNode01839 : (⟨(-7559 / 4096), (-3779 / 2048), (5 / 4096), (3 / 2048)⟩ : Rectangle).Covered :=
  globalBox0924 globalEscape0410

theorem globalCoverNode01840 : (⟨(-7559 / 4096), (-3779 / 2048), (1 / 1024), (3 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (5 / 4096) globalCoverNode01838 globalCoverNode01839

theorem globalCoverNode01841 : (⟨(-945 / 512), (-3779 / 2048), (1 / 1024), (3 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-7559 / 4096) globalCoverNode01837 globalCoverNode01840

theorem globalCoverNode01842 : (⟨(-945 / 512), (-7559 / 4096), (3 / 2048), (1 / 512)⟩ : Rectangle).Covered :=
  globalBox0925 globalEscape0411

theorem globalCoverNode01843 : (⟨(-7559 / 4096), (-3779 / 2048), (3 / 2048), (1 / 512)⟩ : Rectangle).Covered :=
  globalBox0926 globalEscape0412

theorem globalCoverNode01844 : (⟨(-945 / 512), (-3779 / 2048), (3 / 2048), (1 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-7559 / 4096) globalCoverNode01842 globalCoverNode01843

theorem globalCoverNode01845 : (⟨(-945 / 512), (-3779 / 2048), (1 / 1024), (1 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 2048) globalCoverNode01841 globalCoverNode01844

theorem globalCoverNode01846 : (⟨(-3779 / 2048), (-1889 / 1024), (1 / 1024), (3 / 2048)⟩ : Rectangle).Covered :=
  globalBox0927 globalRepelling0477

theorem globalCoverNode01847 : (⟨(-3779 / 2048), (-7557 / 4096), (3 / 2048), (1 / 512)⟩ : Rectangle).Covered :=
  globalBox0928 globalEscape0413

theorem globalCoverNode01848 : (⟨(-7557 / 4096), (-1889 / 1024), (3 / 2048), (1 / 512)⟩ : Rectangle).Covered :=
  globalBox0929 globalEscape0414

theorem globalCoverNode01849 : (⟨(-3779 / 2048), (-1889 / 1024), (3 / 2048), (1 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-7557 / 4096) globalCoverNode01847 globalCoverNode01848

theorem globalCoverNode01850 : (⟨(-3779 / 2048), (-1889 / 1024), (1 / 1024), (1 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 2048) globalCoverNode01846 globalCoverNode01849

theorem globalCoverNode01851 : (⟨(-945 / 512), (-1889 / 1024), (1 / 1024), (1 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-3779 / 2048) globalCoverNode01845 globalCoverNode01850

theorem globalCoverNode01852 : (⟨(-945 / 512), (-1889 / 1024), 0, (1 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 1024) globalCoverNode01834 globalCoverNode01851

theorem globalCoverNode01853 : (⟨(-1889 / 1024), (-59 / 32), 0, (1 / 1024)⟩ : Rectangle).Covered :=
  globalBox0930 globalRepelling0478

theorem globalCoverNode01854 : (⟨(-1889 / 1024), (-3777 / 2048), (1 / 1024), (3 / 2048)⟩ : Rectangle).Covered :=
  globalBox0931 globalRepelling0479

theorem globalCoverNode01855 : (⟨(-1889 / 1024), (-3777 / 2048), (3 / 2048), (1 / 512)⟩ : Rectangle).Covered :=
  globalBox0932 globalRepelling0480

theorem globalCoverNode01856 : (⟨(-1889 / 1024), (-3777 / 2048), (1 / 1024), (1 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 2048) globalCoverNode01854 globalCoverNode01855

theorem globalCoverNode01857 : (⟨(-3777 / 2048), (-59 / 32), (1 / 1024), (3 / 2048)⟩ : Rectangle).Covered :=
  globalBox0933 globalRepelling0481

theorem globalCoverNode01858 : (⟨(-3777 / 2048), (-59 / 32), (3 / 2048), (1 / 512)⟩ : Rectangle).Covered :=
  globalBox0934 globalRepelling0482

theorem globalCoverNode01859 : (⟨(-3777 / 2048), (-59 / 32), (1 / 1024), (1 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 2048) globalCoverNode01857 globalCoverNode01858

theorem globalCoverNode01860 : (⟨(-1889 / 1024), (-59 / 32), (1 / 1024), (1 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-3777 / 2048) globalCoverNode01856 globalCoverNode01859

theorem globalCoverNode01861 : (⟨(-1889 / 1024), (-59 / 32), 0, (1 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 1024) globalCoverNode01853 globalCoverNode01860

theorem globalCoverNode01862 : (⟨(-945 / 512), (-59 / 32), 0, (1 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1889 / 1024) globalCoverNode01852 globalCoverNode01861

theorem globalCoverNode01863 : (⟨(-945 / 512), (-3779 / 2048), (1 / 512), (5 / 2048)⟩ : Rectangle).Covered :=
  globalBox0935 globalEscape0415

theorem globalCoverNode01864 : (⟨(-945 / 512), (-3779 / 2048), (5 / 2048), (3 / 1024)⟩ : Rectangle).Covered :=
  globalBox0936 globalEscape0416

theorem globalCoverNode01865 : (⟨(-945 / 512), (-3779 / 2048), (1 / 512), (3 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (5 / 2048) globalCoverNode01863 globalCoverNode01864

theorem globalCoverNode01866 : (⟨(-3779 / 2048), (-1889 / 1024), (1 / 512), (5 / 2048)⟩ : Rectangle).Covered :=
  globalBox0937 globalEscape0417

theorem globalCoverNode01867 : (⟨(-3779 / 2048), (-1889 / 1024), (5 / 2048), (3 / 1024)⟩ : Rectangle).Covered :=
  globalBox0938 globalEscape0418

theorem globalCoverNode01868 : (⟨(-3779 / 2048), (-1889 / 1024), (1 / 512), (3 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (5 / 2048) globalCoverNode01866 globalCoverNode01867

theorem globalCoverNode01869 : (⟨(-945 / 512), (-1889 / 1024), (1 / 512), (3 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-3779 / 2048) globalCoverNode01865 globalCoverNode01868

theorem globalCoverNode01870 : (⟨(-945 / 512), (-3779 / 2048), (3 / 1024), (1 / 256)⟩ : Rectangle).Covered :=
  globalBox0939 globalEscape0419

theorem globalCoverNode01871 : (⟨(-3779 / 2048), (-1889 / 1024), (3 / 1024), (1 / 256)⟩ : Rectangle).Covered :=
  globalBox0940 globalEscape0420

theorem globalCoverNode01872 : (⟨(-945 / 512), (-1889 / 1024), (3 / 1024), (1 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-3779 / 2048) globalCoverNode01870 globalCoverNode01871

theorem globalCoverNode01873 : (⟨(-945 / 512), (-1889 / 1024), (1 / 512), (1 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 1024) globalCoverNode01869 globalCoverNode01872

theorem globalCoverNode01874 : (⟨(-1889 / 1024), (-3777 / 2048), (1 / 512), (5 / 2048)⟩ : Rectangle).Covered :=
  globalBox0941 globalEscape0421

theorem globalCoverNode01875 : (⟨(-1889 / 1024), (-3777 / 2048), (5 / 2048), (3 / 1024)⟩ : Rectangle).Covered :=
  globalBox0942 globalEscape0422

theorem globalCoverNode01876 : (⟨(-1889 / 1024), (-3777 / 2048), (1 / 512), (3 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (5 / 2048) globalCoverNode01874 globalCoverNode01875

theorem globalCoverNode01877 : (⟨(-3777 / 2048), (-59 / 32), (1 / 512), (5 / 2048)⟩ : Rectangle).Covered :=
  globalBox0943 globalEscape0423

theorem globalCoverNode01878 : (⟨(-3777 / 2048), (-59 / 32), (5 / 2048), (3 / 1024)⟩ : Rectangle).Covered :=
  globalBox0944 globalEscape0424

theorem globalCoverNode01879 : (⟨(-3777 / 2048), (-59 / 32), (1 / 512), (3 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (5 / 2048) globalCoverNode01877 globalCoverNode01878

theorem globalCoverNode01880 : (⟨(-1889 / 1024), (-59 / 32), (1 / 512), (3 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-3777 / 2048) globalCoverNode01876 globalCoverNode01879

theorem globalCoverNode01881 : (⟨(-1889 / 1024), (-3777 / 2048), (3 / 1024), (1 / 256)⟩ : Rectangle).Covered :=
  globalBox0945 globalEscape0425

theorem globalCoverNode01882 : (⟨(-3777 / 2048), (-59 / 32), (3 / 1024), (1 / 256)⟩ : Rectangle).Covered :=
  globalBox0946 globalEscape0426

theorem globalCoverNode01883 : (⟨(-1889 / 1024), (-59 / 32), (3 / 1024), (1 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-3777 / 2048) globalCoverNode01881 globalCoverNode01882

theorem globalCoverNode01884 : (⟨(-1889 / 1024), (-59 / 32), (1 / 512), (1 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 1024) globalCoverNode01880 globalCoverNode01883

theorem globalCoverNode01885 : (⟨(-945 / 512), (-59 / 32), (1 / 512), (1 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1889 / 1024) globalCoverNode01873 globalCoverNode01884

theorem globalCoverNode01886 : (⟨(-945 / 512), (-59 / 32), 0, (1 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 512) globalCoverNode01862 globalCoverNode01885

theorem globalCoverNode01887 : (⟨(-473 / 256), (-59 / 32), 0, (1 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-945 / 512) globalCoverNode01813 globalCoverNode01886

theorem globalCoverNode01888 : (⟨(-473 / 256), (-1891 / 1024), (1 / 256), (5 / 1024)⟩ : Rectangle).Covered :=
  globalBox0947 globalEscape0427

theorem globalCoverNode01889 : (⟨(-473 / 256), (-1891 / 1024), (5 / 1024), (3 / 512)⟩ : Rectangle).Covered :=
  globalBox0948 globalEscape0428

theorem globalCoverNode01890 : (⟨(-473 / 256), (-1891 / 1024), (1 / 256), (3 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (5 / 1024) globalCoverNode01888 globalCoverNode01889

theorem globalCoverNode01891 : (⟨(-1891 / 1024), (-945 / 512), (1 / 256), (5 / 1024)⟩ : Rectangle).Covered :=
  globalBox0949 globalEscape0429

theorem globalCoverNode01892 : (⟨(-1891 / 1024), (-945 / 512), (5 / 1024), (3 / 512)⟩ : Rectangle).Covered :=
  globalBox0950 globalEscape0430

theorem globalCoverNode01893 : (⟨(-1891 / 1024), (-945 / 512), (1 / 256), (3 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (5 / 1024) globalCoverNode01891 globalCoverNode01892

theorem globalCoverNode01894 : (⟨(-473 / 256), (-945 / 512), (1 / 256), (3 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1891 / 1024) globalCoverNode01890 globalCoverNode01893

theorem globalCoverNode01895 : (⟨(-473 / 256), (-1891 / 1024), (3 / 512), (1 / 128)⟩ : Rectangle).Covered :=
  globalBox0951 globalEscape0431

theorem globalCoverNode01896 : (⟨(-1891 / 1024), (-945 / 512), (3 / 512), (1 / 128)⟩ : Rectangle).Covered :=
  globalBox0952 globalEscape0432

theorem globalCoverNode01897 : (⟨(-473 / 256), (-945 / 512), (3 / 512), (1 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1891 / 1024) globalCoverNode01895 globalCoverNode01896

theorem globalCoverNode01898 : (⟨(-473 / 256), (-945 / 512), (1 / 256), (1 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 512) globalCoverNode01894 globalCoverNode01897

theorem globalCoverNode01899 : (⟨(-945 / 512), (-1889 / 1024), (1 / 256), (5 / 1024)⟩ : Rectangle).Covered :=
  globalBox0953 globalEscape0433

theorem globalCoverNode01900 : (⟨(-945 / 512), (-1889 / 1024), (5 / 1024), (3 / 512)⟩ : Rectangle).Covered :=
  globalBox0954 globalEscape0434

theorem globalCoverNode01901 : (⟨(-945 / 512), (-1889 / 1024), (1 / 256), (3 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (5 / 1024) globalCoverNode01899 globalCoverNode01900

theorem globalCoverNode01902 : (⟨(-1889 / 1024), (-59 / 32), (1 / 256), (5 / 1024)⟩ : Rectangle).Covered :=
  globalBox0955 globalEscape0435

theorem globalCoverNode01903 : (⟨(-1889 / 1024), (-59 / 32), (5 / 1024), (3 / 512)⟩ : Rectangle).Covered :=
  globalBox0956 globalEscape0436

theorem globalCoverNode01904 : (⟨(-1889 / 1024), (-59 / 32), (1 / 256), (3 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (5 / 1024) globalCoverNode01902 globalCoverNode01903

theorem globalCoverNode01905 : (⟨(-945 / 512), (-59 / 32), (1 / 256), (3 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1889 / 1024) globalCoverNode01901 globalCoverNode01904

theorem globalCoverNode01906 : (⟨(-945 / 512), (-1889 / 1024), (3 / 512), (1 / 128)⟩ : Rectangle).Covered :=
  globalBox0957 globalEscape0437

theorem globalCoverNode01907 : (⟨(-1889 / 1024), (-59 / 32), (3 / 512), (1 / 128)⟩ : Rectangle).Covered :=
  globalBox0958 globalEscape0438

theorem globalCoverNode01908 : (⟨(-945 / 512), (-59 / 32), (3 / 512), (1 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1889 / 1024) globalCoverNode01906 globalCoverNode01907

theorem globalCoverNode01909 : (⟨(-945 / 512), (-59 / 32), (1 / 256), (1 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 512) globalCoverNode01905 globalCoverNode01908

theorem globalCoverNode01910 : (⟨(-473 / 256), (-59 / 32), (1 / 256), (1 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-945 / 512) globalCoverNode01898 globalCoverNode01909

theorem globalCoverNode01911 : (⟨(-473 / 256), (-59 / 32), 0, (1 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 256) globalCoverNode01887 globalCoverNode01910

theorem globalCoverNode01912 : (⟨(-237 / 128), (-59 / 32), 0, (1 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-473 / 256) globalCoverNode01718 globalCoverNode01911

theorem globalCoverNode01913 : (⟨(-237 / 128), (-947 / 512), (1 / 128), (5 / 512)⟩ : Rectangle).Covered :=
  globalBox0959 globalEscape0439

theorem globalCoverNode01914 : (⟨(-237 / 128), (-947 / 512), (5 / 512), (3 / 256)⟩ : Rectangle).Covered :=
  globalBox0960 globalEscape0440

theorem globalCoverNode01915 : (⟨(-237 / 128), (-947 / 512), (1 / 128), (3 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (5 / 512) globalCoverNode01913 globalCoverNode01914

theorem globalCoverNode01916 : (⟨(-947 / 512), (-473 / 256), (1 / 128), (5 / 512)⟩ : Rectangle).Covered :=
  globalBox0961 globalEscape0441

theorem globalCoverNode01917 : (⟨(-947 / 512), (-473 / 256), (5 / 512), (3 / 256)⟩ : Rectangle).Covered :=
  globalBox0962 globalEscape0442

theorem globalCoverNode01918 : (⟨(-947 / 512), (-473 / 256), (1 / 128), (3 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (5 / 512) globalCoverNode01916 globalCoverNode01917

theorem globalCoverNode01919 : (⟨(-237 / 128), (-473 / 256), (1 / 128), (3 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-947 / 512) globalCoverNode01915 globalCoverNode01918

theorem globalCoverNode01920 : (⟨(-237 / 128), (-473 / 256), (3 / 256), (1 / 64)⟩ : Rectangle).Covered :=
  globalBox0963 globalEscape0443

theorem globalCoverNode01921 : (⟨(-237 / 128), (-473 / 256), (1 / 128), (1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 256) globalCoverNode01919 globalCoverNode01920

theorem globalCoverNode01922 : (⟨(-473 / 256), (-945 / 512), (1 / 128), (5 / 512)⟩ : Rectangle).Covered :=
  globalBox0964 globalEscape0444

theorem globalCoverNode01923 : (⟨(-473 / 256), (-945 / 512), (5 / 512), (3 / 256)⟩ : Rectangle).Covered :=
  globalBox0965 globalEscape0445

theorem globalCoverNode01924 : (⟨(-473 / 256), (-945 / 512), (1 / 128), (3 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (5 / 512) globalCoverNode01922 globalCoverNode01923

theorem globalCoverNode01925 : (⟨(-945 / 512), (-59 / 32), (1 / 128), (5 / 512)⟩ : Rectangle).Covered :=
  globalBox0966 globalEscape0446

theorem globalCoverNode01926 : (⟨(-945 / 512), (-59 / 32), (5 / 512), (3 / 256)⟩ : Rectangle).Covered :=
  globalBox0967 globalEscape0447

theorem globalCoverNode01927 : (⟨(-945 / 512), (-59 / 32), (1 / 128), (3 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (5 / 512) globalCoverNode01925 globalCoverNode01926

theorem globalCoverNode01928 : (⟨(-473 / 256), (-59 / 32), (1 / 128), (3 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-945 / 512) globalCoverNode01924 globalCoverNode01927

theorem globalCoverNode01929 : (⟨(-473 / 256), (-945 / 512), (3 / 256), (1 / 64)⟩ : Rectangle).Covered :=
  globalBox0968 globalEscape0448

theorem globalCoverNode01930 : (⟨(-945 / 512), (-59 / 32), (3 / 256), (1 / 64)⟩ : Rectangle).Covered :=
  globalBox0969 globalEscape0449

theorem globalCoverNode01931 : (⟨(-473 / 256), (-59 / 32), (3 / 256), (1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-945 / 512) globalCoverNode01929 globalCoverNode01930

theorem globalCoverNode01932 : (⟨(-473 / 256), (-59 / 32), (1 / 128), (1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 256) globalCoverNode01928 globalCoverNode01931

theorem globalCoverNode01933 : (⟨(-237 / 128), (-59 / 32), (1 / 128), (1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-473 / 256) globalCoverNode01921 globalCoverNode01932

theorem globalCoverNode01934 : (⟨(-237 / 128), (-59 / 32), 0, (1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 128) globalCoverNode01912 globalCoverNode01933

theorem globalCoverNode01935 : (⟨(-119 / 64), (-59 / 32), 0, (1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-237 / 128) globalCoverNode01685 globalCoverNode01934

theorem globalCoverNode01936 : (⟨(-119 / 64), (-475 / 256), (1 / 64), (3 / 128)⟩ : Rectangle).Covered :=
  globalBox0970 globalEscape0450

theorem globalCoverNode01937 : (⟨(-475 / 256), (-237 / 128), (1 / 64), (3 / 128)⟩ : Rectangle).Covered :=
  globalBox0971 globalEscape0451

theorem globalCoverNode01938 : (⟨(-119 / 64), (-237 / 128), (1 / 64), (3 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-475 / 256) globalCoverNode01936 globalCoverNode01937

theorem globalCoverNode01939 : (⟨(-119 / 64), (-237 / 128), (3 / 128), (1 / 32)⟩ : Rectangle).Covered :=
  globalBox0972 globalEscape0452

theorem globalCoverNode01940 : (⟨(-119 / 64), (-237 / 128), (1 / 64), (1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 128) globalCoverNode01938 globalCoverNode01939

theorem globalCoverNode01941 : (⟨(-237 / 128), (-473 / 256), (1 / 64), (3 / 128)⟩ : Rectangle).Covered :=
  globalBox0973 globalEscape0453

theorem globalCoverNode01942 : (⟨(-473 / 256), (-59 / 32), (1 / 64), (3 / 128)⟩ : Rectangle).Covered :=
  globalBox0974 globalEscape0454

theorem globalCoverNode01943 : (⟨(-237 / 128), (-59 / 32), (1 / 64), (3 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-473 / 256) globalCoverNode01941 globalCoverNode01942

theorem globalCoverNode01944 : (⟨(-237 / 128), (-59 / 32), (3 / 128), (1 / 32)⟩ : Rectangle).Covered :=
  globalBox0975 globalEscape0455

theorem globalCoverNode01945 : (⟨(-237 / 128), (-59 / 32), (1 / 64), (1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 128) globalCoverNode01943 globalCoverNode01944

theorem globalCoverNode01946 : (⟨(-119 / 64), (-59 / 32), (1 / 64), (1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-237 / 128) globalCoverNode01940 globalCoverNode01945

theorem globalCoverNode01947 : (⟨(-119 / 64), (-59 / 32), 0, (1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 64) globalCoverNode01935 globalCoverNode01946

theorem globalCoverNode01948 : (⟨(-15 / 8), (-59 / 32), 0, (1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-119 / 64) globalCoverNode01670 globalCoverNode01947

theorem globalCoverNode01949 : (⟨(-15 / 8), (-239 / 128), (1 / 32), (5 / 128)⟩ : Rectangle).Covered :=
  globalBox0976 globalEscape0456

theorem globalCoverNode01950 : (⟨(-15 / 8), (-239 / 128), (5 / 128), (3 / 64)⟩ : Rectangle).Covered :=
  globalBox0977 globalEscape0457

theorem globalCoverNode01951 : (⟨(-15 / 8), (-239 / 128), (1 / 32), (3 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (5 / 128) globalCoverNode01949 globalCoverNode01950

theorem globalCoverNode01952 : (⟨(-239 / 128), (-119 / 64), (1 / 32), (5 / 128)⟩ : Rectangle).Covered :=
  globalBox0978 globalEscape0458

theorem globalCoverNode01953 : (⟨(-239 / 128), (-119 / 64), (5 / 128), (3 / 64)⟩ : Rectangle).Covered :=
  globalBox0979 globalEscape0459

theorem globalCoverNode01954 : (⟨(-239 / 128), (-119 / 64), (1 / 32), (3 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (5 / 128) globalCoverNode01952 globalCoverNode01953

theorem globalCoverNode01955 : (⟨(-15 / 8), (-119 / 64), (1 / 32), (3 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-239 / 128) globalCoverNode01951 globalCoverNode01954

theorem globalCoverNode01956 : (⟨(-15 / 8), (-119 / 64), (3 / 64), (1 / 16)⟩ : Rectangle).Covered :=
  globalBox0980 globalEscape0460

theorem globalCoverNode01957 : (⟨(-15 / 8), (-119 / 64), (1 / 32), (1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 64) globalCoverNode01955 globalCoverNode01956

theorem globalCoverNode01958 : (⟨(-119 / 64), (-237 / 128), (1 / 32), (5 / 128)⟩ : Rectangle).Covered :=
  globalBox0981 globalEscape0461

theorem globalCoverNode01959 : (⟨(-119 / 64), (-237 / 128), (5 / 128), (3 / 64)⟩ : Rectangle).Covered :=
  globalBox0982 globalEscape0462

theorem globalCoverNode01960 : (⟨(-119 / 64), (-237 / 128), (1 / 32), (3 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (5 / 128) globalCoverNode01958 globalCoverNode01959

theorem globalCoverNode01961 : (⟨(-237 / 128), (-59 / 32), (1 / 32), (5 / 128)⟩ : Rectangle).Covered :=
  globalBox0983 globalEscape0463

theorem globalCoverNode01962 : (⟨(-237 / 128), (-59 / 32), (5 / 128), (3 / 64)⟩ : Rectangle).Covered :=
  globalBox0984 globalEscape0464

theorem globalCoverNode01963 : (⟨(-237 / 128), (-59 / 32), (1 / 32), (3 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (5 / 128) globalCoverNode01961 globalCoverNode01962

theorem globalCoverNode01964 : (⟨(-119 / 64), (-59 / 32), (1 / 32), (3 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-237 / 128) globalCoverNode01960 globalCoverNode01963

theorem globalCoverNode01965 : (⟨(-119 / 64), (-59 / 32), (3 / 64), (1 / 16)⟩ : Rectangle).Covered :=
  globalBox0985 globalEscape0465

theorem globalCoverNode01966 : (⟨(-119 / 64), (-59 / 32), (1 / 32), (1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 64) globalCoverNode01964 globalCoverNode01965

theorem globalCoverNode01967 : (⟨(-15 / 8), (-59 / 32), (1 / 32), (1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-119 / 64) globalCoverNode01957 globalCoverNode01966

theorem globalCoverNode01968 : (⟨(-15 / 8), (-59 / 32), 0, (1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 32) globalCoverNode01948 globalCoverNode01967

theorem globalCoverNode01969 : (⟨(-59 / 32), (-1887 / 1024), 0, (1 / 1024)⟩ : Rectangle).Covered :=
  globalBox0986 globalRepelling0483

theorem globalCoverNode01970 : (⟨(-59 / 32), (-1887 / 1024), (1 / 1024), (1 / 512)⟩ : Rectangle).Covered :=
  globalBox0987 globalRepelling0484

theorem globalCoverNode01971 : (⟨(-59 / 32), (-1887 / 1024), 0, (1 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 1024) globalCoverNode01969 globalCoverNode01970

theorem globalCoverNode01972 : (⟨(-1887 / 1024), (-943 / 512), 0, (1 / 1024)⟩ : Rectangle).Covered :=
  globalBox0988 globalRepelling0485

theorem globalCoverNode01973 : (⟨(-1887 / 1024), (-943 / 512), (1 / 1024), (1 / 512)⟩ : Rectangle).Covered :=
  globalBox0989 globalRepelling0486

theorem globalCoverNode01974 : (⟨(-1887 / 1024), (-943 / 512), 0, (1 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 1024) globalCoverNode01972 globalCoverNode01973

theorem globalCoverNode01975 : (⟨(-59 / 32), (-943 / 512), 0, (1 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1887 / 1024) globalCoverNode01971 globalCoverNode01974

theorem globalCoverNode01976 : (⟨(-59 / 32), (-1887 / 1024), (1 / 512), (3 / 1024)⟩ : Rectangle).Covered :=
  globalBox0990 globalRepelling0487

theorem globalCoverNode01977 : (⟨(-59 / 32), (-1887 / 1024), (3 / 1024), (1 / 256)⟩ : Rectangle).Covered :=
  globalBox0991 globalRepelling0488

theorem globalCoverNode01978 : (⟨(-59 / 32), (-1887 / 1024), (1 / 512), (1 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 1024) globalCoverNode01976 globalCoverNode01977

theorem globalCoverNode01979 : (⟨(-1887 / 1024), (-943 / 512), (1 / 512), (3 / 1024)⟩ : Rectangle).Covered :=
  globalBox0992 globalRepelling0489

theorem globalCoverNode01980 : (⟨(-1887 / 1024), (-943 / 512), (3 / 1024), (1 / 256)⟩ : Rectangle).Covered :=
  globalBox0993 globalRepelling0490

theorem globalCoverNode01981 : (⟨(-1887 / 1024), (-943 / 512), (1 / 512), (1 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 1024) globalCoverNode01979 globalCoverNode01980

theorem globalCoverNode01982 : (⟨(-59 / 32), (-943 / 512), (1 / 512), (1 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1887 / 1024) globalCoverNode01978 globalCoverNode01981

theorem globalCoverNode01983 : (⟨(-59 / 32), (-943 / 512), 0, (1 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 512) globalCoverNode01975 globalCoverNode01982

theorem globalCoverNode01984 : (⟨(-943 / 512), (-471 / 256), 0, (1 / 512)⟩ : Rectangle).Covered :=
  globalBox0994 globalRepelling0491

theorem globalCoverNode01985 : (⟨(-943 / 512), (-471 / 256), (1 / 512), (1 / 256)⟩ : Rectangle).Covered :=
  globalBox0995 globalRepelling0492

theorem globalCoverNode01986 : (⟨(-943 / 512), (-471 / 256), 0, (1 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 512) globalCoverNode01984 globalCoverNode01985

theorem globalCoverNode01987 : (⟨(-59 / 32), (-471 / 256), 0, (1 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-943 / 512) globalCoverNode01983 globalCoverNode01986

theorem globalCoverNode01988 : (⟨(-59 / 32), (-1887 / 1024), (1 / 256), (5 / 1024)⟩ : Rectangle).Covered :=
  globalBox0996 globalEscape0466

theorem globalCoverNode01989 : (⟨(-59 / 32), (-1887 / 1024), (5 / 1024), (3 / 512)⟩ : Rectangle).Covered :=
  globalBox0997 globalEscape0467

theorem globalCoverNode01990 : (⟨(-59 / 32), (-1887 / 1024), (1 / 256), (3 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (5 / 1024) globalCoverNode01988 globalCoverNode01989

theorem globalCoverNode01991 : (⟨(-1887 / 1024), (-943 / 512), (1 / 256), (5 / 1024)⟩ : Rectangle).Covered :=
  globalBox0998 globalEscape0468

theorem globalCoverNode01992 : (⟨(-1887 / 1024), (-943 / 512), (5 / 1024), (3 / 512)⟩ : Rectangle).Covered :=
  globalBox0999 globalEscape0469

theorem globalCoverNode01993 : (⟨(-1887 / 1024), (-943 / 512), (1 / 256), (3 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (5 / 1024) globalCoverNode01991 globalCoverNode01992

theorem globalCoverNode01994 : (⟨(-59 / 32), (-943 / 512), (1 / 256), (3 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1887 / 1024) globalCoverNode01990 globalCoverNode01993

theorem globalCoverNode01995 : (⟨(-59 / 32), (-1887 / 1024), (3 / 512), (1 / 128)⟩ : Rectangle).Covered :=
  globalBox1000 globalEscape0470

theorem globalCoverNode01996 : (⟨(-1887 / 1024), (-943 / 512), (3 / 512), (1 / 128)⟩ : Rectangle).Covered :=
  globalBox1001 globalEscape0471

theorem globalCoverNode01997 : (⟨(-59 / 32), (-943 / 512), (3 / 512), (1 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1887 / 1024) globalCoverNode01995 globalCoverNode01996

theorem globalCoverNode01998 : (⟨(-59 / 32), (-943 / 512), (1 / 256), (1 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 512) globalCoverNode01994 globalCoverNode01997

theorem globalCoverNode01999 : (⟨(-943 / 512), (-471 / 256), (1 / 256), (3 / 512)⟩ : Rectangle).Covered :=
  globalBox1002 globalRepelling0493

theorem globalCoverNode02000 : (⟨(-943 / 512), (-471 / 256), (3 / 512), (1 / 128)⟩ : Rectangle).Covered :=
  globalBox1003 globalRepelling0494

theorem globalCoverNode02001 : (⟨(-943 / 512), (-471 / 256), (1 / 256), (1 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 512) globalCoverNode01999 globalCoverNode02000

theorem globalCoverNode02002 : (⟨(-59 / 32), (-471 / 256), (1 / 256), (1 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-943 / 512) globalCoverNode01998 globalCoverNode02001

theorem globalCoverNode02003 : (⟨(-59 / 32), (-471 / 256), 0, (1 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 256) globalCoverNode01987 globalCoverNode02002

theorem globalCoverNode02004 : (⟨(-471 / 256), (-235 / 128), 0, (1 / 256)⟩ : Rectangle).Covered :=
  globalBox1004 globalRepelling0495

theorem globalCoverNode02005 : (⟨(-471 / 256), (-941 / 512), (1 / 256), (3 / 512)⟩ : Rectangle).Covered :=
  globalBox1005 globalRepelling0496

theorem globalCoverNode02006 : (⟨(-471 / 256), (-941 / 512), (3 / 512), (1 / 128)⟩ : Rectangle).Covered :=
  globalBox1006 globalEscape0472

theorem globalCoverNode02007 : (⟨(-471 / 256), (-941 / 512), (1 / 256), (1 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 512) globalCoverNode02005 globalCoverNode02006

theorem globalCoverNode02008 : (⟨(-941 / 512), (-235 / 128), (1 / 256), (3 / 512)⟩ : Rectangle).Covered :=
  globalBox1007 globalRepelling0497

theorem globalCoverNode02009 : (⟨(-941 / 512), (-235 / 128), (3 / 512), (1 / 128)⟩ : Rectangle).Covered :=
  globalBox1008 globalEscape0473

theorem globalCoverNode02010 : (⟨(-941 / 512), (-235 / 128), (1 / 256), (1 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 512) globalCoverNode02008 globalCoverNode02009

theorem globalCoverNode02011 : (⟨(-471 / 256), (-235 / 128), (1 / 256), (1 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-941 / 512) globalCoverNode02007 globalCoverNode02010

theorem globalCoverNode02012 : (⟨(-471 / 256), (-235 / 128), 0, (1 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 256) globalCoverNode02004 globalCoverNode02011

theorem globalCoverNode02013 : (⟨(-59 / 32), (-235 / 128), 0, (1 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-471 / 256) globalCoverNode02003 globalCoverNode02012

theorem globalCoverNode02014 : (⟨(-59 / 32), (-943 / 512), (1 / 128), (5 / 512)⟩ : Rectangle).Covered :=
  globalBox1009 globalEscape0474

theorem globalCoverNode02015 : (⟨(-59 / 32), (-943 / 512), (5 / 512), (3 / 256)⟩ : Rectangle).Covered :=
  globalBox1010 globalEscape0475

theorem globalCoverNode02016 : (⟨(-59 / 32), (-943 / 512), (1 / 128), (3 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (5 / 512) globalCoverNode02014 globalCoverNode02015

theorem globalCoverNode02017 : (⟨(-943 / 512), (-471 / 256), (1 / 128), (5 / 512)⟩ : Rectangle).Covered :=
  globalBox1011 globalEscape0476

theorem globalCoverNode02018 : (⟨(-943 / 512), (-471 / 256), (5 / 512), (3 / 256)⟩ : Rectangle).Covered :=
  globalBox1012 globalEscape0477

theorem globalCoverNode02019 : (⟨(-943 / 512), (-471 / 256), (1 / 128), (3 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (5 / 512) globalCoverNode02017 globalCoverNode02018

theorem globalCoverNode02020 : (⟨(-59 / 32), (-471 / 256), (1 / 128), (3 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-943 / 512) globalCoverNode02016 globalCoverNode02019

theorem globalCoverNode02021 : (⟨(-59 / 32), (-943 / 512), (3 / 256), (1 / 64)⟩ : Rectangle).Covered :=
  globalBox1013 globalEscape0478

theorem globalCoverNode02022 : (⟨(-943 / 512), (-471 / 256), (3 / 256), (1 / 64)⟩ : Rectangle).Covered :=
  globalBox1014 globalEscape0479

theorem globalCoverNode02023 : (⟨(-59 / 32), (-471 / 256), (3 / 256), (1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-943 / 512) globalCoverNode02021 globalCoverNode02022

theorem globalCoverNode02024 : (⟨(-59 / 32), (-471 / 256), (1 / 128), (1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 256) globalCoverNode02020 globalCoverNode02023

theorem globalCoverNode02025 : (⟨(-471 / 256), (-941 / 512), (1 / 128), (5 / 512)⟩ : Rectangle).Covered :=
  globalBox1015 globalEscape0480

theorem globalCoverNode02026 : (⟨(-471 / 256), (-941 / 512), (5 / 512), (3 / 256)⟩ : Rectangle).Covered :=
  globalBox1016 globalEscape0481

theorem globalCoverNode02027 : (⟨(-471 / 256), (-941 / 512), (1 / 128), (3 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (5 / 512) globalCoverNode02025 globalCoverNode02026

theorem globalCoverNode02028 : (⟨(-941 / 512), (-235 / 128), (1 / 128), (5 / 512)⟩ : Rectangle).Covered :=
  globalBox1017 globalEscape0482

theorem globalCoverNode02029 : (⟨(-941 / 512), (-235 / 128), (5 / 512), (3 / 256)⟩ : Rectangle).Covered :=
  globalBox1018 globalEscape0483

theorem globalCoverNode02030 : (⟨(-941 / 512), (-235 / 128), (1 / 128), (3 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (5 / 512) globalCoverNode02028 globalCoverNode02029

theorem globalCoverNode02031 : (⟨(-471 / 256), (-235 / 128), (1 / 128), (3 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-941 / 512) globalCoverNode02027 globalCoverNode02030

theorem globalCoverNode02032 : (⟨(-471 / 256), (-941 / 512), (3 / 256), (1 / 64)⟩ : Rectangle).Covered :=
  globalBox1019 globalEscape0484

theorem globalCoverNode02033 : (⟨(-941 / 512), (-235 / 128), (3 / 256), (1 / 64)⟩ : Rectangle).Covered :=
  globalBox1020 globalEscape0485

theorem globalCoverNode02034 : (⟨(-471 / 256), (-235 / 128), (3 / 256), (1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-941 / 512) globalCoverNode02032 globalCoverNode02033

theorem globalCoverNode02035 : (⟨(-471 / 256), (-235 / 128), (1 / 128), (1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 256) globalCoverNode02031 globalCoverNode02034

theorem globalCoverNode02036 : (⟨(-59 / 32), (-235 / 128), (1 / 128), (1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-471 / 256) globalCoverNode02024 globalCoverNode02035

theorem globalCoverNode02037 : (⟨(-59 / 32), (-235 / 128), 0, (1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 128) globalCoverNode02013 globalCoverNode02036

theorem globalCoverNode02038 : (⟨(-235 / 128), (-469 / 256), 0, (1 / 256)⟩ : Rectangle).Covered :=
  globalBox1021 globalRepelling0498

theorem globalCoverNode02039 : (⟨(-235 / 128), (-469 / 256), (1 / 256), (1 / 128)⟩ : Rectangle).Covered :=
  globalBox1022 globalRepelling0499

theorem globalCoverNode02040 : (⟨(-235 / 128), (-469 / 256), 0, (1 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 256) globalCoverNode02038 globalCoverNode02039

theorem globalCoverNode02041 : (⟨(-469 / 256), (-117 / 64), 0, (1 / 256)⟩ : Rectangle).Covered :=
  globalBox1023 globalRepelling0500

theorem globalCoverNode02042 : (⟨(-469 / 256), (-117 / 64), (1 / 256), (1 / 128)⟩ : Rectangle).Covered :=
  globalBox1024 globalRepelling0501

theorem globalCoverNode02043 : (⟨(-469 / 256), (-117 / 64), 0, (1 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 256) globalCoverNode02041 globalCoverNode02042

theorem globalCoverNode02044 : (⟨(-235 / 128), (-117 / 64), 0, (1 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-469 / 256) globalCoverNode02040 globalCoverNode02043

theorem globalCoverNode02045 : (⟨(-235 / 128), (-469 / 256), (1 / 128), (3 / 256)⟩ : Rectangle).Covered :=
  globalBox1025 globalRepelling0502

theorem globalCoverNode02046 : (⟨(-235 / 128), (-469 / 256), (3 / 256), (1 / 64)⟩ : Rectangle).Covered :=
  globalBox1026 globalRepelling0503

theorem globalCoverNode02047 : (⟨(-235 / 128), (-469 / 256), (1 / 128), (1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 256) globalCoverNode02045 globalCoverNode02046

end Submission.Obl.characteristic_ray_cover_second_quadrant.GlobalParameterCover
