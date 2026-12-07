import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_first_quadrant_high.RegionCoverGlue013

namespace Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalParameterCover

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalCoverNode09737 : (⟨(1835 / 2048), (3671 / 4096), (383 / 256), (3065 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (6129 / 4096) globalCoverNode09735 globalCoverNode09736

theorem globalCoverNode09738 : (⟨(3671 / 4096), (459 / 512), (383 / 256), (6129 / 4096)⟩ : Rectangle).Covered :=
  globalBox4878 globalEscape2464

theorem globalCoverNode09739 : (⟨(3671 / 4096), (459 / 512), (6129 / 4096), (3065 / 2048)⟩ : Rectangle).Covered :=
  globalBox4879 globalEscape2465

theorem globalCoverNode09740 : (⟨(3671 / 4096), (459 / 512), (383 / 256), (3065 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (6129 / 4096) globalCoverNode09738 globalCoverNode09739

theorem globalCoverNode09741 : (⟨(1835 / 2048), (459 / 512), (383 / 256), (3065 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (3671 / 4096) globalCoverNode09737 globalCoverNode09740

theorem globalCoverNode09742 : (⟨(1835 / 2048), (3671 / 4096), (3065 / 2048), (6131 / 4096)⟩ : Rectangle).Covered :=
  globalBox4880 globalEscape2466

theorem globalCoverNode09743 : (⟨(1835 / 2048), (3671 / 4096), (6131 / 4096), (1533 / 1024)⟩ : Rectangle).Covered :=
  globalBox4881 globalRepelling2268

theorem globalCoverNode09744 : (⟨(1835 / 2048), (3671 / 4096), (3065 / 2048), (1533 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (6131 / 4096) globalCoverNode09742 globalCoverNode09743

theorem globalCoverNode09745 : (⟨(3671 / 4096), (459 / 512), (3065 / 2048), (6131 / 4096)⟩ : Rectangle).Covered :=
  globalBox4882 globalEscape2467

theorem globalCoverNode09746 : (⟨(3671 / 4096), (459 / 512), (6131 / 4096), (1533 / 1024)⟩ : Rectangle).Covered :=
  globalBox4883 globalRepelling2269

theorem globalCoverNode09747 : (⟨(3671 / 4096), (459 / 512), (3065 / 2048), (1533 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (6131 / 4096) globalCoverNode09745 globalCoverNode09746

theorem globalCoverNode09748 : (⟨(1835 / 2048), (459 / 512), (3065 / 2048), (1533 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (3671 / 4096) globalCoverNode09744 globalCoverNode09747

theorem globalCoverNode09749 : (⟨(1835 / 2048), (459 / 512), (383 / 256), (1533 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3065 / 2048) globalCoverNode09741 globalCoverNode09748

theorem globalCoverNode09750 : (⟨(917 / 1024), (459 / 512), (383 / 256), (1533 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1835 / 2048) globalCoverNode09734 globalCoverNode09749

theorem globalCoverNode09751 : (⟨(917 / 1024), (1835 / 2048), (1533 / 1024), (3067 / 2048)⟩ : Rectangle).Covered :=
  globalBox4884 globalRepelling2270

theorem globalCoverNode09752 : (⟨(917 / 1024), (1835 / 2048), (3067 / 2048), (767 / 512)⟩ : Rectangle).Covered :=
  globalBox4885 globalRepelling2271

theorem globalCoverNode09753 : (⟨(917 / 1024), (1835 / 2048), (1533 / 1024), (767 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3067 / 2048) globalCoverNode09751 globalCoverNode09752

theorem globalCoverNode09754 : (⟨(1835 / 2048), (459 / 512), (1533 / 1024), (3067 / 2048)⟩ : Rectangle).Covered :=
  globalBox4886 globalRepelling2272

theorem globalCoverNode09755 : (⟨(1835 / 2048), (459 / 512), (3067 / 2048), (767 / 512)⟩ : Rectangle).Covered :=
  globalBox4887 globalRepelling2273

theorem globalCoverNode09756 : (⟨(1835 / 2048), (459 / 512), (1533 / 1024), (767 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3067 / 2048) globalCoverNode09754 globalCoverNode09755

theorem globalCoverNode09757 : (⟨(917 / 1024), (459 / 512), (1533 / 1024), (767 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1835 / 2048) globalCoverNode09753 globalCoverNode09756

theorem globalCoverNode09758 : (⟨(917 / 1024), (459 / 512), (383 / 256), (767 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1533 / 1024) globalCoverNode09750 globalCoverNode09757

theorem globalCoverNode09759 : (⟨(229 / 256), (459 / 512), (383 / 256), (767 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (917 / 1024) globalCoverNode09731 globalCoverNode09758

theorem globalCoverNode09760 : (⟨(229 / 256), (917 / 1024), (767 / 512), (1535 / 1024)⟩ : Rectangle).Covered :=
  globalBox4888 globalRepelling2274

theorem globalCoverNode09761 : (⟨(229 / 256), (917 / 1024), (1535 / 1024), (3 / 2)⟩ : Rectangle).Covered :=
  globalBox4889 globalRepelling2275

theorem globalCoverNode09762 : (⟨(229 / 256), (917 / 1024), (767 / 512), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1535 / 1024) globalCoverNode09760 globalCoverNode09761

theorem globalCoverNode09763 : (⟨(917 / 1024), (459 / 512), (767 / 512), (1535 / 1024)⟩ : Rectangle).Covered :=
  globalBox4890 globalRepelling2276

theorem globalCoverNode09764 : (⟨(917 / 1024), (459 / 512), (1535 / 1024), (3 / 2)⟩ : Rectangle).Covered :=
  globalBox4891 globalRepelling2277

theorem globalCoverNode09765 : (⟨(917 / 1024), (459 / 512), (767 / 512), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1535 / 1024) globalCoverNode09763 globalCoverNode09764

theorem globalCoverNode09766 : (⟨(229 / 256), (459 / 512), (767 / 512), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (917 / 1024) globalCoverNode09762 globalCoverNode09765

theorem globalCoverNode09767 : (⟨(229 / 256), (459 / 512), (383 / 256), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (767 / 512) globalCoverNode09759 globalCoverNode09766

theorem globalCoverNode09768 : (⟨(459 / 512), (3673 / 4096), (383 / 256), (6129 / 4096)⟩ : Rectangle).Covered :=
  globalBox4892 globalEscape2468

theorem globalCoverNode09769 : (⟨(459 / 512), (3673 / 4096), (6129 / 4096), (3065 / 2048)⟩ : Rectangle).Covered :=
  globalBox4893 globalEscape2469

theorem globalCoverNode09770 : (⟨(459 / 512), (3673 / 4096), (383 / 256), (3065 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (6129 / 4096) globalCoverNode09768 globalCoverNode09769

theorem globalCoverNode09771 : (⟨(3673 / 4096), (1837 / 2048), (383 / 256), (6129 / 4096)⟩ : Rectangle).Covered :=
  globalBox4894 globalEscape2470

theorem globalCoverNode09772 : (⟨(3673 / 4096), (1837 / 2048), (6129 / 4096), (3065 / 2048)⟩ : Rectangle).Covered :=
  globalBox4895 globalEscape2471

theorem globalCoverNode09773 : (⟨(3673 / 4096), (1837 / 2048), (383 / 256), (3065 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (6129 / 4096) globalCoverNode09771 globalCoverNode09772

theorem globalCoverNode09774 : (⟨(459 / 512), (1837 / 2048), (383 / 256), (3065 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (3673 / 4096) globalCoverNode09770 globalCoverNode09773

theorem globalCoverNode09775 : (⟨(459 / 512), (3673 / 4096), (3065 / 2048), (6131 / 4096)⟩ : Rectangle).Covered :=
  globalBox4896 globalEscape2472

theorem globalCoverNode09776 : (⟨(459 / 512), (3673 / 4096), (6131 / 4096), (1533 / 1024)⟩ : Rectangle).Covered :=
  globalBox4897 globalEscape2473

theorem globalCoverNode09777 : (⟨(459 / 512), (3673 / 4096), (3065 / 2048), (1533 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (6131 / 4096) globalCoverNode09775 globalCoverNode09776

theorem globalCoverNode09778 : (⟨(3673 / 4096), (1837 / 2048), (3065 / 2048), (6131 / 4096)⟩ : Rectangle).Covered :=
  globalBox4898 globalEscape2474

theorem globalCoverNode09779 : (⟨(3673 / 4096), (1837 / 2048), (6131 / 4096), (1533 / 1024)⟩ : Rectangle).Covered :=
  globalBox4899 globalEscape2475

theorem globalCoverNode09780 : (⟨(3673 / 4096), (1837 / 2048), (3065 / 2048), (1533 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (6131 / 4096) globalCoverNode09778 globalCoverNode09779

theorem globalCoverNode09781 : (⟨(459 / 512), (1837 / 2048), (3065 / 2048), (1533 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (3673 / 4096) globalCoverNode09777 globalCoverNode09780

theorem globalCoverNode09782 : (⟨(459 / 512), (1837 / 2048), (383 / 256), (1533 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3065 / 2048) globalCoverNode09774 globalCoverNode09781

theorem globalCoverNode09783 : (⟨(1837 / 2048), (3675 / 4096), (383 / 256), (6129 / 4096)⟩ : Rectangle).Covered :=
  globalBox4900 globalEscape2476

theorem globalCoverNode09784 : (⟨(1837 / 2048), (3675 / 4096), (6129 / 4096), (3065 / 2048)⟩ : Rectangle).Covered :=
  globalBox4901 globalEscape2477

theorem globalCoverNode09785 : (⟨(1837 / 2048), (3675 / 4096), (383 / 256), (3065 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (6129 / 4096) globalCoverNode09783 globalCoverNode09784

theorem globalCoverNode09786 : (⟨(3675 / 4096), (919 / 1024), (383 / 256), (6129 / 4096)⟩ : Rectangle).Covered :=
  globalBox4902 globalEscape2478

theorem globalCoverNode09787 : (⟨(3675 / 4096), (919 / 1024), (6129 / 4096), (3065 / 2048)⟩ : Rectangle).Covered :=
  globalBox4903 globalEscape2479

theorem globalCoverNode09788 : (⟨(3675 / 4096), (919 / 1024), (383 / 256), (3065 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (6129 / 4096) globalCoverNode09786 globalCoverNode09787

theorem globalCoverNode09789 : (⟨(1837 / 2048), (919 / 1024), (383 / 256), (3065 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (3675 / 4096) globalCoverNode09785 globalCoverNode09788

theorem globalCoverNode09790 : (⟨(1837 / 2048), (3675 / 4096), (3065 / 2048), (6131 / 4096)⟩ : Rectangle).Covered :=
  globalBox4904 globalEscape2480

theorem globalCoverNode09791 : (⟨(1837 / 2048), (3675 / 4096), (6131 / 4096), (1533 / 1024)⟩ : Rectangle).Covered :=
  globalBox4905 globalEscape2481

theorem globalCoverNode09792 : (⟨(1837 / 2048), (3675 / 4096), (3065 / 2048), (1533 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (6131 / 4096) globalCoverNode09790 globalCoverNode09791

theorem globalCoverNode09793 : (⟨(3675 / 4096), (919 / 1024), (3065 / 2048), (6131 / 4096)⟩ : Rectangle).Covered :=
  globalBox4906 globalEscape2482

theorem globalCoverNode09794 : (⟨(3675 / 4096), (919 / 1024), (6131 / 4096), (1533 / 1024)⟩ : Rectangle).Covered :=
  globalBox4907 globalEscape2483

theorem globalCoverNode09795 : (⟨(3675 / 4096), (919 / 1024), (3065 / 2048), (1533 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (6131 / 4096) globalCoverNode09793 globalCoverNode09794

theorem globalCoverNode09796 : (⟨(1837 / 2048), (919 / 1024), (3065 / 2048), (1533 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (3675 / 4096) globalCoverNode09792 globalCoverNode09795

theorem globalCoverNode09797 : (⟨(1837 / 2048), (919 / 1024), (383 / 256), (1533 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3065 / 2048) globalCoverNode09789 globalCoverNode09796

theorem globalCoverNode09798 : (⟨(459 / 512), (919 / 1024), (383 / 256), (1533 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1837 / 2048) globalCoverNode09782 globalCoverNode09797

theorem globalCoverNode09799 : (⟨(459 / 512), (7345 / 8192), (1533 / 1024), (6133 / 4096)⟩ : Rectangle).Covered :=
  globalBox4908 globalEscape2484

theorem globalCoverNode09800 : (⟨(7345 / 8192), (3673 / 4096), (1533 / 1024), (6133 / 4096)⟩ : Rectangle).Covered :=
  globalBox4909 globalEscape2485

theorem globalCoverNode09801 : (⟨(459 / 512), (3673 / 4096), (1533 / 1024), (6133 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (7345 / 8192) globalCoverNode09799 globalCoverNode09800

theorem globalCoverNode09802 : (⟨(459 / 512), (7345 / 8192), (6133 / 4096), (3067 / 2048)⟩ : Rectangle).Covered :=
  globalBox4910 globalEscape2486

theorem globalCoverNode09803 : (⟨(7345 / 8192), (3673 / 4096), (6133 / 4096), (3067 / 2048)⟩ : Rectangle).Covered :=
  globalBox4911 globalEscape2487

theorem globalCoverNode09804 : (⟨(459 / 512), (3673 / 4096), (6133 / 4096), (3067 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (7345 / 8192) globalCoverNode09802 globalCoverNode09803

theorem globalCoverNode09805 : (⟨(459 / 512), (3673 / 4096), (1533 / 1024), (3067 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (6133 / 4096) globalCoverNode09801 globalCoverNode09804

theorem globalCoverNode09806 : (⟨(3673 / 4096), (1837 / 2048), (1533 / 1024), (6133 / 4096)⟩ : Rectangle).Covered :=
  globalBox4912 globalEscape2488

theorem globalCoverNode09807 : (⟨(3673 / 4096), (7347 / 8192), (6133 / 4096), (3067 / 2048)⟩ : Rectangle).Covered :=
  globalBox4913 globalEscape2489

theorem globalCoverNode09808 : (⟨(7347 / 8192), (1837 / 2048), (6133 / 4096), (3067 / 2048)⟩ : Rectangle).Covered :=
  globalBox4914 globalEscape2490

theorem globalCoverNode09809 : (⟨(3673 / 4096), (1837 / 2048), (6133 / 4096), (3067 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (7347 / 8192) globalCoverNode09807 globalCoverNode09808

theorem globalCoverNode09810 : (⟨(3673 / 4096), (1837 / 2048), (1533 / 1024), (3067 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (6133 / 4096) globalCoverNode09806 globalCoverNode09809

theorem globalCoverNode09811 : (⟨(459 / 512), (1837 / 2048), (1533 / 1024), (3067 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (3673 / 4096) globalCoverNode09805 globalCoverNode09810

theorem globalCoverNode09812 : (⟨(459 / 512), (7345 / 8192), (3067 / 2048), (12269 / 8192)⟩ : Rectangle).Covered :=
  globalBox4915 globalEscape2491

theorem globalCoverNode09813 : (⟨(459 / 512), (7345 / 8192), (12269 / 8192), (6135 / 4096)⟩ : Rectangle).Covered :=
  globalBox4916 globalEscape2492

theorem globalCoverNode09814 : (⟨(459 / 512), (7345 / 8192), (3067 / 2048), (6135 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (12269 / 8192) globalCoverNode09812 globalCoverNode09813

theorem globalCoverNode09815 : (⟨(7345 / 8192), (3673 / 4096), (3067 / 2048), (12269 / 8192)⟩ : Rectangle).Covered :=
  globalBox4917 globalEscape2493

theorem globalCoverNode09816 : (⟨(7345 / 8192), (3673 / 4096), (12269 / 8192), (6135 / 4096)⟩ : Rectangle).Covered :=
  globalBox4918 globalEscape2494

theorem globalCoverNode09817 : (⟨(7345 / 8192), (3673 / 4096), (3067 / 2048), (6135 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (12269 / 8192) globalCoverNode09815 globalCoverNode09816

theorem globalCoverNode09818 : (⟨(459 / 512), (3673 / 4096), (3067 / 2048), (6135 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (7345 / 8192) globalCoverNode09814 globalCoverNode09817

theorem globalCoverNode09819 : (⟨(459 / 512), (3673 / 4096), (6135 / 4096), (767 / 512)⟩ : Rectangle).Covered :=
  globalBox4919 globalRepelling2278

theorem globalCoverNode09820 : (⟨(459 / 512), (3673 / 4096), (3067 / 2048), (767 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (6135 / 4096) globalCoverNode09818 globalCoverNode09819

theorem globalCoverNode09821 : (⟨(3673 / 4096), (7347 / 8192), (3067 / 2048), (12269 / 8192)⟩ : Rectangle).Covered :=
  globalBox4920 globalEscape2495

theorem globalCoverNode09822 : (⟨(3673 / 4096), (7347 / 8192), (12269 / 8192), (6135 / 4096)⟩ : Rectangle).Covered :=
  globalBox4921 globalEscape2496

theorem globalCoverNode09823 : (⟨(3673 / 4096), (7347 / 8192), (3067 / 2048), (6135 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (12269 / 8192) globalCoverNode09821 globalCoverNode09822

theorem globalCoverNode09824 : (⟨(7347 / 8192), (1837 / 2048), (3067 / 2048), (12269 / 8192)⟩ : Rectangle).Covered :=
  globalBox4922 globalEscape2497

theorem globalCoverNode09825 : (⟨(7347 / 8192), (1837 / 2048), (12269 / 8192), (6135 / 4096)⟩ : Rectangle).Covered :=
  globalBox4923 globalEscape2498

theorem globalCoverNode09826 : (⟨(7347 / 8192), (1837 / 2048), (3067 / 2048), (6135 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (12269 / 8192) globalCoverNode09824 globalCoverNode09825

theorem globalCoverNode09827 : (⟨(3673 / 4096), (1837 / 2048), (3067 / 2048), (6135 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (7347 / 8192) globalCoverNode09823 globalCoverNode09826

theorem globalCoverNode09828 : (⟨(3673 / 4096), (7347 / 8192), (6135 / 4096), (12271 / 8192)⟩ : Rectangle).Covered :=
  globalBox4924 globalEscape2499

theorem globalCoverNode09829 : (⟨(3673 / 4096), (7347 / 8192), (12271 / 8192), (767 / 512)⟩ : Rectangle).Covered :=
  globalBox4925 globalEscape2500

theorem globalCoverNode09830 : (⟨(3673 / 4096), (7347 / 8192), (6135 / 4096), (767 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (12271 / 8192) globalCoverNode09828 globalCoverNode09829

theorem globalCoverNode09831 : (⟨(7347 / 8192), (1837 / 2048), (6135 / 4096), (12271 / 8192)⟩ : Rectangle).Covered :=
  globalBox4926 globalEscape2501

theorem globalCoverNode09832 : (⟨(7347 / 8192), (1837 / 2048), (12271 / 8192), (767 / 512)⟩ : Rectangle).Covered :=
  globalBox4927 globalEscape2502

theorem globalCoverNode09833 : (⟨(7347 / 8192), (1837 / 2048), (6135 / 4096), (767 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (12271 / 8192) globalCoverNode09831 globalCoverNode09832

theorem globalCoverNode09834 : (⟨(3673 / 4096), (1837 / 2048), (6135 / 4096), (767 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (7347 / 8192) globalCoverNode09830 globalCoverNode09833

theorem globalCoverNode09835 : (⟨(3673 / 4096), (1837 / 2048), (3067 / 2048), (767 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (6135 / 4096) globalCoverNode09827 globalCoverNode09834

theorem globalCoverNode09836 : (⟨(459 / 512), (1837 / 2048), (3067 / 2048), (767 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (3673 / 4096) globalCoverNode09820 globalCoverNode09835

theorem globalCoverNode09837 : (⟨(459 / 512), (1837 / 2048), (1533 / 1024), (767 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3067 / 2048) globalCoverNode09811 globalCoverNode09836

theorem globalCoverNode09838 : (⟨(1837 / 2048), (3675 / 4096), (1533 / 1024), (6133 / 4096)⟩ : Rectangle).Covered :=
  globalBox4928 globalEscape2503

theorem globalCoverNode09839 : (⟨(1837 / 2048), (7349 / 8192), (6133 / 4096), (3067 / 2048)⟩ : Rectangle).Covered :=
  globalBox4929 globalEscape2504

theorem globalCoverNode09840 : (⟨(7349 / 8192), (3675 / 4096), (6133 / 4096), (3067 / 2048)⟩ : Rectangle).Covered :=
  globalBox4930 globalEscape2505

theorem globalCoverNode09841 : (⟨(1837 / 2048), (3675 / 4096), (6133 / 4096), (3067 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (7349 / 8192) globalCoverNode09839 globalCoverNode09840

theorem globalCoverNode09842 : (⟨(1837 / 2048), (3675 / 4096), (1533 / 1024), (3067 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (6133 / 4096) globalCoverNode09838 globalCoverNode09841

theorem globalCoverNode09843 : (⟨(3675 / 4096), (919 / 1024), (1533 / 1024), (6133 / 4096)⟩ : Rectangle).Covered :=
  globalBox4931 globalEscape2506

theorem globalCoverNode09844 : (⟨(3675 / 4096), (919 / 1024), (6133 / 4096), (3067 / 2048)⟩ : Rectangle).Covered :=
  globalBox4932 globalRepelling2279

theorem globalCoverNode09845 : (⟨(3675 / 4096), (919 / 1024), (1533 / 1024), (3067 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (6133 / 4096) globalCoverNode09843 globalCoverNode09844

theorem globalCoverNode09846 : (⟨(1837 / 2048), (919 / 1024), (1533 / 1024), (3067 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (3675 / 4096) globalCoverNode09842 globalCoverNode09845

theorem globalCoverNode09847 : (⟨(1837 / 2048), (7349 / 8192), (3067 / 2048), (12269 / 8192)⟩ : Rectangle).Covered :=
  globalBox4933 globalEscape2507

theorem globalCoverNode09848 : (⟨(1837 / 2048), (7349 / 8192), (12269 / 8192), (6135 / 4096)⟩ : Rectangle).Covered :=
  globalBox4934 globalEscape2508

theorem globalCoverNode09849 : (⟨(1837 / 2048), (7349 / 8192), (3067 / 2048), (6135 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (12269 / 8192) globalCoverNode09847 globalCoverNode09848

theorem globalCoverNode09850 : (⟨(7349 / 8192), (3675 / 4096), (3067 / 2048), (12269 / 8192)⟩ : Rectangle).Covered :=
  globalBox4935 globalEscape2509

theorem globalCoverNode09851 : (⟨(7349 / 8192), (3675 / 4096), (12269 / 8192), (6135 / 4096)⟩ : Rectangle).Covered :=
  globalBox4936 globalEscape2510

theorem globalCoverNode09852 : (⟨(7349 / 8192), (3675 / 4096), (3067 / 2048), (6135 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (12269 / 8192) globalCoverNode09850 globalCoverNode09851

theorem globalCoverNode09853 : (⟨(1837 / 2048), (3675 / 4096), (3067 / 2048), (6135 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (7349 / 8192) globalCoverNode09849 globalCoverNode09852

theorem globalCoverNode09854 : (⟨(1837 / 2048), (7349 / 8192), (6135 / 4096), (12271 / 8192)⟩ : Rectangle).Covered :=
  globalBox4937 globalEscape2511

theorem globalCoverNode09855 : (⟨(1837 / 2048), (7349 / 8192), (12271 / 8192), (767 / 512)⟩ : Rectangle).Covered :=
  globalBox4938 globalEscape2512

theorem globalCoverNode09856 : (⟨(1837 / 2048), (7349 / 8192), (6135 / 4096), (767 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (12271 / 8192) globalCoverNode09854 globalCoverNode09855

theorem globalCoverNode09857 : (⟨(7349 / 8192), (3675 / 4096), (6135 / 4096), (12271 / 8192)⟩ : Rectangle).Covered :=
  globalBox4939 globalEscape2513

theorem globalCoverNode09858 : (⟨(7349 / 8192), (3675 / 4096), (12271 / 8192), (767 / 512)⟩ : Rectangle).Covered :=
  globalBox4940 globalEscape2514

theorem globalCoverNode09859 : (⟨(7349 / 8192), (3675 / 4096), (6135 / 4096), (767 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (12271 / 8192) globalCoverNode09857 globalCoverNode09858

theorem globalCoverNode09860 : (⟨(1837 / 2048), (3675 / 4096), (6135 / 4096), (767 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (7349 / 8192) globalCoverNode09856 globalCoverNode09859

theorem globalCoverNode09861 : (⟨(1837 / 2048), (3675 / 4096), (3067 / 2048), (767 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (6135 / 4096) globalCoverNode09853 globalCoverNode09860

theorem globalCoverNode09862 : (⟨(3675 / 4096), (919 / 1024), (3067 / 2048), (6135 / 4096)⟩ : Rectangle).Covered :=
  globalBox4941 globalRepelling2280

theorem globalCoverNode09863 : (⟨(3675 / 4096), (919 / 1024), (6135 / 4096), (767 / 512)⟩ : Rectangle).Covered :=
  globalBox4942 globalRepelling2281

theorem globalCoverNode09864 : (⟨(3675 / 4096), (919 / 1024), (3067 / 2048), (767 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (6135 / 4096) globalCoverNode09862 globalCoverNode09863

end Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalParameterCover
