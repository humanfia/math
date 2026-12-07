import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalBoxBatch030
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalBoxBatch031
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalEscapeBatch015
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalRepellingBatch0221
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalRepellingBatch0222
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalRepellingBatch0223
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalRepellingBatch0224
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalRepellingBatch0225
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalRepellingBatch0226
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalRepellingBatch0227
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalRepellingBatch0228
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalRepellingBatch0229
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalRepellingBatch0230
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalRepellingBatch0231
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.RegionGlue022
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.RegionGlue023
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.RegionGlue029

open Submission.Obl.attachment_periodic_access_height
open Complex Set Filter Topology Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalParameterCover

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalCoverNode07680 : (⟨(9 / 32), (19 / 64), (57 / 64), (29 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (37 / 128) globalCoverNode07676 globalCoverNode07679

theorem globalCoverNode07681 : (⟨(9 / 32), (19 / 64), (7 / 8), (29 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (57 / 64) globalCoverNode07673 globalCoverNode07680

theorem globalCoverNode07682 : (⟨(19 / 64), (77 / 256), (7 / 8), (225 / 256)⟩ : Rectangle).Covered :=
  globalBox3845 globalEscape1943

theorem globalCoverNode07683 : (⟨(19 / 64), (77 / 256), (225 / 256), (113 / 128)⟩ : Rectangle).Covered :=
  globalBox3846 globalEscape1944

theorem globalCoverNode07684 : (⟨(19 / 64), (77 / 256), (7 / 8), (113 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (225 / 256) globalCoverNode07682 globalCoverNode07683

theorem globalCoverNode07685 : (⟨(77 / 256), (39 / 128), (7 / 8), (225 / 256)⟩ : Rectangle).Covered :=
  globalBox3847 globalEscape1945

theorem globalCoverNode07686 : (⟨(77 / 256), (39 / 128), (225 / 256), (113 / 128)⟩ : Rectangle).Covered :=
  globalBox3848 globalEscape1946

theorem globalCoverNode07687 : (⟨(77 / 256), (39 / 128), (7 / 8), (113 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (225 / 256) globalCoverNode07685 globalCoverNode07686

theorem globalCoverNode07688 : (⟨(19 / 64), (39 / 128), (7 / 8), (113 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (77 / 256) globalCoverNode07684 globalCoverNode07687

theorem globalCoverNode07689 : (⟨(19 / 64), (77 / 256), (113 / 128), (57 / 64)⟩ : Rectangle).Covered :=
  globalBox3849 globalEscape1947

theorem globalCoverNode07690 : (⟨(77 / 256), (39 / 128), (113 / 128), (57 / 64)⟩ : Rectangle).Covered :=
  globalBox3850 globalEscape1948

theorem globalCoverNode07691 : (⟨(19 / 64), (39 / 128), (113 / 128), (57 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (77 / 256) globalCoverNode07689 globalCoverNode07690

theorem globalCoverNode07692 : (⟨(19 / 64), (39 / 128), (7 / 8), (57 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (113 / 128) globalCoverNode07688 globalCoverNode07691

theorem globalCoverNode07693 : (⟨(39 / 128), (79 / 256), (7 / 8), (225 / 256)⟩ : Rectangle).Covered :=
  globalBox3851 globalEscape1949

theorem globalCoverNode07694 : (⟨(39 / 128), (79 / 256), (225 / 256), (113 / 128)⟩ : Rectangle).Covered :=
  globalBox3852 globalEscape1950

theorem globalCoverNode07695 : (⟨(39 / 128), (79 / 256), (7 / 8), (113 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (225 / 256) globalCoverNode07693 globalCoverNode07694

theorem globalCoverNode07696 : (⟨(79 / 256), (5 / 16), (7 / 8), (225 / 256)⟩ : Rectangle).Covered :=
  globalBox3853 globalEscape1951

theorem globalCoverNode07697 : (⟨(79 / 256), (5 / 16), (225 / 256), (113 / 128)⟩ : Rectangle).Covered :=
  globalBox3854 globalEscape1952

theorem globalCoverNode07698 : (⟨(79 / 256), (5 / 16), (7 / 8), (113 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (225 / 256) globalCoverNode07696 globalCoverNode07697

theorem globalCoverNode07699 : (⟨(39 / 128), (5 / 16), (7 / 8), (113 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (79 / 256) globalCoverNode07695 globalCoverNode07698

theorem globalCoverNode07700 : (⟨(39 / 128), (79 / 256), (113 / 128), (227 / 256)⟩ : Rectangle).Covered :=
  globalBox3855 globalEscape1953

theorem globalCoverNode07701 : (⟨(39 / 128), (79 / 256), (227 / 256), (57 / 64)⟩ : Rectangle).Covered :=
  globalBox3856 globalEscape1954

theorem globalCoverNode07702 : (⟨(39 / 128), (79 / 256), (113 / 128), (57 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (227 / 256) globalCoverNode07700 globalCoverNode07701

theorem globalCoverNode07703 : (⟨(79 / 256), (5 / 16), (113 / 128), (227 / 256)⟩ : Rectangle).Covered :=
  globalBox3857 globalEscape1955

theorem globalCoverNode07704 : (⟨(79 / 256), (5 / 16), (227 / 256), (57 / 64)⟩ : Rectangle).Covered :=
  globalBox3858 globalEscape1956

theorem globalCoverNode07705 : (⟨(79 / 256), (5 / 16), (113 / 128), (57 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (227 / 256) globalCoverNode07703 globalCoverNode07704

theorem globalCoverNode07706 : (⟨(39 / 128), (5 / 16), (113 / 128), (57 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (79 / 256) globalCoverNode07702 globalCoverNode07705

theorem globalCoverNode07707 : (⟨(39 / 128), (5 / 16), (7 / 8), (57 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (113 / 128) globalCoverNode07699 globalCoverNode07706

theorem globalCoverNode07708 : (⟨(19 / 64), (5 / 16), (7 / 8), (57 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (39 / 128) globalCoverNode07692 globalCoverNode07707

theorem globalCoverNode07709 : (⟨(19 / 64), (39 / 128), (57 / 64), (115 / 128)⟩ : Rectangle).Covered :=
  globalBox3859 globalEscape1957

theorem globalCoverNode07710 : (⟨(19 / 64), (39 / 128), (115 / 128), (29 / 32)⟩ : Rectangle).Covered :=
  globalBox3860 globalEscape1958

theorem globalCoverNode07711 : (⟨(19 / 64), (39 / 128), (57 / 64), (29 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (115 / 128) globalCoverNode07709 globalCoverNode07710

theorem globalCoverNode07712 : (⟨(39 / 128), (79 / 256), (57 / 64), (115 / 128)⟩ : Rectangle).Covered :=
  globalBox3861 globalEscape1959

theorem globalCoverNode07713 : (⟨(79 / 256), (5 / 16), (57 / 64), (115 / 128)⟩ : Rectangle).Covered :=
  globalBox3862 globalEscape1960

theorem globalCoverNode07714 : (⟨(39 / 128), (5 / 16), (57 / 64), (115 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (79 / 256) globalCoverNode07712 globalCoverNode07713

theorem globalCoverNode07715 : (⟨(39 / 128), (5 / 16), (115 / 128), (29 / 32)⟩ : Rectangle).Covered :=
  globalBox3863 globalEscape1961

theorem globalCoverNode07716 : (⟨(39 / 128), (5 / 16), (57 / 64), (29 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (115 / 128) globalCoverNode07714 globalCoverNode07715

theorem globalCoverNode07717 : (⟨(19 / 64), (5 / 16), (57 / 64), (29 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (39 / 128) globalCoverNode07711 globalCoverNode07716

theorem globalCoverNode07718 : (⟨(19 / 64), (5 / 16), (7 / 8), (29 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (57 / 64) globalCoverNode07708 globalCoverNode07717

theorem globalCoverNode07719 : (⟨(9 / 32), (5 / 16), (7 / 8), (29 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (19 / 64) globalCoverNode07681 globalCoverNode07718

theorem globalCoverNode07720 : (⟨(9 / 32), (19 / 64), (29 / 32), (59 / 64)⟩ : Rectangle).Covered :=
  globalBox3864 globalRepelling1775

theorem globalCoverNode07721 : (⟨(9 / 32), (19 / 64), (59 / 64), (15 / 16)⟩ : Rectangle).Covered :=
  globalBox3865 globalEscape1962

theorem globalCoverNode07722 : (⟨(9 / 32), (19 / 64), (29 / 32), (15 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (59 / 64) globalCoverNode07720 globalCoverNode07721

theorem globalCoverNode07723 : (⟨(19 / 64), (39 / 128), (29 / 32), (117 / 128)⟩ : Rectangle).Covered :=
  globalBox3866 globalEscape1963

theorem globalCoverNode07724 : (⟨(19 / 64), (39 / 128), (117 / 128), (59 / 64)⟩ : Rectangle).Covered :=
  globalBox3867 globalEscape1964

theorem globalCoverNode07725 : (⟨(19 / 64), (39 / 128), (29 / 32), (59 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (117 / 128) globalCoverNode07723 globalCoverNode07724

theorem globalCoverNode07726 : (⟨(39 / 128), (5 / 16), (29 / 32), (117 / 128)⟩ : Rectangle).Covered :=
  globalBox3868 globalEscape1965

theorem globalCoverNode07727 : (⟨(39 / 128), (5 / 16), (117 / 128), (59 / 64)⟩ : Rectangle).Covered :=
  globalBox3869 globalEscape1966

theorem globalCoverNode07728 : (⟨(39 / 128), (5 / 16), (29 / 32), (59 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (117 / 128) globalCoverNode07726 globalCoverNode07727

theorem globalCoverNode07729 : (⟨(19 / 64), (5 / 16), (29 / 32), (59 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (39 / 128) globalCoverNode07725 globalCoverNode07728

theorem globalCoverNode07730 : (⟨(19 / 64), (5 / 16), (59 / 64), (15 / 16)⟩ : Rectangle).Covered :=
  globalBox3870 globalRepelling1776

theorem globalCoverNode07731 : (⟨(19 / 64), (5 / 16), (29 / 32), (15 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (59 / 64) globalCoverNode07729 globalCoverNode07730

theorem globalCoverNode07732 : (⟨(9 / 32), (5 / 16), (29 / 32), (15 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (19 / 64) globalCoverNode07722 globalCoverNode07731

theorem globalCoverNode07733 : (⟨(9 / 32), (5 / 16), (7 / 8), (15 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (29 / 32) globalCoverNode07719 globalCoverNode07732

theorem globalCoverNode07734 : (⟨(1 / 4), (5 / 16), (7 / 8), (15 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (9 / 32) globalCoverNode07666 globalCoverNode07733

theorem globalCoverNode07735 : (⟨(1 / 4), (9 / 32), (15 / 16), (31 / 32)⟩ : Rectangle).Covered :=
  globalBox3871 globalRepelling1777

theorem globalCoverNode07736 : (⟨(1 / 4), (9 / 32), (31 / 32), 1⟩ : Rectangle).Covered :=
  globalBox3872 globalRepelling1778

theorem globalCoverNode07737 : (⟨(1 / 4), (9 / 32), (15 / 16), 1⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (31 / 32) globalCoverNode07735 globalCoverNode07736

theorem globalCoverNode07738 : (⟨(9 / 32), (5 / 16), (15 / 16), (31 / 32)⟩ : Rectangle).Covered :=
  globalBox3873 globalRepelling1779

theorem globalCoverNode07739 : (⟨(9 / 32), (5 / 16), (31 / 32), 1⟩ : Rectangle).Covered :=
  globalBox3874 globalRepelling1780

theorem globalCoverNode07740 : (⟨(9 / 32), (5 / 16), (15 / 16), 1⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (31 / 32) globalCoverNode07738 globalCoverNode07739

theorem globalCoverNode07741 : (⟨(1 / 4), (5 / 16), (15 / 16), 1⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (9 / 32) globalCoverNode07737 globalCoverNode07740

theorem globalCoverNode07742 : (⟨(1 / 4), (5 / 16), (7 / 8), 1⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (15 / 16) globalCoverNode07734 globalCoverNode07741

theorem globalCoverNode07743 : (⟨(5 / 16), (161 / 512), (7 / 8), (225 / 256)⟩ : Rectangle).Covered :=
  globalBox3875 globalEscape1967

theorem globalCoverNode07744 : (⟨(161 / 512), (81 / 256), (7 / 8), (449 / 512)⟩ : Rectangle).Covered :=
  globalBox3876 globalEscape1968

theorem globalCoverNode07745 : (⟨(161 / 512), (81 / 256), (449 / 512), (225 / 256)⟩ : Rectangle).Covered :=
  globalBox3877 globalEscape1969

theorem globalCoverNode07746 : (⟨(161 / 512), (81 / 256), (7 / 8), (225 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (449 / 512) globalCoverNode07744 globalCoverNode07745

theorem globalCoverNode07747 : (⟨(5 / 16), (81 / 256), (7 / 8), (225 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (161 / 512) globalCoverNode07743 globalCoverNode07746

theorem globalCoverNode07748 : (⟨(5 / 16), (81 / 256), (225 / 256), (113 / 128)⟩ : Rectangle).Covered :=
  globalBox3878 globalEscape1970

theorem globalCoverNode07749 : (⟨(5 / 16), (81 / 256), (7 / 8), (113 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (225 / 256) globalCoverNode07747 globalCoverNode07748

theorem globalCoverNode07750 : (⟨(81 / 256), (163 / 512), (7 / 8), (449 / 512)⟩ : Rectangle).Covered :=
  globalBox3879 globalEscape1971

theorem globalCoverNode07751 : (⟨(81 / 256), (163 / 512), (449 / 512), (225 / 256)⟩ : Rectangle).Covered :=
  globalBox3880 globalEscape1972

theorem globalCoverNode07752 : (⟨(81 / 256), (163 / 512), (7 / 8), (225 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (449 / 512) globalCoverNode07750 globalCoverNode07751

theorem globalCoverNode07753 : (⟨(163 / 512), (41 / 128), (7 / 8), (449 / 512)⟩ : Rectangle).Covered :=
  globalBox3881 globalEscape1973

theorem globalCoverNode07754 : (⟨(163 / 512), (41 / 128), (449 / 512), (225 / 256)⟩ : Rectangle).Covered :=
  globalBox3882 globalEscape1974

theorem globalCoverNode07755 : (⟨(163 / 512), (41 / 128), (7 / 8), (225 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (449 / 512) globalCoverNode07753 globalCoverNode07754

theorem globalCoverNode07756 : (⟨(81 / 256), (41 / 128), (7 / 8), (225 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (163 / 512) globalCoverNode07752 globalCoverNode07755

theorem globalCoverNode07757 : (⟨(81 / 256), (163 / 512), (225 / 256), (113 / 128)⟩ : Rectangle).Covered :=
  globalBox3883 globalEscape1975

theorem globalCoverNode07758 : (⟨(163 / 512), (41 / 128), (225 / 256), (113 / 128)⟩ : Rectangle).Covered :=
  globalBox3884 globalEscape1976

theorem globalCoverNode07759 : (⟨(81 / 256), (41 / 128), (225 / 256), (113 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (163 / 512) globalCoverNode07757 globalCoverNode07758

theorem globalCoverNode07760 : (⟨(81 / 256), (41 / 128), (7 / 8), (113 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (225 / 256) globalCoverNode07756 globalCoverNode07759

theorem globalCoverNode07761 : (⟨(5 / 16), (41 / 128), (7 / 8), (113 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (81 / 256) globalCoverNode07749 globalCoverNode07760

theorem globalCoverNode07762 : (⟨(5 / 16), (81 / 256), (113 / 128), (227 / 256)⟩ : Rectangle).Covered :=
  globalBox3885 globalEscape1977

theorem globalCoverNode07763 : (⟨(5 / 16), (81 / 256), (227 / 256), (57 / 64)⟩ : Rectangle).Covered :=
  globalBox3886 globalEscape1978

theorem globalCoverNode07764 : (⟨(5 / 16), (81 / 256), (113 / 128), (57 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (227 / 256) globalCoverNode07762 globalCoverNode07763

theorem globalCoverNode07765 : (⟨(81 / 256), (41 / 128), (113 / 128), (227 / 256)⟩ : Rectangle).Covered :=
  globalBox3887 globalEscape1979

theorem globalCoverNode07766 : (⟨(81 / 256), (41 / 128), (227 / 256), (57 / 64)⟩ : Rectangle).Covered :=
  globalBox3888 globalEscape1980

theorem globalCoverNode07767 : (⟨(81 / 256), (41 / 128), (113 / 128), (57 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (227 / 256) globalCoverNode07765 globalCoverNode07766

theorem globalCoverNode07768 : (⟨(5 / 16), (41 / 128), (113 / 128), (57 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (81 / 256) globalCoverNode07764 globalCoverNode07767

theorem globalCoverNode07769 : (⟨(5 / 16), (41 / 128), (7 / 8), (57 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (113 / 128) globalCoverNode07761 globalCoverNode07768

theorem globalCoverNode07770 : (⟨(41 / 128), (165 / 512), (7 / 8), (449 / 512)⟩ : Rectangle).Covered :=
  globalBox3889 globalRepelling1781

theorem globalCoverNode07771 : (⟨(41 / 128), (165 / 512), (449 / 512), (225 / 256)⟩ : Rectangle).Covered :=
  globalBox3890 globalEscape1981

theorem globalCoverNode07772 : (⟨(41 / 128), (165 / 512), (7 / 8), (225 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (449 / 512) globalCoverNode07770 globalCoverNode07771

theorem globalCoverNode07773 : (⟨(165 / 512), (83 / 256), (7 / 8), (449 / 512)⟩ : Rectangle).Covered :=
  globalBox3891 globalRepelling1782

theorem globalCoverNode07774 : (⟨(165 / 512), (83 / 256), (449 / 512), (225 / 256)⟩ : Rectangle).Covered :=
  globalBox3892 globalEscape1982

theorem globalCoverNode07775 : (⟨(165 / 512), (83 / 256), (7 / 8), (225 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (449 / 512) globalCoverNode07773 globalCoverNode07774

theorem globalCoverNode07776 : (⟨(41 / 128), (83 / 256), (7 / 8), (225 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (165 / 512) globalCoverNode07772 globalCoverNode07775

theorem globalCoverNode07777 : (⟨(41 / 128), (165 / 512), (225 / 256), (451 / 512)⟩ : Rectangle).Covered :=
  globalBox3893 globalEscape1983

theorem globalCoverNode07778 : (⟨(41 / 128), (165 / 512), (451 / 512), (113 / 128)⟩ : Rectangle).Covered :=
  globalBox3894 globalEscape1984

theorem globalCoverNode07779 : (⟨(41 / 128), (165 / 512), (225 / 256), (113 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (451 / 512) globalCoverNode07777 globalCoverNode07778

theorem globalCoverNode07780 : (⟨(165 / 512), (83 / 256), (225 / 256), (451 / 512)⟩ : Rectangle).Covered :=
  globalBox3895 globalEscape1985

theorem globalCoverNode07781 : (⟨(165 / 512), (83 / 256), (451 / 512), (113 / 128)⟩ : Rectangle).Covered :=
  globalBox3896 globalEscape1986

theorem globalCoverNode07782 : (⟨(165 / 512), (83 / 256), (225 / 256), (113 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (451 / 512) globalCoverNode07780 globalCoverNode07781

theorem globalCoverNode07783 : (⟨(41 / 128), (83 / 256), (225 / 256), (113 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (165 / 512) globalCoverNode07779 globalCoverNode07782

theorem globalCoverNode07784 : (⟨(41 / 128), (83 / 256), (7 / 8), (113 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (225 / 256) globalCoverNode07776 globalCoverNode07783

theorem globalCoverNode07785 : (⟨(83 / 256), (21 / 64), (7 / 8), (225 / 256)⟩ : Rectangle).Covered :=
  globalBox3897 globalRepelling1783

theorem globalCoverNode07786 : (⟨(83 / 256), (21 / 64), (225 / 256), (113 / 128)⟩ : Rectangle).Covered :=
  globalBox3898 globalRepelling1784

theorem globalCoverNode07787 : (⟨(83 / 256), (21 / 64), (7 / 8), (113 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (225 / 256) globalCoverNode07785 globalCoverNode07786

theorem globalCoverNode07788 : (⟨(41 / 128), (21 / 64), (7 / 8), (113 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (83 / 256) globalCoverNode07784 globalCoverNode07787

theorem globalCoverNode07789 : (⟨(41 / 128), (83 / 256), (113 / 128), (227 / 256)⟩ : Rectangle).Covered :=
  globalBox3899 globalRepelling1785

theorem globalCoverNode07790 : (⟨(41 / 128), (83 / 256), (227 / 256), (57 / 64)⟩ : Rectangle).Covered :=
  globalBox3900 globalRepelling1786

theorem globalCoverNode07791 : (⟨(41 / 128), (83 / 256), (113 / 128), (57 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (227 / 256) globalCoverNode07789 globalCoverNode07790

theorem globalCoverNode07792 : (⟨(83 / 256), (21 / 64), (113 / 128), (227 / 256)⟩ : Rectangle).Covered :=
  globalBox3901 globalRepelling1787

theorem globalCoverNode07793 : (⟨(83 / 256), (21 / 64), (227 / 256), (57 / 64)⟩ : Rectangle).Covered :=
  globalBox3902 globalRepelling1788

theorem globalCoverNode07794 : (⟨(83 / 256), (21 / 64), (113 / 128), (57 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (227 / 256) globalCoverNode07792 globalCoverNode07793

theorem globalCoverNode07795 : (⟨(41 / 128), (21 / 64), (113 / 128), (57 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (83 / 256) globalCoverNode07791 globalCoverNode07794

theorem globalCoverNode07796 : (⟨(41 / 128), (21 / 64), (7 / 8), (57 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (113 / 128) globalCoverNode07788 globalCoverNode07795

theorem globalCoverNode07797 : (⟨(5 / 16), (21 / 64), (7 / 8), (57 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (41 / 128) globalCoverNode07769 globalCoverNode07796

theorem globalCoverNode07798 : (⟨(5 / 16), (81 / 256), (57 / 64), (229 / 256)⟩ : Rectangle).Covered :=
  globalBox3903 globalEscape1987

theorem globalCoverNode07799 : (⟨(5 / 16), (81 / 256), (229 / 256), (115 / 128)⟩ : Rectangle).Covered :=
  globalBox3904 globalEscape1988

theorem globalCoverNode07800 : (⟨(5 / 16), (81 / 256), (57 / 64), (115 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (229 / 256) globalCoverNode07798 globalCoverNode07799

theorem globalCoverNode07801 : (⟨(81 / 256), (41 / 128), (57 / 64), (229 / 256)⟩ : Rectangle).Covered :=
  globalBox3905 globalEscape1989

theorem globalCoverNode07802 : (⟨(81 / 256), (41 / 128), (229 / 256), (115 / 128)⟩ : Rectangle).Covered :=
  globalBox3906 globalEscape1990

theorem globalCoverNode07803 : (⟨(81 / 256), (41 / 128), (57 / 64), (115 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (229 / 256) globalCoverNode07801 globalCoverNode07802

theorem globalCoverNode07804 : (⟨(5 / 16), (41 / 128), (57 / 64), (115 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (81 / 256) globalCoverNode07800 globalCoverNode07803

theorem globalCoverNode07805 : (⟨(5 / 16), (41 / 128), (115 / 128), (29 / 32)⟩ : Rectangle).Covered :=
  globalBox3907 globalRepelling1789

theorem globalCoverNode07806 : (⟨(5 / 16), (41 / 128), (57 / 64), (29 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (115 / 128) globalCoverNode07804 globalCoverNode07805

theorem globalCoverNode07807 : (⟨(41 / 128), (83 / 256), (57 / 64), (229 / 256)⟩ : Rectangle).Covered :=
  globalBox3908 globalEscape1991

theorem globalCoverNode07808 : (⟨(41 / 128), (83 / 256), (229 / 256), (115 / 128)⟩ : Rectangle).Covered :=
  globalBox3909 globalEscape1992

theorem globalCoverNode07809 : (⟨(41 / 128), (83 / 256), (57 / 64), (115 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (229 / 256) globalCoverNode07807 globalCoverNode07808

theorem globalCoverNode07810 : (⟨(83 / 256), (21 / 64), (57 / 64), (229 / 256)⟩ : Rectangle).Covered :=
  globalBox3910 globalRepelling1790

theorem globalCoverNode07811 : (⟨(83 / 256), (21 / 64), (229 / 256), (115 / 128)⟩ : Rectangle).Covered :=
  globalBox3911 globalEscape1993

theorem globalCoverNode07812 : (⟨(83 / 256), (21 / 64), (57 / 64), (115 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (229 / 256) globalCoverNode07810 globalCoverNode07811

theorem globalCoverNode07813 : (⟨(41 / 128), (21 / 64), (57 / 64), (115 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (83 / 256) globalCoverNode07809 globalCoverNode07812

theorem globalCoverNode07814 : (⟨(41 / 128), (21 / 64), (115 / 128), (29 / 32)⟩ : Rectangle).Covered :=
  globalBox3912 globalRepelling1791

theorem globalCoverNode07815 : (⟨(41 / 128), (21 / 64), (57 / 64), (29 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (115 / 128) globalCoverNode07813 globalCoverNode07814

theorem globalCoverNode07816 : (⟨(5 / 16), (21 / 64), (57 / 64), (29 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (41 / 128) globalCoverNode07806 globalCoverNode07815

theorem globalCoverNode07817 : (⟨(5 / 16), (21 / 64), (7 / 8), (29 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (57 / 64) globalCoverNode07797 globalCoverNode07816

theorem globalCoverNode07818 : (⟨(21 / 64), (43 / 128), (7 / 8), (113 / 128)⟩ : Rectangle).Covered :=
  globalBox3913 globalRepelling1792

theorem globalCoverNode07819 : (⟨(21 / 64), (43 / 128), (113 / 128), (57 / 64)⟩ : Rectangle).Covered :=
  globalBox3914 globalRepelling1793

theorem globalCoverNode07820 : (⟨(21 / 64), (43 / 128), (7 / 8), (57 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (113 / 128) globalCoverNode07818 globalCoverNode07819

theorem globalCoverNode07821 : (⟨(43 / 128), (11 / 32), (7 / 8), (113 / 128)⟩ : Rectangle).Covered :=
  globalBox3915 globalRepelling1794

theorem globalCoverNode07822 : (⟨(43 / 128), (11 / 32), (113 / 128), (57 / 64)⟩ : Rectangle).Covered :=
  globalBox3916 globalRepelling1795

theorem globalCoverNode07823 : (⟨(43 / 128), (11 / 32), (7 / 8), (57 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (113 / 128) globalCoverNode07821 globalCoverNode07822

theorem globalCoverNode07824 : (⟨(21 / 64), (11 / 32), (7 / 8), (57 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (43 / 128) globalCoverNode07820 globalCoverNode07823

theorem globalCoverNode07825 : (⟨(21 / 64), (43 / 128), (57 / 64), (115 / 128)⟩ : Rectangle).Covered :=
  globalBox3917 globalRepelling1796

theorem globalCoverNode07826 : (⟨(21 / 64), (43 / 128), (115 / 128), (29 / 32)⟩ : Rectangle).Covered :=
  globalBox3918 globalRepelling1797

theorem globalCoverNode07827 : (⟨(21 / 64), (43 / 128), (57 / 64), (29 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (115 / 128) globalCoverNode07825 globalCoverNode07826

theorem globalCoverNode07828 : (⟨(43 / 128), (11 / 32), (57 / 64), (115 / 128)⟩ : Rectangle).Covered :=
  globalBox3919 globalRepelling1798

theorem globalCoverNode07829 : (⟨(43 / 128), (11 / 32), (115 / 128), (29 / 32)⟩ : Rectangle).Covered :=
  globalBox3920 globalRepelling1799

theorem globalCoverNode07830 : (⟨(43 / 128), (11 / 32), (57 / 64), (29 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (115 / 128) globalCoverNode07828 globalCoverNode07829

theorem globalCoverNode07831 : (⟨(21 / 64), (11 / 32), (57 / 64), (29 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (43 / 128) globalCoverNode07827 globalCoverNode07830

theorem globalCoverNode07832 : (⟨(21 / 64), (11 / 32), (7 / 8), (29 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (57 / 64) globalCoverNode07824 globalCoverNode07831

theorem globalCoverNode07833 : (⟨(5 / 16), (11 / 32), (7 / 8), (29 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (21 / 64) globalCoverNode07817 globalCoverNode07832

theorem globalCoverNode07834 : (⟨(5 / 16), (41 / 128), (29 / 32), (117 / 128)⟩ : Rectangle).Covered :=
  globalBox3921 globalRepelling1800

theorem globalCoverNode07835 : (⟨(5 / 16), (41 / 128), (117 / 128), (59 / 64)⟩ : Rectangle).Covered :=
  globalBox3922 globalEscape1994

theorem globalCoverNode07836 : (⟨(5 / 16), (41 / 128), (29 / 32), (59 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (117 / 128) globalCoverNode07834 globalCoverNode07835

theorem globalCoverNode07837 : (⟨(41 / 128), (21 / 64), (29 / 32), (117 / 128)⟩ : Rectangle).Covered :=
  globalBox3923 globalRepelling1801

theorem globalCoverNode07838 : (⟨(41 / 128), (21 / 64), (117 / 128), (59 / 64)⟩ : Rectangle).Covered :=
  globalBox3924 globalRepelling1802

theorem globalCoverNode07839 : (⟨(41 / 128), (21 / 64), (29 / 32), (59 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (117 / 128) globalCoverNode07837 globalCoverNode07838

theorem globalCoverNode07840 : (⟨(5 / 16), (21 / 64), (29 / 32), (59 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (41 / 128) globalCoverNode07836 globalCoverNode07839

theorem globalCoverNode07841 : (⟨(5 / 16), (21 / 64), (59 / 64), (15 / 16)⟩ : Rectangle).Covered :=
  globalBox3925 globalRepelling1803

theorem globalCoverNode07842 : (⟨(5 / 16), (21 / 64), (29 / 32), (15 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (59 / 64) globalCoverNode07840 globalCoverNode07841

theorem globalCoverNode07843 : (⟨(21 / 64), (43 / 128), (29 / 32), (117 / 128)⟩ : Rectangle).Covered :=
  globalBox3926 globalRepelling1804

theorem globalCoverNode07844 : (⟨(21 / 64), (43 / 128), (117 / 128), (59 / 64)⟩ : Rectangle).Covered :=
  globalBox3927 globalRepelling1805

theorem globalCoverNode07845 : (⟨(21 / 64), (43 / 128), (29 / 32), (59 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (117 / 128) globalCoverNode07843 globalCoverNode07844

theorem globalCoverNode07846 : (⟨(43 / 128), (11 / 32), (29 / 32), (117 / 128)⟩ : Rectangle).Covered :=
  globalBox3928 globalRepelling1806

theorem globalCoverNode07847 : (⟨(43 / 128), (11 / 32), (117 / 128), (59 / 64)⟩ : Rectangle).Covered :=
  globalBox3929 globalRepelling1807

theorem globalCoverNode07848 : (⟨(43 / 128), (11 / 32), (29 / 32), (59 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (117 / 128) globalCoverNode07846 globalCoverNode07847

theorem globalCoverNode07849 : (⟨(21 / 64), (11 / 32), (29 / 32), (59 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (43 / 128) globalCoverNode07845 globalCoverNode07848

theorem globalCoverNode07850 : (⟨(21 / 64), (11 / 32), (59 / 64), (15 / 16)⟩ : Rectangle).Covered :=
  globalBox3930 globalRepelling1808

theorem globalCoverNode07851 : (⟨(21 / 64), (11 / 32), (29 / 32), (15 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (59 / 64) globalCoverNode07849 globalCoverNode07850

theorem globalCoverNode07852 : (⟨(5 / 16), (11 / 32), (29 / 32), (15 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (21 / 64) globalCoverNode07842 globalCoverNode07851

theorem globalCoverNode07853 : (⟨(5 / 16), (11 / 32), (7 / 8), (15 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (29 / 32) globalCoverNode07833 globalCoverNode07852

theorem globalCoverNode07854 : (⟨(11 / 32), (23 / 64), (7 / 8), (57 / 64)⟩ : Rectangle).Covered :=
  globalBox3931 globalRepelling1809

theorem globalCoverNode07855 : (⟨(11 / 32), (23 / 64), (57 / 64), (29 / 32)⟩ : Rectangle).Covered :=
  globalBox3932 globalRepelling1810

theorem globalCoverNode07856 : (⟨(11 / 32), (23 / 64), (7 / 8), (29 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (57 / 64) globalCoverNode07854 globalCoverNode07855

theorem globalCoverNode07857 : (⟨(23 / 64), (3 / 8), (7 / 8), (57 / 64)⟩ : Rectangle).Covered :=
  globalBox3933 globalRepelling1811

theorem globalCoverNode07858 : (⟨(23 / 64), (3 / 8), (57 / 64), (29 / 32)⟩ : Rectangle).Covered :=
  globalBox3934 globalRepelling1812

theorem globalCoverNode07859 : (⟨(23 / 64), (3 / 8), (7 / 8), (29 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (57 / 64) globalCoverNode07857 globalCoverNode07858

theorem globalCoverNode07860 : (⟨(11 / 32), (3 / 8), (7 / 8), (29 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (23 / 64) globalCoverNode07856 globalCoverNode07859

theorem globalCoverNode07861 : (⟨(11 / 32), (23 / 64), (29 / 32), (59 / 64)⟩ : Rectangle).Covered :=
  globalBox3935 globalRepelling1813

theorem globalCoverNode07862 : (⟨(11 / 32), (23 / 64), (59 / 64), (15 / 16)⟩ : Rectangle).Covered :=
  globalBox3936 globalRepelling1814

theorem globalCoverNode07863 : (⟨(11 / 32), (23 / 64), (29 / 32), (15 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (59 / 64) globalCoverNode07861 globalCoverNode07862

theorem globalCoverNode07864 : (⟨(23 / 64), (3 / 8), (29 / 32), (59 / 64)⟩ : Rectangle).Covered :=
  globalBox3937 globalRepelling1815

theorem globalCoverNode07865 : (⟨(23 / 64), (3 / 8), (59 / 64), (15 / 16)⟩ : Rectangle).Covered :=
  globalBox3938 globalRepelling1816

theorem globalCoverNode07866 : (⟨(23 / 64), (3 / 8), (29 / 32), (15 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (59 / 64) globalCoverNode07864 globalCoverNode07865

theorem globalCoverNode07867 : (⟨(11 / 32), (3 / 8), (29 / 32), (15 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (23 / 64) globalCoverNode07863 globalCoverNode07866

theorem globalCoverNode07868 : (⟨(11 / 32), (3 / 8), (7 / 8), (15 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (29 / 32) globalCoverNode07860 globalCoverNode07867

theorem globalCoverNode07869 : (⟨(5 / 16), (3 / 8), (7 / 8), (15 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (11 / 32) globalCoverNode07853 globalCoverNode07868

theorem globalCoverNode07870 : (⟨(5 / 16), (21 / 64), (15 / 16), (61 / 64)⟩ : Rectangle).Covered :=
  globalBox3939 globalRepelling1817

theorem globalCoverNode07871 : (⟨(5 / 16), (21 / 64), (61 / 64), (31 / 32)⟩ : Rectangle).Covered :=
  globalBox3940 globalRepelling1818

theorem globalCoverNode07872 : (⟨(5 / 16), (21 / 64), (15 / 16), (31 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (61 / 64) globalCoverNode07870 globalCoverNode07871

theorem globalCoverNode07873 : (⟨(21 / 64), (11 / 32), (15 / 16), (61 / 64)⟩ : Rectangle).Covered :=
  globalBox3941 globalRepelling1819

theorem globalCoverNode07874 : (⟨(21 / 64), (11 / 32), (61 / 64), (31 / 32)⟩ : Rectangle).Covered :=
  globalBox3942 globalRepelling1820

theorem globalCoverNode07875 : (⟨(21 / 64), (11 / 32), (15 / 16), (31 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (61 / 64) globalCoverNode07873 globalCoverNode07874

theorem globalCoverNode07876 : (⟨(5 / 16), (11 / 32), (15 / 16), (31 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (21 / 64) globalCoverNode07872 globalCoverNode07875

theorem globalCoverNode07877 : (⟨(5 / 16), (11 / 32), (31 / 32), 1⟩ : Rectangle).Covered :=
  globalBox3943 globalRepelling1821

theorem globalCoverNode07878 : (⟨(5 / 16), (11 / 32), (15 / 16), 1⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (31 / 32) globalCoverNode07876 globalCoverNode07877

theorem globalCoverNode07879 : (⟨(11 / 32), (23 / 64), (15 / 16), (61 / 64)⟩ : Rectangle).Covered :=
  globalBox3944 globalRepelling1822

theorem globalCoverNode07880 : (⟨(11 / 32), (23 / 64), (61 / 64), (31 / 32)⟩ : Rectangle).Covered :=
  globalBox3945 globalRepelling1823

theorem globalCoverNode07881 : (⟨(11 / 32), (23 / 64), (15 / 16), (31 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (61 / 64) globalCoverNode07879 globalCoverNode07880

theorem globalCoverNode07882 : (⟨(23 / 64), (3 / 8), (15 / 16), (61 / 64)⟩ : Rectangle).Covered :=
  globalBox3946 globalRepelling1824

theorem globalCoverNode07883 : (⟨(23 / 64), (3 / 8), (61 / 64), (31 / 32)⟩ : Rectangle).Covered :=
  globalBox3947 globalRepelling1825

theorem globalCoverNode07884 : (⟨(23 / 64), (3 / 8), (15 / 16), (31 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (61 / 64) globalCoverNode07882 globalCoverNode07883

theorem globalCoverNode07885 : (⟨(11 / 32), (3 / 8), (15 / 16), (31 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (23 / 64) globalCoverNode07881 globalCoverNode07884

theorem globalCoverNode07886 : (⟨(11 / 32), (3 / 8), (31 / 32), 1⟩ : Rectangle).Covered :=
  globalBox3948 globalRepelling1826

theorem globalCoverNode07887 : (⟨(11 / 32), (3 / 8), (15 / 16), 1⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (31 / 32) globalCoverNode07885 globalCoverNode07886

theorem globalCoverNode07888 : (⟨(5 / 16), (3 / 8), (15 / 16), 1⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (11 / 32) globalCoverNode07878 globalCoverNode07887

theorem globalCoverNode07889 : (⟨(5 / 16), (3 / 8), (7 / 8), 1⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (15 / 16) globalCoverNode07869 globalCoverNode07888

theorem globalCoverNode07890 : (⟨(1 / 4), (3 / 8), (7 / 8), 1⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (5 / 16) globalCoverNode07742 globalCoverNode07889

theorem globalCoverNode07891 : (⟨(1 / 4), (3 / 8), (3 / 4), 1⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7 / 8) globalCoverNode07647 globalCoverNode07890

theorem globalCoverNode07892 : (⟨(3 / 8), (7 / 16), (3 / 4), (13 / 16)⟩ : Rectangle).Covered :=
  globalBox3949 globalRepelling1827

theorem globalCoverNode07893 : (⟨(3 / 8), (7 / 16), (13 / 16), (7 / 8)⟩ : Rectangle).Covered :=
  globalBox3950 globalRepelling1828

theorem globalCoverNode07894 : (⟨(3 / 8), (7 / 16), (3 / 4), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (13 / 16) globalCoverNode07892 globalCoverNode07893

theorem globalCoverNode07895 : (⟨(7 / 16), (1 / 2), (3 / 4), (13 / 16)⟩ : Rectangle).Covered :=
  globalBox3951 globalRepelling1829

theorem globalCoverNode07896 : (⟨(7 / 16), (1 / 2), (13 / 16), (7 / 8)⟩ : Rectangle).Covered :=
  globalBox3952 globalRepelling1830

theorem globalCoverNode07897 : (⟨(7 / 16), (1 / 2), (3 / 4), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (13 / 16) globalCoverNode07895 globalCoverNode07896

theorem globalCoverNode07898 : (⟨(3 / 8), (1 / 2), (3 / 4), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (7 / 16) globalCoverNode07894 globalCoverNode07897

theorem globalCoverNode07899 : (⟨(3 / 8), (13 / 32), (7 / 8), (29 / 32)⟩ : Rectangle).Covered :=
  globalBox3953 globalRepelling1831

theorem globalCoverNode07900 : (⟨(3 / 8), (13 / 32), (29 / 32), (15 / 16)⟩ : Rectangle).Covered :=
  globalBox3954 globalRepelling1832

theorem globalCoverNode07901 : (⟨(3 / 8), (13 / 32), (7 / 8), (15 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (29 / 32) globalCoverNode07899 globalCoverNode07900

theorem globalCoverNode07902 : (⟨(13 / 32), (7 / 16), (7 / 8), (29 / 32)⟩ : Rectangle).Covered :=
  globalBox3955 globalRepelling1833

theorem globalCoverNode07903 : (⟨(13 / 32), (7 / 16), (29 / 32), (15 / 16)⟩ : Rectangle).Covered :=
  globalBox3956 globalRepelling1834

theorem globalCoverNode07904 : (⟨(13 / 32), (7 / 16), (7 / 8), (15 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (29 / 32) globalCoverNode07902 globalCoverNode07903

theorem globalCoverNode07905 : (⟨(3 / 8), (7 / 16), (7 / 8), (15 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (13 / 32) globalCoverNode07901 globalCoverNode07904

theorem globalCoverNode07906 : (⟨(3 / 8), (13 / 32), (15 / 16), (31 / 32)⟩ : Rectangle).Covered :=
  globalBox3957 globalRepelling1835

theorem globalCoverNode07907 : (⟨(3 / 8), (13 / 32), (31 / 32), 1⟩ : Rectangle).Covered :=
  globalBox3958 globalRepelling1836

theorem globalCoverNode07908 : (⟨(3 / 8), (13 / 32), (15 / 16), 1⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (31 / 32) globalCoverNode07906 globalCoverNode07907

theorem globalCoverNode07909 : (⟨(13 / 32), (7 / 16), (15 / 16), (31 / 32)⟩ : Rectangle).Covered :=
  globalBox3959 globalRepelling1837

theorem globalCoverNode07910 : (⟨(13 / 32), (7 / 16), (31 / 32), 1⟩ : Rectangle).Covered :=
  globalBox3960 globalRepelling1838

theorem globalCoverNode07911 : (⟨(13 / 32), (7 / 16), (15 / 16), 1⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (31 / 32) globalCoverNode07909 globalCoverNode07910

theorem globalCoverNode07912 : (⟨(3 / 8), (7 / 16), (15 / 16), 1⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (13 / 32) globalCoverNode07908 globalCoverNode07911

theorem globalCoverNode07913 : (⟨(3 / 8), (7 / 16), (7 / 8), 1⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (15 / 16) globalCoverNode07905 globalCoverNode07912

theorem globalCoverNode07914 : (⟨(7 / 16), (1 / 2), (7 / 8), (15 / 16)⟩ : Rectangle).Covered :=
  globalBox3961 globalRepelling1839

theorem globalCoverNode07915 : (⟨(7 / 16), (1 / 2), (15 / 16), 1⟩ : Rectangle).Covered :=
  globalBox3962 globalRepelling1840

theorem globalCoverNode07916 : (⟨(7 / 16), (1 / 2), (7 / 8), 1⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (15 / 16) globalCoverNode07914 globalCoverNode07915

theorem globalCoverNode07917 : (⟨(3 / 8), (1 / 2), (7 / 8), 1⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (7 / 16) globalCoverNode07913 globalCoverNode07916

theorem globalCoverNode07918 : (⟨(3 / 8), (1 / 2), (3 / 4), 1⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7 / 8) globalCoverNode07898 globalCoverNode07917

theorem globalCoverNode07919 : (⟨(1 / 4), (1 / 2), (3 / 4), 1⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (3 / 8) globalCoverNode07891 globalCoverNode07918

theorem globalCoverNode07920 : (⟨(1 / 4), (1 / 2), (1 / 2), 1⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 4) globalCoverNode06034 globalCoverNode07919

theorem globalCoverNode07921 : (⟨0, (1 / 2), (1 / 2), 1⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1 / 4) globalCoverNode06021 globalCoverNode07920

theorem globalCoverNode07922 : (⟨0, (1 / 2), 0, 1⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 2) globalCoverNode05878 globalCoverNode07921

theorem globalCoverNode07923 : (⟨(1 / 2), (3 / 4), 0, (1 / 4)⟩ : Rectangle).Covered :=
  globalBox3963 globalRepelling1841

theorem globalCoverNode07924 : (⟨(1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Rectangle).Covered :=
  globalBox3964 globalRepelling1842

theorem globalCoverNode07925 : (⟨(1 / 2), (3 / 4), 0, (1 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 4) globalCoverNode07923 globalCoverNode07924

theorem globalCoverNode07926 : (⟨(3 / 4), 1, 0, (1 / 4)⟩ : Rectangle).Covered :=
  globalBox3965 globalRepelling1843

theorem globalCoverNode07927 : (⟨(3 / 4), 1, (1 / 4), (1 / 2)⟩ : Rectangle).Covered :=
  globalBox3966 globalRepelling1844

theorem globalCoverNode07928 : (⟨(3 / 4), 1, 0, (1 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 4) globalCoverNode07926 globalCoverNode07927

theorem globalCoverNode07929 : (⟨(1 / 2), 1, 0, (1 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (3 / 4) globalCoverNode07925 globalCoverNode07928

theorem globalCoverNode07930 : (⟨(1 / 2), (3 / 4), (1 / 2), (3 / 4)⟩ : Rectangle).Covered :=
  globalBox3967 globalRepelling1845

theorem globalCoverNode07931 : (⟨(1 / 2), (5 / 8), (3 / 4), (7 / 8)⟩ : Rectangle).Covered :=
  globalBox3968 globalRepelling1846

theorem globalCoverNode07932 : (⟨(1 / 2), (5 / 8), (7 / 8), 1⟩ : Rectangle).Covered :=
  globalBox3969 globalRepelling1847

theorem globalCoverNode07933 : (⟨(1 / 2), (5 / 8), (3 / 4), 1⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7 / 8) globalCoverNode07931 globalCoverNode07932

theorem globalCoverNode07934 : (⟨(5 / 8), (3 / 4), (3 / 4), (7 / 8)⟩ : Rectangle).Covered :=
  globalBox3970 globalRepelling1848

theorem globalCoverNode07935 : (⟨(5 / 8), (3 / 4), (7 / 8), 1⟩ : Rectangle).Covered :=
  globalBox3971 globalRepelling1849

end Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalParameterCover
