import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalBoxBatch027
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalBoxBatch028
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalEscapeBatch013
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalRepellingBatch0204
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalRepellingBatch0205
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalRepellingBatch0206
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalRepellingBatch0207
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalRepellingBatch0208
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalRepellingBatch0209
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalRepellingBatch0210
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalRepellingBatch0211
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalRepellingBatch0212
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.RegionGlue024
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.RegionGlue025
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.RegionGlue026

open Submission.Obl.attachment_periodic_access_height
open Complex Set Filter Topology Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalParameterCover

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalCoverNode06912 : (⟨(5085 / 16384), (2543 / 8192), (7039 / 8192), (55 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (14079 / 16384) globalCoverNode06910 globalCoverNode06911

theorem globalCoverNode06913 : (⟨(1271 / 4096), (2543 / 8192), (7039 / 8192), (55 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (5085 / 16384) globalCoverNode06909 globalCoverNode06912

theorem globalCoverNode06914 : (⟨(1271 / 4096), (2543 / 8192), (3519 / 4096), (55 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7039 / 8192) globalCoverNode06906 globalCoverNode06913

theorem globalCoverNode06915 : (⟨(2543 / 8192), (159 / 512), (3519 / 4096), (7039 / 8192)⟩ : Rectangle).Covered :=
  globalBox3468 globalRepelling1635

theorem globalCoverNode06916 : (⟨(2543 / 8192), (159 / 512), (7039 / 8192), (55 / 64)⟩ : Rectangle).Covered :=
  globalBox3469 globalRepelling1636

theorem globalCoverNode06917 : (⟨(2543 / 8192), (159 / 512), (3519 / 4096), (55 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7039 / 8192) globalCoverNode06915 globalCoverNode06916

theorem globalCoverNode06918 : (⟨(1271 / 4096), (159 / 512), (3519 / 4096), (55 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (2543 / 8192) globalCoverNode06914 globalCoverNode06917

theorem globalCoverNode06919 : (⟨(1271 / 4096), (159 / 512), (1759 / 2048), (55 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3519 / 4096) globalCoverNode06899 globalCoverNode06918

theorem globalCoverNode06920 : (⟨(635 / 2048), (159 / 512), (1759 / 2048), (55 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1271 / 4096) globalCoverNode06892 globalCoverNode06919

theorem globalCoverNode06921 : (⟨(635 / 2048), (159 / 512), (879 / 1024), (55 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1759 / 2048) globalCoverNode06835 globalCoverNode06920

theorem globalCoverNode06922 : (⟨(317 / 1024), (159 / 512), (879 / 1024), (55 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (635 / 2048) globalCoverNode06810 globalCoverNode06921

theorem globalCoverNode06923 : (⟨(317 / 1024), (159 / 512), (439 / 512), (55 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (879 / 1024) globalCoverNode06687 globalCoverNode06922

theorem globalCoverNode06924 : (⟨(79 / 256), (159 / 512), (439 / 512), (55 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (317 / 1024) globalCoverNode06472 globalCoverNode06923

theorem globalCoverNode06925 : (⟨(79 / 256), (159 / 512), (219 / 256), (55 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (439 / 512) globalCoverNode06417 globalCoverNode06924

theorem globalCoverNode06926 : (⟨(159 / 512), (5 / 16), (219 / 256), (439 / 512)⟩ : Rectangle).Covered :=
  globalBox3470 globalRepelling1637

theorem globalCoverNode06927 : (⟨(159 / 512), (319 / 1024), (439 / 512), (879 / 1024)⟩ : Rectangle).Covered :=
  globalBox3471 globalRepelling1638

theorem globalCoverNode06928 : (⟨(159 / 512), (637 / 2048), (879 / 1024), (1759 / 2048)⟩ : Rectangle).Covered :=
  globalBox3472 globalRepelling1639

theorem globalCoverNode06929 : (⟨(159 / 512), (1273 / 4096), (1759 / 2048), (3519 / 4096)⟩ : Rectangle).Covered :=
  globalBox3473 globalRepelling1640

theorem globalCoverNode06930 : (⟨(159 / 512), (1273 / 4096), (3519 / 4096), (55 / 64)⟩ : Rectangle).Covered :=
  globalBox3474 globalRepelling1641

theorem globalCoverNode06931 : (⟨(159 / 512), (1273 / 4096), (1759 / 2048), (55 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3519 / 4096) globalCoverNode06929 globalCoverNode06930

theorem globalCoverNode06932 : (⟨(1273 / 4096), (637 / 2048), (1759 / 2048), (3519 / 4096)⟩ : Rectangle).Covered :=
  globalBox3475 globalRepelling1642

theorem globalCoverNode06933 : (⟨(1273 / 4096), (637 / 2048), (3519 / 4096), (55 / 64)⟩ : Rectangle).Covered :=
  globalBox3476 globalRepelling1643

theorem globalCoverNode06934 : (⟨(1273 / 4096), (637 / 2048), (1759 / 2048), (55 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3519 / 4096) globalCoverNode06932 globalCoverNode06933

theorem globalCoverNode06935 : (⟨(159 / 512), (637 / 2048), (1759 / 2048), (55 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1273 / 4096) globalCoverNode06931 globalCoverNode06934

theorem globalCoverNode06936 : (⟨(159 / 512), (637 / 2048), (879 / 1024), (55 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1759 / 2048) globalCoverNode06928 globalCoverNode06935

theorem globalCoverNode06937 : (⟨(637 / 2048), (319 / 1024), (879 / 1024), (1759 / 2048)⟩ : Rectangle).Covered :=
  globalBox3477 globalRepelling1644

theorem globalCoverNode06938 : (⟨(637 / 2048), (319 / 1024), (1759 / 2048), (55 / 64)⟩ : Rectangle).Covered :=
  globalBox3478 globalRepelling1645

theorem globalCoverNode06939 : (⟨(637 / 2048), (319 / 1024), (879 / 1024), (55 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1759 / 2048) globalCoverNode06937 globalCoverNode06938

theorem globalCoverNode06940 : (⟨(159 / 512), (319 / 1024), (879 / 1024), (55 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (637 / 2048) globalCoverNode06936 globalCoverNode06939

theorem globalCoverNode06941 : (⟨(159 / 512), (319 / 1024), (439 / 512), (55 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (879 / 1024) globalCoverNode06927 globalCoverNode06940

theorem globalCoverNode06942 : (⟨(319 / 1024), (5 / 16), (439 / 512), (879 / 1024)⟩ : Rectangle).Covered :=
  globalBox3479 globalRepelling1646

theorem globalCoverNode06943 : (⟨(319 / 1024), (5 / 16), (879 / 1024), (55 / 64)⟩ : Rectangle).Covered :=
  globalBox3480 globalRepelling1647

theorem globalCoverNode06944 : (⟨(319 / 1024), (5 / 16), (439 / 512), (55 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (879 / 1024) globalCoverNode06942 globalCoverNode06943

theorem globalCoverNode06945 : (⟨(159 / 512), (5 / 16), (439 / 512), (55 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (319 / 1024) globalCoverNode06941 globalCoverNode06944

theorem globalCoverNode06946 : (⟨(159 / 512), (5 / 16), (219 / 256), (55 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (439 / 512) globalCoverNode06926 globalCoverNode06945

theorem globalCoverNode06947 : (⟨(79 / 256), (5 / 16), (219 / 256), (55 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (159 / 512) globalCoverNode06925 globalCoverNode06946

theorem globalCoverNode06948 : (⟨(79 / 256), (5 / 16), (109 / 128), (55 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (219 / 256) globalCoverNode06274 globalCoverNode06947

theorem globalCoverNode06949 : (⟨(39 / 128), (5 / 16), (109 / 128), (55 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (79 / 256) globalCoverNode06267 globalCoverNode06948

theorem globalCoverNode06950 : (⟨(39 / 128), (5 / 16), (27 / 32), (55 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (109 / 128) globalCoverNode06186 globalCoverNode06949

theorem globalCoverNode06951 : (⟨(19 / 64), (5 / 16), (27 / 32), (55 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (39 / 128) globalCoverNode06173 globalCoverNode06950

theorem globalCoverNode06952 : (⟨(19 / 64), (77 / 256), (55 / 64), (221 / 256)⟩ : Rectangle).Covered :=
  globalBox3481 globalRepelling1648

theorem globalCoverNode06953 : (⟨(19 / 64), (77 / 256), (221 / 256), (111 / 128)⟩ : Rectangle).Covered :=
  globalBox3482 globalEscape1706

theorem globalCoverNode06954 : (⟨(19 / 64), (77 / 256), (55 / 64), (111 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (221 / 256) globalCoverNode06952 globalCoverNode06953

theorem globalCoverNode06955 : (⟨(77 / 256), (39 / 128), (55 / 64), (221 / 256)⟩ : Rectangle).Covered :=
  globalBox3483 globalRepelling1649

theorem globalCoverNode06956 : (⟨(77 / 256), (39 / 128), (221 / 256), (111 / 128)⟩ : Rectangle).Covered :=
  globalBox3484 globalRepelling1650

theorem globalCoverNode06957 : (⟨(77 / 256), (39 / 128), (55 / 64), (111 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (221 / 256) globalCoverNode06955 globalCoverNode06956

theorem globalCoverNode06958 : (⟨(19 / 64), (39 / 128), (55 / 64), (111 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (77 / 256) globalCoverNode06954 globalCoverNode06957

theorem globalCoverNode06959 : (⟨(19 / 64), (77 / 256), (111 / 128), (223 / 256)⟩ : Rectangle).Covered :=
  globalBox3485 globalEscape1707

theorem globalCoverNode06960 : (⟨(19 / 64), (77 / 256), (223 / 256), (7 / 8)⟩ : Rectangle).Covered :=
  globalBox3486 globalEscape1708

theorem globalCoverNode06961 : (⟨(19 / 64), (77 / 256), (111 / 128), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (223 / 256) globalCoverNode06959 globalCoverNode06960

theorem globalCoverNode06962 : (⟨(77 / 256), (39 / 128), (111 / 128), (223 / 256)⟩ : Rectangle).Covered :=
  globalBox3487 globalEscape1709

theorem globalCoverNode06963 : (⟨(77 / 256), (39 / 128), (223 / 256), (7 / 8)⟩ : Rectangle).Covered :=
  globalBox3488 globalEscape1710

theorem globalCoverNode06964 : (⟨(77 / 256), (39 / 128), (111 / 128), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (223 / 256) globalCoverNode06962 globalCoverNode06963

theorem globalCoverNode06965 : (⟨(19 / 64), (39 / 128), (111 / 128), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (77 / 256) globalCoverNode06961 globalCoverNode06964

theorem globalCoverNode06966 : (⟨(19 / 64), (39 / 128), (55 / 64), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (111 / 128) globalCoverNode06958 globalCoverNode06965

theorem globalCoverNode06967 : (⟨(39 / 128), (157 / 512), (55 / 64), (441 / 512)⟩ : Rectangle).Covered :=
  globalBox3489 globalRepelling1651

theorem globalCoverNode06968 : (⟨(39 / 128), (157 / 512), (441 / 512), (221 / 256)⟩ : Rectangle).Covered :=
  globalBox3490 globalRepelling1652

theorem globalCoverNode06969 : (⟨(39 / 128), (157 / 512), (55 / 64), (221 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (441 / 512) globalCoverNode06967 globalCoverNode06968

theorem globalCoverNode06970 : (⟨(157 / 512), (79 / 256), (55 / 64), (441 / 512)⟩ : Rectangle).Covered :=
  globalBox3491 globalRepelling1653

theorem globalCoverNode06971 : (⟨(157 / 512), (79 / 256), (441 / 512), (221 / 256)⟩ : Rectangle).Covered :=
  globalBox3492 globalRepelling1654

theorem globalCoverNode06972 : (⟨(157 / 512), (79 / 256), (55 / 64), (221 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (441 / 512) globalCoverNode06970 globalCoverNode06971

theorem globalCoverNode06973 : (⟨(39 / 128), (79 / 256), (55 / 64), (221 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (157 / 512) globalCoverNode06969 globalCoverNode06972

theorem globalCoverNode06974 : (⟨(39 / 128), (157 / 512), (221 / 256), (443 / 512)⟩ : Rectangle).Covered :=
  globalBox3493 globalEscape1711

theorem globalCoverNode06975 : (⟨(39 / 128), (157 / 512), (443 / 512), (111 / 128)⟩ : Rectangle).Covered :=
  globalBox3494 globalEscape1712

theorem globalCoverNode06976 : (⟨(39 / 128), (157 / 512), (221 / 256), (111 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (443 / 512) globalCoverNode06974 globalCoverNode06975

theorem globalCoverNode06977 : (⟨(157 / 512), (79 / 256), (221 / 256), (443 / 512)⟩ : Rectangle).Covered :=
  globalBox3495 globalRepelling1655

theorem globalCoverNode06978 : (⟨(157 / 512), (79 / 256), (443 / 512), (111 / 128)⟩ : Rectangle).Covered :=
  globalBox3496 globalEscape1713

theorem globalCoverNode06979 : (⟨(157 / 512), (79 / 256), (221 / 256), (111 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (443 / 512) globalCoverNode06977 globalCoverNode06978

theorem globalCoverNode06980 : (⟨(39 / 128), (79 / 256), (221 / 256), (111 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (157 / 512) globalCoverNode06976 globalCoverNode06979

theorem globalCoverNode06981 : (⟨(39 / 128), (79 / 256), (55 / 64), (111 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (221 / 256) globalCoverNode06973 globalCoverNode06980

theorem globalCoverNode06982 : (⟨(79 / 256), (317 / 1024), (55 / 64), (881 / 1024)⟩ : Rectangle).Covered :=
  globalBox3497 globalRepelling1656

theorem globalCoverNode06983 : (⟨(79 / 256), (317 / 1024), (881 / 1024), (441 / 512)⟩ : Rectangle).Covered :=
  globalBox3498 globalRepelling1657

theorem globalCoverNode06984 : (⟨(79 / 256), (317 / 1024), (55 / 64), (441 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (881 / 1024) globalCoverNode06982 globalCoverNode06983

theorem globalCoverNode06985 : (⟨(317 / 1024), (635 / 2048), (55 / 64), (1761 / 2048)⟩ : Rectangle).Covered :=
  globalBox3499 globalRepelling1658

theorem globalCoverNode06986 : (⟨(317 / 1024), (635 / 2048), (1761 / 2048), (881 / 1024)⟩ : Rectangle).Covered :=
  globalBox3500 globalRepelling1659

theorem globalCoverNode06987 : (⟨(317 / 1024), (635 / 2048), (55 / 64), (881 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1761 / 2048) globalCoverNode06985 globalCoverNode06986

theorem globalCoverNode06988 : (⟨(635 / 2048), (2541 / 8192), (55 / 64), (7041 / 8192)⟩ : Rectangle).Covered :=
  globalBox3501 globalRepelling1660

theorem globalCoverNode06989 : (⟨(635 / 2048), (2541 / 8192), (7041 / 8192), (3521 / 4096)⟩ : Rectangle).Covered :=
  globalBox3502 globalRepelling1661

theorem globalCoverNode06990 : (⟨(635 / 2048), (2541 / 8192), (55 / 64), (3521 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7041 / 8192) globalCoverNode06988 globalCoverNode06989

theorem globalCoverNode06991 : (⟨(2541 / 8192), (5083 / 16384), (55 / 64), (14081 / 16384)⟩ : Rectangle).Covered :=
  globalBox3503 globalEscape1714

theorem globalCoverNode06992 : (⟨(2541 / 8192), (5083 / 16384), (14081 / 16384), (7041 / 8192)⟩ : Rectangle).Covered :=
  globalBox3504 globalEscape1715

theorem globalCoverNode06993 : (⟨(2541 / 8192), (5083 / 16384), (55 / 64), (7041 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (14081 / 16384) globalCoverNode06991 globalCoverNode06992

theorem globalCoverNode06994 : (⟨(5083 / 16384), (1271 / 4096), (55 / 64), (14081 / 16384)⟩ : Rectangle).Covered :=
  globalBox3505 globalEscape1716

theorem globalCoverNode06995 : (⟨(5083 / 16384), (1271 / 4096), (14081 / 16384), (7041 / 8192)⟩ : Rectangle).Covered :=
  globalBox3506 globalEscape1717

theorem globalCoverNode06996 : (⟨(5083 / 16384), (1271 / 4096), (55 / 64), (7041 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (14081 / 16384) globalCoverNode06994 globalCoverNode06995

theorem globalCoverNode06997 : (⟨(2541 / 8192), (1271 / 4096), (55 / 64), (7041 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (5083 / 16384) globalCoverNode06993 globalCoverNode06996

theorem globalCoverNode06998 : (⟨(2541 / 8192), (1271 / 4096), (7041 / 8192), (3521 / 4096)⟩ : Rectangle).Covered :=
  globalBox3507 globalRepelling1662

theorem globalCoverNode06999 : (⟨(2541 / 8192), (1271 / 4096), (55 / 64), (3521 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7041 / 8192) globalCoverNode06997 globalCoverNode06998

theorem globalCoverNode07000 : (⟨(635 / 2048), (1271 / 4096), (55 / 64), (3521 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (2541 / 8192) globalCoverNode06990 globalCoverNode06999

theorem globalCoverNode07001 : (⟨(635 / 2048), (1271 / 4096), (3521 / 4096), (1761 / 2048)⟩ : Rectangle).Covered :=
  globalBox3508 globalRepelling1663

theorem globalCoverNode07002 : (⟨(635 / 2048), (1271 / 4096), (55 / 64), (1761 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3521 / 4096) globalCoverNode07000 globalCoverNode07001

theorem globalCoverNode07003 : (⟨(1271 / 4096), (5085 / 16384), (55 / 64), (14081 / 16384)⟩ : Rectangle).Covered :=
  globalBox3509 globalEscape1718

theorem globalCoverNode07004 : (⟨(1271 / 4096), (5085 / 16384), (14081 / 16384), (7041 / 8192)⟩ : Rectangle).Covered :=
  globalBox3510 globalEscape1719

theorem globalCoverNode07005 : (⟨(1271 / 4096), (5085 / 16384), (55 / 64), (7041 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (14081 / 16384) globalCoverNode07003 globalCoverNode07004

theorem globalCoverNode07006 : (⟨(5085 / 16384), (2543 / 8192), (55 / 64), (14081 / 16384)⟩ : Rectangle).Covered :=
  globalBox3511 globalEscape1720

theorem globalCoverNode07007 : (⟨(5085 / 16384), (2543 / 8192), (14081 / 16384), (7041 / 8192)⟩ : Rectangle).Covered :=
  globalBox3512 globalEscape1721

theorem globalCoverNode07008 : (⟨(5085 / 16384), (2543 / 8192), (55 / 64), (7041 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (14081 / 16384) globalCoverNode07006 globalCoverNode07007

theorem globalCoverNode07009 : (⟨(1271 / 4096), (2543 / 8192), (55 / 64), (7041 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (5085 / 16384) globalCoverNode07005 globalCoverNode07008

theorem globalCoverNode07010 : (⟨(1271 / 4096), (5085 / 16384), (7041 / 8192), (3521 / 4096)⟩ : Rectangle).Covered :=
  globalBox3513 globalEscape1722

theorem globalCoverNode07011 : (⟨(5085 / 16384), (2543 / 8192), (7041 / 8192), (3521 / 4096)⟩ : Rectangle).Covered :=
  globalBox3514 globalEscape1723

theorem globalCoverNode07012 : (⟨(1271 / 4096), (2543 / 8192), (7041 / 8192), (3521 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (5085 / 16384) globalCoverNode07010 globalCoverNode07011

theorem globalCoverNode07013 : (⟨(1271 / 4096), (2543 / 8192), (55 / 64), (3521 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7041 / 8192) globalCoverNode07009 globalCoverNode07012

theorem globalCoverNode07014 : (⟨(2543 / 8192), (5087 / 16384), (55 / 64), (14081 / 16384)⟩ : Rectangle).Covered :=
  globalBox3515 globalEscape1724

theorem globalCoverNode07015 : (⟨(2543 / 8192), (5087 / 16384), (14081 / 16384), (7041 / 8192)⟩ : Rectangle).Covered :=
  globalBox3516 globalEscape1725

theorem globalCoverNode07016 : (⟨(2543 / 8192), (5087 / 16384), (55 / 64), (7041 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (14081 / 16384) globalCoverNode07014 globalCoverNode07015

theorem globalCoverNode07017 : (⟨(5087 / 16384), (159 / 512), (55 / 64), (14081 / 16384)⟩ : Rectangle).Covered :=
  globalBox3517 globalEscape1726

theorem globalCoverNode07018 : (⟨(5087 / 16384), (159 / 512), (14081 / 16384), (7041 / 8192)⟩ : Rectangle).Covered :=
  globalBox3518 globalEscape1727

theorem globalCoverNode07019 : (⟨(5087 / 16384), (159 / 512), (55 / 64), (7041 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (14081 / 16384) globalCoverNode07017 globalCoverNode07018

theorem globalCoverNode07020 : (⟨(2543 / 8192), (159 / 512), (55 / 64), (7041 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (5087 / 16384) globalCoverNode07016 globalCoverNode07019

theorem globalCoverNode07021 : (⟨(2543 / 8192), (5087 / 16384), (7041 / 8192), (3521 / 4096)⟩ : Rectangle).Covered :=
  globalBox3519 globalEscape1728

theorem globalCoverNode07022 : (⟨(5087 / 16384), (159 / 512), (7041 / 8192), (3521 / 4096)⟩ : Rectangle).Covered :=
  globalBox3520 globalEscape1729

theorem globalCoverNode07023 : (⟨(2543 / 8192), (159 / 512), (7041 / 8192), (3521 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (5087 / 16384) globalCoverNode07021 globalCoverNode07022

theorem globalCoverNode07024 : (⟨(2543 / 8192), (159 / 512), (55 / 64), (3521 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7041 / 8192) globalCoverNode07020 globalCoverNode07023

theorem globalCoverNode07025 : (⟨(1271 / 4096), (159 / 512), (55 / 64), (3521 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (2543 / 8192) globalCoverNode07013 globalCoverNode07024

theorem globalCoverNode07026 : (⟨(1271 / 4096), (2543 / 8192), (3521 / 4096), (7043 / 8192)⟩ : Rectangle).Covered :=
  globalBox3521 globalRepelling1664

theorem globalCoverNode07027 : (⟨(1271 / 4096), (2543 / 8192), (7043 / 8192), (1761 / 2048)⟩ : Rectangle).Covered :=
  globalBox3522 globalRepelling1665

theorem globalCoverNode07028 : (⟨(1271 / 4096), (2543 / 8192), (3521 / 4096), (1761 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7043 / 8192) globalCoverNode07026 globalCoverNode07027

theorem globalCoverNode07029 : (⟨(2543 / 8192), (5087 / 16384), (3521 / 4096), (7043 / 8192)⟩ : Rectangle).Covered :=
  globalBox3523 globalEscape1730

theorem globalCoverNode07030 : (⟨(5087 / 16384), (159 / 512), (3521 / 4096), (7043 / 8192)⟩ : Rectangle).Covered :=
  globalBox3524 globalEscape1731

theorem globalCoverNode07031 : (⟨(2543 / 8192), (159 / 512), (3521 / 4096), (7043 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (5087 / 16384) globalCoverNode07029 globalCoverNode07030

theorem globalCoverNode07032 : (⟨(2543 / 8192), (5087 / 16384), (7043 / 8192), (1761 / 2048)⟩ : Rectangle).Covered :=
  globalBox3525 globalEscape1732

theorem globalCoverNode07033 : (⟨(5087 / 16384), (159 / 512), (7043 / 8192), (1761 / 2048)⟩ : Rectangle).Covered :=
  globalBox3526 globalEscape1733

theorem globalCoverNode07034 : (⟨(2543 / 8192), (159 / 512), (7043 / 8192), (1761 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (5087 / 16384) globalCoverNode07032 globalCoverNode07033

theorem globalCoverNode07035 : (⟨(2543 / 8192), (159 / 512), (3521 / 4096), (1761 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7043 / 8192) globalCoverNode07031 globalCoverNode07034

theorem globalCoverNode07036 : (⟨(1271 / 4096), (159 / 512), (3521 / 4096), (1761 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (2543 / 8192) globalCoverNode07028 globalCoverNode07035

theorem globalCoverNode07037 : (⟨(1271 / 4096), (159 / 512), (55 / 64), (1761 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3521 / 4096) globalCoverNode07025 globalCoverNode07036

theorem globalCoverNode07038 : (⟨(635 / 2048), (159 / 512), (55 / 64), (1761 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1271 / 4096) globalCoverNode07002 globalCoverNode07037

theorem globalCoverNode07039 : (⟨(635 / 2048), (1271 / 4096), (1761 / 2048), (3523 / 4096)⟩ : Rectangle).Covered :=
  globalBox3527 globalRepelling1666

theorem globalCoverNode07040 : (⟨(635 / 2048), (1271 / 4096), (3523 / 4096), (881 / 1024)⟩ : Rectangle).Covered :=
  globalBox3528 globalRepelling1667

theorem globalCoverNode07041 : (⟨(635 / 2048), (1271 / 4096), (1761 / 2048), (881 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3523 / 4096) globalCoverNode07039 globalCoverNode07040

theorem globalCoverNode07042 : (⟨(1271 / 4096), (2543 / 8192), (1761 / 2048), (7045 / 8192)⟩ : Rectangle).Covered :=
  globalBox3529 globalRepelling1668

theorem globalCoverNode07043 : (⟨(1271 / 4096), (2543 / 8192), (7045 / 8192), (3523 / 4096)⟩ : Rectangle).Covered :=
  globalBox3530 globalRepelling1669

theorem globalCoverNode07044 : (⟨(1271 / 4096), (2543 / 8192), (1761 / 2048), (3523 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7045 / 8192) globalCoverNode07042 globalCoverNode07043

theorem globalCoverNode07045 : (⟨(2543 / 8192), (159 / 512), (1761 / 2048), (7045 / 8192)⟩ : Rectangle).Covered :=
  globalBox3531 globalRepelling1670

theorem globalCoverNode07046 : (⟨(2543 / 8192), (159 / 512), (7045 / 8192), (3523 / 4096)⟩ : Rectangle).Covered :=
  globalBox3532 globalRepelling1671

theorem globalCoverNode07047 : (⟨(2543 / 8192), (159 / 512), (1761 / 2048), (3523 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7045 / 8192) globalCoverNode07045 globalCoverNode07046

theorem globalCoverNode07048 : (⟨(1271 / 4096), (159 / 512), (1761 / 2048), (3523 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (2543 / 8192) globalCoverNode07044 globalCoverNode07047

theorem globalCoverNode07049 : (⟨(1271 / 4096), (159 / 512), (3523 / 4096), (881 / 1024)⟩ : Rectangle).Covered :=
  globalBox3533 globalRepelling1672

theorem globalCoverNode07050 : (⟨(1271 / 4096), (159 / 512), (1761 / 2048), (881 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3523 / 4096) globalCoverNode07048 globalCoverNode07049

theorem globalCoverNode07051 : (⟨(635 / 2048), (159 / 512), (1761 / 2048), (881 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1271 / 4096) globalCoverNode07041 globalCoverNode07050

theorem globalCoverNode07052 : (⟨(635 / 2048), (159 / 512), (55 / 64), (881 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1761 / 2048) globalCoverNode07038 globalCoverNode07051

theorem globalCoverNode07053 : (⟨(317 / 1024), (159 / 512), (55 / 64), (881 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (635 / 2048) globalCoverNode06987 globalCoverNode07052

theorem globalCoverNode07054 : (⟨(317 / 1024), (635 / 2048), (881 / 1024), (1763 / 2048)⟩ : Rectangle).Covered :=
  globalBox3534 globalRepelling1673

theorem globalCoverNode07055 : (⟨(317 / 1024), (635 / 2048), (1763 / 2048), (441 / 512)⟩ : Rectangle).Covered :=
  globalBox3535 globalRepelling1674

theorem globalCoverNode07056 : (⟨(317 / 1024), (635 / 2048), (881 / 1024), (441 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1763 / 2048) globalCoverNode07054 globalCoverNode07055

theorem globalCoverNode07057 : (⟨(635 / 2048), (159 / 512), (881 / 1024), (1763 / 2048)⟩ : Rectangle).Covered :=
  globalBox3536 globalRepelling1675

theorem globalCoverNode07058 : (⟨(635 / 2048), (159 / 512), (1763 / 2048), (441 / 512)⟩ : Rectangle).Covered :=
  globalBox3537 globalRepelling1676

theorem globalCoverNode07059 : (⟨(635 / 2048), (159 / 512), (881 / 1024), (441 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1763 / 2048) globalCoverNode07057 globalCoverNode07058

theorem globalCoverNode07060 : (⟨(317 / 1024), (159 / 512), (881 / 1024), (441 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (635 / 2048) globalCoverNode07056 globalCoverNode07059

theorem globalCoverNode07061 : (⟨(317 / 1024), (159 / 512), (55 / 64), (441 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (881 / 1024) globalCoverNode07053 globalCoverNode07060

theorem globalCoverNode07062 : (⟨(79 / 256), (159 / 512), (55 / 64), (441 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (317 / 1024) globalCoverNode06984 globalCoverNode07061

theorem globalCoverNode07063 : (⟨(79 / 256), (317 / 1024), (441 / 512), (883 / 1024)⟩ : Rectangle).Covered :=
  globalBox3538 globalRepelling1677

theorem globalCoverNode07064 : (⟨(79 / 256), (317 / 1024), (883 / 1024), (221 / 256)⟩ : Rectangle).Covered :=
  globalBox3539 globalRepelling1678

theorem globalCoverNode07065 : (⟨(79 / 256), (317 / 1024), (441 / 512), (221 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (883 / 1024) globalCoverNode07063 globalCoverNode07064

theorem globalCoverNode07066 : (⟨(317 / 1024), (159 / 512), (441 / 512), (883 / 1024)⟩ : Rectangle).Covered :=
  globalBox3540 globalRepelling1679

theorem globalCoverNode07067 : (⟨(317 / 1024), (159 / 512), (883 / 1024), (221 / 256)⟩ : Rectangle).Covered :=
  globalBox3541 globalRepelling1680

theorem globalCoverNode07068 : (⟨(317 / 1024), (159 / 512), (441 / 512), (221 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (883 / 1024) globalCoverNode07066 globalCoverNode07067

theorem globalCoverNode07069 : (⟨(79 / 256), (159 / 512), (441 / 512), (221 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (317 / 1024) globalCoverNode07065 globalCoverNode07068

theorem globalCoverNode07070 : (⟨(79 / 256), (159 / 512), (55 / 64), (221 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (441 / 512) globalCoverNode07062 globalCoverNode07069

theorem globalCoverNode07071 : (⟨(159 / 512), (2545 / 8192), (55 / 64), (7041 / 8192)⟩ : Rectangle).Covered :=
  globalBox3542 globalRepelling1681

theorem globalCoverNode07072 : (⟨(159 / 512), (5089 / 16384), (7041 / 8192), (3521 / 4096)⟩ : Rectangle).Covered :=
  globalBox3543 globalEscape1734

theorem globalCoverNode07073 : (⟨(5089 / 16384), (2545 / 8192), (7041 / 8192), (14083 / 16384)⟩ : Rectangle).Covered :=
  globalBox3544 globalEscape1735

theorem globalCoverNode07074 : (⟨(5089 / 16384), (2545 / 8192), (14083 / 16384), (3521 / 4096)⟩ : Rectangle).Covered :=
  globalBox3545 globalEscape1736

theorem globalCoverNode07075 : (⟨(5089 / 16384), (2545 / 8192), (7041 / 8192), (3521 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (14083 / 16384) globalCoverNode07073 globalCoverNode07074

theorem globalCoverNode07076 : (⟨(159 / 512), (2545 / 8192), (7041 / 8192), (3521 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (5089 / 16384) globalCoverNode07072 globalCoverNode07075

theorem globalCoverNode07077 : (⟨(159 / 512), (2545 / 8192), (55 / 64), (3521 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7041 / 8192) globalCoverNode07071 globalCoverNode07076

theorem globalCoverNode07078 : (⟨(2545 / 8192), (1273 / 4096), (55 / 64), (7041 / 8192)⟩ : Rectangle).Covered :=
  globalBox3546 globalRepelling1682

theorem globalCoverNode07079 : (⟨(2545 / 8192), (1273 / 4096), (7041 / 8192), (3521 / 4096)⟩ : Rectangle).Covered :=
  globalBox3547 globalRepelling1683

theorem globalCoverNode07080 : (⟨(2545 / 8192), (1273 / 4096), (55 / 64), (3521 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7041 / 8192) globalCoverNode07078 globalCoverNode07079

theorem globalCoverNode07081 : (⟨(159 / 512), (1273 / 4096), (55 / 64), (3521 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (2545 / 8192) globalCoverNode07077 globalCoverNode07080

theorem globalCoverNode07082 : (⟨(159 / 512), (5089 / 16384), (3521 / 4096), (7043 / 8192)⟩ : Rectangle).Covered :=
  globalBox3548 globalEscape1737

theorem globalCoverNode07083 : (⟨(5089 / 16384), (2545 / 8192), (3521 / 4096), (7043 / 8192)⟩ : Rectangle).Covered :=
  globalBox3549 globalEscape1738

theorem globalCoverNode07084 : (⟨(159 / 512), (2545 / 8192), (3521 / 4096), (7043 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (5089 / 16384) globalCoverNode07082 globalCoverNode07083

theorem globalCoverNode07085 : (⟨(159 / 512), (5089 / 16384), (7043 / 8192), (1761 / 2048)⟩ : Rectangle).Covered :=
  globalBox3550 globalEscape1739

theorem globalCoverNode07086 : (⟨(5089 / 16384), (2545 / 8192), (7043 / 8192), (1761 / 2048)⟩ : Rectangle).Covered :=
  globalBox3551 globalEscape1740

theorem globalCoverNode07087 : (⟨(159 / 512), (2545 / 8192), (7043 / 8192), (1761 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (5089 / 16384) globalCoverNode07085 globalCoverNode07086

theorem globalCoverNode07088 : (⟨(159 / 512), (2545 / 8192), (3521 / 4096), (1761 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7043 / 8192) globalCoverNode07084 globalCoverNode07087

theorem globalCoverNode07089 : (⟨(2545 / 8192), (1273 / 4096), (3521 / 4096), (7043 / 8192)⟩ : Rectangle).Covered :=
  globalBox3552 globalRepelling1684

theorem globalCoverNode07090 : (⟨(2545 / 8192), (5091 / 16384), (7043 / 8192), (1761 / 2048)⟩ : Rectangle).Covered :=
  globalBox3553 globalEscape1741

theorem globalCoverNode07091 : (⟨(5091 / 16384), (1273 / 4096), (7043 / 8192), (1761 / 2048)⟩ : Rectangle).Covered :=
  globalBox3554 globalEscape1742

theorem globalCoverNode07092 : (⟨(2545 / 8192), (1273 / 4096), (7043 / 8192), (1761 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (5091 / 16384) globalCoverNode07090 globalCoverNode07091

theorem globalCoverNode07093 : (⟨(2545 / 8192), (1273 / 4096), (3521 / 4096), (1761 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7043 / 8192) globalCoverNode07089 globalCoverNode07092

theorem globalCoverNode07094 : (⟨(159 / 512), (1273 / 4096), (3521 / 4096), (1761 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (2545 / 8192) globalCoverNode07088 globalCoverNode07093

theorem globalCoverNode07095 : (⟨(159 / 512), (1273 / 4096), (55 / 64), (1761 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3521 / 4096) globalCoverNode07081 globalCoverNode07094

theorem globalCoverNode07096 : (⟨(1273 / 4096), (637 / 2048), (55 / 64), (3521 / 4096)⟩ : Rectangle).Covered :=
  globalBox3555 globalRepelling1685

theorem globalCoverNode07097 : (⟨(1273 / 4096), (637 / 2048), (3521 / 4096), (1761 / 2048)⟩ : Rectangle).Covered :=
  globalBox3556 globalRepelling1686

theorem globalCoverNode07098 : (⟨(1273 / 4096), (637 / 2048), (55 / 64), (1761 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3521 / 4096) globalCoverNode07096 globalCoverNode07097

theorem globalCoverNode07099 : (⟨(159 / 512), (637 / 2048), (55 / 64), (1761 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1273 / 4096) globalCoverNode07095 globalCoverNode07098

theorem globalCoverNode07100 : (⟨(159 / 512), (5089 / 16384), (1761 / 2048), (7045 / 8192)⟩ : Rectangle).Covered :=
  globalBox3557 globalEscape1743

theorem globalCoverNode07101 : (⟨(5089 / 16384), (2545 / 8192), (1761 / 2048), (7045 / 8192)⟩ : Rectangle).Covered :=
  globalBox3558 globalEscape1744

theorem globalCoverNode07102 : (⟨(159 / 512), (2545 / 8192), (1761 / 2048), (7045 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (5089 / 16384) globalCoverNode07100 globalCoverNode07101

theorem globalCoverNode07103 : (⟨(159 / 512), (2545 / 8192), (7045 / 8192), (3523 / 4096)⟩ : Rectangle).Covered :=
  globalBox3559 globalRepelling1687

theorem globalCoverNode07104 : (⟨(159 / 512), (2545 / 8192), (1761 / 2048), (3523 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7045 / 8192) globalCoverNode07102 globalCoverNode07103

theorem globalCoverNode07105 : (⟨(2545 / 8192), (5091 / 16384), (1761 / 2048), (7045 / 8192)⟩ : Rectangle).Covered :=
  globalBox3560 globalEscape1745

theorem globalCoverNode07106 : (⟨(5091 / 16384), (1273 / 4096), (1761 / 2048), (7045 / 8192)⟩ : Rectangle).Covered :=
  globalBox3561 globalEscape1746

theorem globalCoverNode07107 : (⟨(2545 / 8192), (1273 / 4096), (1761 / 2048), (7045 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (5091 / 16384) globalCoverNode07105 globalCoverNode07106

theorem globalCoverNode07108 : (⟨(2545 / 8192), (5091 / 16384), (7045 / 8192), (3523 / 4096)⟩ : Rectangle).Covered :=
  globalBox3562 globalEscape1747

theorem globalCoverNode07109 : (⟨(5091 / 16384), (1273 / 4096), (7045 / 8192), (3523 / 4096)⟩ : Rectangle).Covered :=
  globalBox3563 globalEscape1748

theorem globalCoverNode07110 : (⟨(2545 / 8192), (1273 / 4096), (7045 / 8192), (3523 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (5091 / 16384) globalCoverNode07108 globalCoverNode07109

theorem globalCoverNode07111 : (⟨(2545 / 8192), (1273 / 4096), (1761 / 2048), (3523 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7045 / 8192) globalCoverNode07107 globalCoverNode07110

theorem globalCoverNode07112 : (⟨(159 / 512), (1273 / 4096), (1761 / 2048), (3523 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (2545 / 8192) globalCoverNode07104 globalCoverNode07111

theorem globalCoverNode07113 : (⟨(159 / 512), (2545 / 8192), (3523 / 4096), (7047 / 8192)⟩ : Rectangle).Covered :=
  globalBox3564 globalRepelling1688

theorem globalCoverNode07114 : (⟨(159 / 512), (2545 / 8192), (7047 / 8192), (881 / 1024)⟩ : Rectangle).Covered :=
  globalBox3565 globalRepelling1689

theorem globalCoverNode07115 : (⟨(159 / 512), (2545 / 8192), (3523 / 4096), (881 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7047 / 8192) globalCoverNode07113 globalCoverNode07114

theorem globalCoverNode07116 : (⟨(2545 / 8192), (5091 / 16384), (3523 / 4096), (7047 / 8192)⟩ : Rectangle).Covered :=
  globalBox3566 globalEscape1749

theorem globalCoverNode07117 : (⟨(5091 / 16384), (1273 / 4096), (3523 / 4096), (7047 / 8192)⟩ : Rectangle).Covered :=
  globalBox3567 globalEscape1750

theorem globalCoverNode07118 : (⟨(2545 / 8192), (1273 / 4096), (3523 / 4096), (7047 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (5091 / 16384) globalCoverNode07116 globalCoverNode07117

theorem globalCoverNode07119 : (⟨(2545 / 8192), (1273 / 4096), (7047 / 8192), (881 / 1024)⟩ : Rectangle).Covered :=
  globalBox3568 globalRepelling1690

theorem globalCoverNode07120 : (⟨(2545 / 8192), (1273 / 4096), (3523 / 4096), (881 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7047 / 8192) globalCoverNode07118 globalCoverNode07119

theorem globalCoverNode07121 : (⟨(159 / 512), (1273 / 4096), (3523 / 4096), (881 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (2545 / 8192) globalCoverNode07115 globalCoverNode07120

theorem globalCoverNode07122 : (⟨(159 / 512), (1273 / 4096), (1761 / 2048), (881 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3523 / 4096) globalCoverNode07112 globalCoverNode07121

theorem globalCoverNode07123 : (⟨(1273 / 4096), (5093 / 16384), (1761 / 2048), (7045 / 8192)⟩ : Rectangle).Covered :=
  globalBox3569 globalEscape1751

theorem globalCoverNode07124 : (⟨(5093 / 16384), (2547 / 8192), (1761 / 2048), (7045 / 8192)⟩ : Rectangle).Covered :=
  globalBox3570 globalEscape1752

theorem globalCoverNode07125 : (⟨(1273 / 4096), (2547 / 8192), (1761 / 2048), (7045 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (5093 / 16384) globalCoverNode07123 globalCoverNode07124

theorem globalCoverNode07126 : (⟨(1273 / 4096), (2547 / 8192), (7045 / 8192), (3523 / 4096)⟩ : Rectangle).Covered :=
  globalBox3571 globalEscape1753

theorem globalCoverNode07127 : (⟨(1273 / 4096), (2547 / 8192), (1761 / 2048), (3523 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7045 / 8192) globalCoverNode07125 globalCoverNode07126

theorem globalCoverNode07128 : (⟨(2547 / 8192), (637 / 2048), (1761 / 2048), (7045 / 8192)⟩ : Rectangle).Covered :=
  globalBox3572 globalRepelling1691

theorem globalCoverNode07129 : (⟨(2547 / 8192), (637 / 2048), (7045 / 8192), (3523 / 4096)⟩ : Rectangle).Covered :=
  globalBox3573 globalEscape1754

theorem globalCoverNode07130 : (⟨(2547 / 8192), (637 / 2048), (1761 / 2048), (3523 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7045 / 8192) globalCoverNode07128 globalCoverNode07129

theorem globalCoverNode07131 : (⟨(1273 / 4096), (637 / 2048), (1761 / 2048), (3523 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (2547 / 8192) globalCoverNode07127 globalCoverNode07130

theorem globalCoverNode07132 : (⟨(1273 / 4096), (2547 / 8192), (3523 / 4096), (7047 / 8192)⟩ : Rectangle).Covered :=
  globalBox3574 globalEscape1755

theorem globalCoverNode07133 : (⟨(1273 / 4096), (2547 / 8192), (7047 / 8192), (881 / 1024)⟩ : Rectangle).Covered :=
  globalBox3575 globalEscape1756

theorem globalCoverNode07134 : (⟨(1273 / 4096), (2547 / 8192), (3523 / 4096), (881 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7047 / 8192) globalCoverNode07132 globalCoverNode07133

theorem globalCoverNode07135 : (⟨(2547 / 8192), (637 / 2048), (3523 / 4096), (7047 / 8192)⟩ : Rectangle).Covered :=
  globalBox3576 globalEscape1757

theorem globalCoverNode07136 : (⟨(2547 / 8192), (637 / 2048), (7047 / 8192), (881 / 1024)⟩ : Rectangle).Covered :=
  globalBox3577 globalEscape1758

theorem globalCoverNode07137 : (⟨(2547 / 8192), (637 / 2048), (3523 / 4096), (881 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7047 / 8192) globalCoverNode07135 globalCoverNode07136

theorem globalCoverNode07138 : (⟨(1273 / 4096), (637 / 2048), (3523 / 4096), (881 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (2547 / 8192) globalCoverNode07134 globalCoverNode07137

theorem globalCoverNode07139 : (⟨(1273 / 4096), (637 / 2048), (1761 / 2048), (881 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3523 / 4096) globalCoverNode07131 globalCoverNode07138

theorem globalCoverNode07140 : (⟨(159 / 512), (637 / 2048), (1761 / 2048), (881 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1273 / 4096) globalCoverNode07122 globalCoverNode07139

theorem globalCoverNode07141 : (⟨(159 / 512), (637 / 2048), (55 / 64), (881 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1761 / 2048) globalCoverNode07099 globalCoverNode07140

theorem globalCoverNode07142 : (⟨(637 / 2048), (319 / 1024), (55 / 64), (1761 / 2048)⟩ : Rectangle).Covered :=
  globalBox3578 globalRepelling1692

theorem globalCoverNode07143 : (⟨(637 / 2048), (1275 / 4096), (1761 / 2048), (3523 / 4096)⟩ : Rectangle).Covered :=
  globalBox3579 globalRepelling1693

theorem globalCoverNode07144 : (⟨(637 / 2048), (2549 / 8192), (3523 / 4096), (7047 / 8192)⟩ : Rectangle).Covered :=
  globalBox3580 globalEscape1759

theorem globalCoverNode07145 : (⟨(637 / 2048), (2549 / 8192), (7047 / 8192), (881 / 1024)⟩ : Rectangle).Covered :=
  globalBox3581 globalEscape1760

theorem globalCoverNode07146 : (⟨(637 / 2048), (2549 / 8192), (3523 / 4096), (881 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7047 / 8192) globalCoverNode07144 globalCoverNode07145

theorem globalCoverNode07147 : (⟨(2549 / 8192), (1275 / 4096), (3523 / 4096), (7047 / 8192)⟩ : Rectangle).Covered :=
  globalBox3582 globalEscape1761

theorem globalCoverNode07148 : (⟨(2549 / 8192), (1275 / 4096), (7047 / 8192), (881 / 1024)⟩ : Rectangle).Covered :=
  globalBox3583 globalEscape1762

theorem globalCoverNode07149 : (⟨(2549 / 8192), (1275 / 4096), (3523 / 4096), (881 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7047 / 8192) globalCoverNode07147 globalCoverNode07148

theorem globalCoverNode07150 : (⟨(637 / 2048), (1275 / 4096), (3523 / 4096), (881 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (2549 / 8192) globalCoverNode07146 globalCoverNode07149

theorem globalCoverNode07151 : (⟨(637 / 2048), (1275 / 4096), (1761 / 2048), (881 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3523 / 4096) globalCoverNode07143 globalCoverNode07150

theorem globalCoverNode07152 : (⟨(1275 / 4096), (319 / 1024), (1761 / 2048), (3523 / 4096)⟩ : Rectangle).Covered :=
  globalBox3584 globalRepelling1694

theorem globalCoverNode07153 : (⟨(1275 / 4096), (319 / 1024), (3523 / 4096), (881 / 1024)⟩ : Rectangle).Covered :=
  globalBox3585 globalRepelling1695

theorem globalCoverNode07154 : (⟨(1275 / 4096), (319 / 1024), (1761 / 2048), (881 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3523 / 4096) globalCoverNode07152 globalCoverNode07153

theorem globalCoverNode07155 : (⟨(637 / 2048), (319 / 1024), (1761 / 2048), (881 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1275 / 4096) globalCoverNode07151 globalCoverNode07154

theorem globalCoverNode07156 : (⟨(637 / 2048), (319 / 1024), (55 / 64), (881 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1761 / 2048) globalCoverNode07142 globalCoverNode07155

theorem globalCoverNode07157 : (⟨(159 / 512), (319 / 1024), (55 / 64), (881 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (637 / 2048) globalCoverNode07141 globalCoverNode07156

theorem globalCoverNode07158 : (⟨(159 / 512), (1273 / 4096), (881 / 1024), (3525 / 4096)⟩ : Rectangle).Covered :=
  globalBox3586 globalRepelling1696

theorem globalCoverNode07159 : (⟨(159 / 512), (1273 / 4096), (3525 / 4096), (1763 / 2048)⟩ : Rectangle).Covered :=
  globalBox3587 globalRepelling1697

theorem globalCoverNode07160 : (⟨(159 / 512), (1273 / 4096), (881 / 1024), (1763 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3525 / 4096) globalCoverNode07158 globalCoverNode07159

theorem globalCoverNode07161 : (⟨(1273 / 4096), (2547 / 8192), (881 / 1024), (7049 / 8192)⟩ : Rectangle).Covered :=
  globalBox3588 globalEscape1763

theorem globalCoverNode07162 : (⟨(1273 / 4096), (2547 / 8192), (7049 / 8192), (3525 / 4096)⟩ : Rectangle).Covered :=
  globalBox3589 globalEscape1764

theorem globalCoverNode07163 : (⟨(1273 / 4096), (2547 / 8192), (881 / 1024), (3525 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7049 / 8192) globalCoverNode07161 globalCoverNode07162

theorem globalCoverNode07164 : (⟨(2547 / 8192), (637 / 2048), (881 / 1024), (7049 / 8192)⟩ : Rectangle).Covered :=
  globalBox3590 globalEscape1765

theorem globalCoverNode07165 : (⟨(2547 / 8192), (637 / 2048), (7049 / 8192), (3525 / 4096)⟩ : Rectangle).Covered :=
  globalBox3591 globalEscape1766

theorem globalCoverNode07166 : (⟨(2547 / 8192), (637 / 2048), (881 / 1024), (3525 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7049 / 8192) globalCoverNode07164 globalCoverNode07165

theorem globalCoverNode07167 : (⟨(1273 / 4096), (637 / 2048), (881 / 1024), (3525 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (2547 / 8192) globalCoverNode07163 globalCoverNode07166

end Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalParameterCover
