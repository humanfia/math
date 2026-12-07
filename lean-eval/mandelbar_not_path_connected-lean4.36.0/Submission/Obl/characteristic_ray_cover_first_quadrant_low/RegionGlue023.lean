import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalBoxBatch023
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalBoxBatch024
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalEscapeBatch011
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalEscapeBatch012
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalRepellingBatch0170
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalRepellingBatch0171
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalRepellingBatch0172
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalRepellingBatch0173
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalRepellingBatch0174
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalRepellingBatch0175
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalRepellingBatch0176
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalRepellingBatch0177
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.RegionGlue022

open Submission.Obl.attachment_periodic_access_height
open Complex Set Filter Topology Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalParameterCover

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalCoverNode05888 : (⟨(1 / 32), (1 / 16), (11 / 16), (3 / 4)⟩ : Rectangle).Covered :=
  globalBox2947 globalEscape1478

theorem globalCoverNode05889 : (⟨0, (1 / 16), (11 / 16), (3 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1 / 32) globalCoverNode05887 globalCoverNode05888

theorem globalCoverNode05890 : (⟨0, (1 / 16), (5 / 8), (3 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (11 / 16) globalCoverNode05886 globalCoverNode05889

theorem globalCoverNode05891 : (⟨(1 / 16), (1 / 8), (5 / 8), (11 / 16)⟩ : Rectangle).Covered :=
  globalBox2948 globalRepelling1361

theorem globalCoverNode05892 : (⟨(1 / 16), (3 / 32), (11 / 16), (23 / 32)⟩ : Rectangle).Covered :=
  globalBox2949 globalEscape1479

theorem globalCoverNode05893 : (⟨(1 / 16), (3 / 32), (23 / 32), (3 / 4)⟩ : Rectangle).Covered :=
  globalBox2950 globalEscape1480

theorem globalCoverNode05894 : (⟨(1 / 16), (3 / 32), (11 / 16), (3 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (23 / 32) globalCoverNode05892 globalCoverNode05893

theorem globalCoverNode05895 : (⟨(3 / 32), (1 / 8), (11 / 16), (23 / 32)⟩ : Rectangle).Covered :=
  globalBox2951 globalRepelling1362

theorem globalCoverNode05896 : (⟨(3 / 32), (1 / 8), (23 / 32), (3 / 4)⟩ : Rectangle).Covered :=
  globalBox2952 globalEscape1481

theorem globalCoverNode05897 : (⟨(3 / 32), (1 / 8), (11 / 16), (3 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (23 / 32) globalCoverNode05895 globalCoverNode05896

theorem globalCoverNode05898 : (⟨(1 / 16), (1 / 8), (11 / 16), (3 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (3 / 32) globalCoverNode05894 globalCoverNode05897

theorem globalCoverNode05899 : (⟨(1 / 16), (1 / 8), (5 / 8), (3 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (11 / 16) globalCoverNode05891 globalCoverNode05898

theorem globalCoverNode05900 : (⟨0, (1 / 8), (5 / 8), (3 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1 / 16) globalCoverNode05890 globalCoverNode05899

theorem globalCoverNode05901 : (⟨0, (1 / 8), (1 / 2), (3 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (5 / 8) globalCoverNode05885 globalCoverNode05900

theorem globalCoverNode05902 : (⟨(1 / 8), (1 / 4), (1 / 2), (5 / 8)⟩ : Rectangle).Covered :=
  globalBox2953 globalRepelling1363

theorem globalCoverNode05903 : (⟨(1 / 8), (3 / 16), (5 / 8), (11 / 16)⟩ : Rectangle).Covered :=
  globalBox2954 globalRepelling1364

theorem globalCoverNode05904 : (⟨(1 / 8), (3 / 16), (11 / 16), (3 / 4)⟩ : Rectangle).Covered :=
  globalBox2955 globalRepelling1365

theorem globalCoverNode05905 : (⟨(1 / 8), (3 / 16), (5 / 8), (3 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (11 / 16) globalCoverNode05903 globalCoverNode05904

theorem globalCoverNode05906 : (⟨(3 / 16), (1 / 4), (5 / 8), (11 / 16)⟩ : Rectangle).Covered :=
  globalBox2956 globalRepelling1366

theorem globalCoverNode05907 : (⟨(3 / 16), (7 / 32), (11 / 16), (23 / 32)⟩ : Rectangle).Covered :=
  globalBox2957 globalRepelling1367

theorem globalCoverNode05908 : (⟨(3 / 16), (7 / 32), (23 / 32), (3 / 4)⟩ : Rectangle).Covered :=
  globalBox2958 globalRepelling1368

theorem globalCoverNode05909 : (⟨(3 / 16), (7 / 32), (11 / 16), (3 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (23 / 32) globalCoverNode05907 globalCoverNode05908

theorem globalCoverNode05910 : (⟨(7 / 32), (1 / 4), (11 / 16), (23 / 32)⟩ : Rectangle).Covered :=
  globalBox2959 globalRepelling1369

theorem globalCoverNode05911 : (⟨(7 / 32), (1 / 4), (23 / 32), (3 / 4)⟩ : Rectangle).Covered :=
  globalBox2960 globalRepelling1370

theorem globalCoverNode05912 : (⟨(7 / 32), (1 / 4), (11 / 16), (3 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (23 / 32) globalCoverNode05910 globalCoverNode05911

theorem globalCoverNode05913 : (⟨(3 / 16), (1 / 4), (11 / 16), (3 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (7 / 32) globalCoverNode05909 globalCoverNode05912

theorem globalCoverNode05914 : (⟨(3 / 16), (1 / 4), (5 / 8), (3 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (11 / 16) globalCoverNode05906 globalCoverNode05913

theorem globalCoverNode05915 : (⟨(1 / 8), (1 / 4), (5 / 8), (3 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (3 / 16) globalCoverNode05905 globalCoverNode05914

theorem globalCoverNode05916 : (⟨(1 / 8), (1 / 4), (1 / 2), (3 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (5 / 8) globalCoverNode05902 globalCoverNode05915

theorem globalCoverNode05917 : (⟨0, (1 / 4), (1 / 2), (3 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1 / 8) globalCoverNode05901 globalCoverNode05916

theorem globalCoverNode05918 : (⟨0, (1 / 16), (3 / 4), (13 / 16)⟩ : Rectangle).Covered :=
  globalBox2961 globalEscape1482

theorem globalCoverNode05919 : (⟨0, (1 / 16), (13 / 16), (7 / 8)⟩ : Rectangle).Covered :=
  globalBox2962 globalEscape1483

theorem globalCoverNode05920 : (⟨0, (1 / 16), (3 / 4), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (13 / 16) globalCoverNode05918 globalCoverNode05919

theorem globalCoverNode05921 : (⟨(1 / 16), (3 / 32), (3 / 4), (13 / 16)⟩ : Rectangle).Covered :=
  globalBox2963 globalEscape1484

theorem globalCoverNode05922 : (⟨(3 / 32), (1 / 8), (3 / 4), (25 / 32)⟩ : Rectangle).Covered :=
  globalBox2964 globalEscape1485

theorem globalCoverNode05923 : (⟨(3 / 32), (1 / 8), (25 / 32), (13 / 16)⟩ : Rectangle).Covered :=
  globalBox2965 globalEscape1486

theorem globalCoverNode05924 : (⟨(3 / 32), (1 / 8), (3 / 4), (13 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (25 / 32) globalCoverNode05922 globalCoverNode05923

theorem globalCoverNode05925 : (⟨(1 / 16), (1 / 8), (3 / 4), (13 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (3 / 32) globalCoverNode05921 globalCoverNode05924

theorem globalCoverNode05926 : (⟨(1 / 16), (3 / 32), (13 / 16), (7 / 8)⟩ : Rectangle).Covered :=
  globalBox2966 globalEscape1487

theorem globalCoverNode05927 : (⟨(3 / 32), (1 / 8), (13 / 16), (7 / 8)⟩ : Rectangle).Covered :=
  globalBox2967 globalEscape1488

theorem globalCoverNode05928 : (⟨(1 / 16), (1 / 8), (13 / 16), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (3 / 32) globalCoverNode05926 globalCoverNode05927

theorem globalCoverNode05929 : (⟨(1 / 16), (1 / 8), (3 / 4), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (13 / 16) globalCoverNode05925 globalCoverNode05928

theorem globalCoverNode05930 : (⟨0, (1 / 8), (3 / 4), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1 / 16) globalCoverNode05920 globalCoverNode05929

theorem globalCoverNode05931 : (⟨0, (1 / 16), (7 / 8), 1⟩ : Rectangle).Covered :=
  globalBox2968 globalEscape1489

theorem globalCoverNode05932 : (⟨(1 / 16), (1 / 8), (7 / 8), (15 / 16)⟩ : Rectangle).Covered :=
  globalBox2969 globalEscape1490

theorem globalCoverNode05933 : (⟨(1 / 16), (1 / 8), (15 / 16), 1⟩ : Rectangle).Covered :=
  globalBox2970 globalEscape1491

theorem globalCoverNode05934 : (⟨(1 / 16), (1 / 8), (7 / 8), 1⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (15 / 16) globalCoverNode05932 globalCoverNode05933

theorem globalCoverNode05935 : (⟨0, (1 / 8), (7 / 8), 1⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1 / 16) globalCoverNode05931 globalCoverNode05934

theorem globalCoverNode05936 : (⟨0, (1 / 8), (3 / 4), 1⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7 / 8) globalCoverNode05930 globalCoverNode05935

theorem globalCoverNode05937 : (⟨(1 / 8), (5 / 32), (3 / 4), (25 / 32)⟩ : Rectangle).Covered :=
  globalBox2971 globalEscape1492

theorem globalCoverNode05938 : (⟨(1 / 8), (5 / 32), (25 / 32), (13 / 16)⟩ : Rectangle).Covered :=
  globalBox2972 globalEscape1493

theorem globalCoverNode05939 : (⟨(1 / 8), (5 / 32), (3 / 4), (13 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (25 / 32) globalCoverNode05937 globalCoverNode05938

theorem globalCoverNode05940 : (⟨(5 / 32), (3 / 16), (3 / 4), (25 / 32)⟩ : Rectangle).Covered :=
  globalBox2973 globalRepelling1371

theorem globalCoverNode05941 : (⟨(5 / 32), (11 / 64), (25 / 32), (13 / 16)⟩ : Rectangle).Covered :=
  globalBox2974 globalEscape1494

theorem globalCoverNode05942 : (⟨(11 / 64), (3 / 16), (25 / 32), (13 / 16)⟩ : Rectangle).Covered :=
  globalBox2975 globalEscape1495

theorem globalCoverNode05943 : (⟨(5 / 32), (3 / 16), (25 / 32), (13 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (11 / 64) globalCoverNode05941 globalCoverNode05942

theorem globalCoverNode05944 : (⟨(5 / 32), (3 / 16), (3 / 4), (13 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (25 / 32) globalCoverNode05940 globalCoverNode05943

theorem globalCoverNode05945 : (⟨(1 / 8), (3 / 16), (3 / 4), (13 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (5 / 32) globalCoverNode05939 globalCoverNode05944

theorem globalCoverNode05946 : (⟨(1 / 8), (5 / 32), (13 / 16), (7 / 8)⟩ : Rectangle).Covered :=
  globalBox2976 globalEscape1496

theorem globalCoverNode05947 : (⟨(5 / 32), (3 / 16), (13 / 16), (27 / 32)⟩ : Rectangle).Covered :=
  globalBox2977 globalEscape1497

theorem globalCoverNode05948 : (⟨(5 / 32), (3 / 16), (27 / 32), (7 / 8)⟩ : Rectangle).Covered :=
  globalBox2978 globalEscape1498

theorem globalCoverNode05949 : (⟨(5 / 32), (3 / 16), (13 / 16), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (27 / 32) globalCoverNode05947 globalCoverNode05948

theorem globalCoverNode05950 : (⟨(1 / 8), (3 / 16), (13 / 16), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (5 / 32) globalCoverNode05946 globalCoverNode05949

theorem globalCoverNode05951 : (⟨(1 / 8), (3 / 16), (3 / 4), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (13 / 16) globalCoverNode05945 globalCoverNode05950

theorem globalCoverNode05952 : (⟨(3 / 16), (7 / 32), (3 / 4), (25 / 32)⟩ : Rectangle).Covered :=
  globalBox2979 globalRepelling1372

theorem globalCoverNode05953 : (⟨(3 / 16), (13 / 64), (25 / 32), (51 / 64)⟩ : Rectangle).Covered :=
  globalBox2980 globalEscape1499

theorem globalCoverNode05954 : (⟨(3 / 16), (13 / 64), (51 / 64), (13 / 16)⟩ : Rectangle).Covered :=
  globalBox2981 globalEscape1500

theorem globalCoverNode05955 : (⟨(3 / 16), (13 / 64), (25 / 32), (13 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (51 / 64) globalCoverNode05953 globalCoverNode05954

theorem globalCoverNode05956 : (⟨(13 / 64), (7 / 32), (25 / 32), (51 / 64)⟩ : Rectangle).Covered :=
  globalBox2982 globalEscape1501

theorem globalCoverNode05957 : (⟨(13 / 64), (7 / 32), (51 / 64), (13 / 16)⟩ : Rectangle).Covered :=
  globalBox2983 globalEscape1502

theorem globalCoverNode05958 : (⟨(13 / 64), (7 / 32), (25 / 32), (13 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (51 / 64) globalCoverNode05956 globalCoverNode05957

theorem globalCoverNode05959 : (⟨(3 / 16), (7 / 32), (25 / 32), (13 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (13 / 64) globalCoverNode05955 globalCoverNode05958

theorem globalCoverNode05960 : (⟨(3 / 16), (7 / 32), (3 / 4), (13 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (25 / 32) globalCoverNode05952 globalCoverNode05959

theorem globalCoverNode05961 : (⟨(7 / 32), (1 / 4), (3 / 4), (25 / 32)⟩ : Rectangle).Covered :=
  globalBox2984 globalRepelling1373

theorem globalCoverNode05962 : (⟨(7 / 32), (1 / 4), (25 / 32), (13 / 16)⟩ : Rectangle).Covered :=
  globalBox2985 globalRepelling1374

theorem globalCoverNode05963 : (⟨(7 / 32), (1 / 4), (3 / 4), (13 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (25 / 32) globalCoverNode05961 globalCoverNode05962

theorem globalCoverNode05964 : (⟨(3 / 16), (1 / 4), (3 / 4), (13 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (7 / 32) globalCoverNode05960 globalCoverNode05963

theorem globalCoverNode05965 : (⟨(3 / 16), (13 / 64), (13 / 16), (27 / 32)⟩ : Rectangle).Covered :=
  globalBox2986 globalEscape1503

theorem globalCoverNode05966 : (⟨(13 / 64), (7 / 32), (13 / 16), (53 / 64)⟩ : Rectangle).Covered :=
  globalBox2987 globalEscape1504

theorem globalCoverNode05967 : (⟨(13 / 64), (7 / 32), (53 / 64), (27 / 32)⟩ : Rectangle).Covered :=
  globalBox2988 globalEscape1505

theorem globalCoverNode05968 : (⟨(13 / 64), (7 / 32), (13 / 16), (27 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (53 / 64) globalCoverNode05966 globalCoverNode05967

theorem globalCoverNode05969 : (⟨(3 / 16), (7 / 32), (13 / 16), (27 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (13 / 64) globalCoverNode05965 globalCoverNode05968

theorem globalCoverNode05970 : (⟨(3 / 16), (7 / 32), (27 / 32), (7 / 8)⟩ : Rectangle).Covered :=
  globalBox2989 globalEscape1506

theorem globalCoverNode05971 : (⟨(3 / 16), (7 / 32), (13 / 16), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (27 / 32) globalCoverNode05969 globalCoverNode05970

theorem globalCoverNode05972 : (⟨(7 / 32), (15 / 64), (13 / 16), (53 / 64)⟩ : Rectangle).Covered :=
  globalBox2990 globalEscape1507

theorem globalCoverNode05973 : (⟨(7 / 32), (15 / 64), (53 / 64), (27 / 32)⟩ : Rectangle).Covered :=
  globalBox2991 globalEscape1508

theorem globalCoverNode05974 : (⟨(7 / 32), (15 / 64), (13 / 16), (27 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (53 / 64) globalCoverNode05972 globalCoverNode05973

theorem globalCoverNode05975 : (⟨(15 / 64), (1 / 4), (13 / 16), (53 / 64)⟩ : Rectangle).Covered :=
  globalBox2992 globalRepelling1375

theorem globalCoverNode05976 : (⟨(15 / 64), (31 / 128), (53 / 64), (27 / 32)⟩ : Rectangle).Covered :=
  globalBox2993 globalEscape1509

theorem globalCoverNode05977 : (⟨(31 / 128), (1 / 4), (53 / 64), (27 / 32)⟩ : Rectangle).Covered :=
  globalBox2994 globalEscape1510

theorem globalCoverNode05978 : (⟨(15 / 64), (1 / 4), (53 / 64), (27 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (31 / 128) globalCoverNode05976 globalCoverNode05977

theorem globalCoverNode05979 : (⟨(15 / 64), (1 / 4), (13 / 16), (27 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (53 / 64) globalCoverNode05975 globalCoverNode05978

theorem globalCoverNode05980 : (⟨(7 / 32), (1 / 4), (13 / 16), (27 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (15 / 64) globalCoverNode05974 globalCoverNode05979

theorem globalCoverNode05981 : (⟨(7 / 32), (15 / 64), (27 / 32), (55 / 64)⟩ : Rectangle).Covered :=
  globalBox2995 globalEscape1511

theorem globalCoverNode05982 : (⟨(7 / 32), (15 / 64), (55 / 64), (7 / 8)⟩ : Rectangle).Covered :=
  globalBox2996 globalEscape1512

theorem globalCoverNode05983 : (⟨(7 / 32), (15 / 64), (27 / 32), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (55 / 64) globalCoverNode05981 globalCoverNode05982

theorem globalCoverNode05984 : (⟨(15 / 64), (1 / 4), (27 / 32), (55 / 64)⟩ : Rectangle).Covered :=
  globalBox2997 globalEscape1513

theorem globalCoverNode05985 : (⟨(15 / 64), (1 / 4), (55 / 64), (7 / 8)⟩ : Rectangle).Covered :=
  globalBox2998 globalEscape1514

theorem globalCoverNode05986 : (⟨(15 / 64), (1 / 4), (27 / 32), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (55 / 64) globalCoverNode05984 globalCoverNode05985

theorem globalCoverNode05987 : (⟨(7 / 32), (1 / 4), (27 / 32), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (15 / 64) globalCoverNode05983 globalCoverNode05986

theorem globalCoverNode05988 : (⟨(7 / 32), (1 / 4), (13 / 16), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (27 / 32) globalCoverNode05980 globalCoverNode05987

theorem globalCoverNode05989 : (⟨(3 / 16), (1 / 4), (13 / 16), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (7 / 32) globalCoverNode05971 globalCoverNode05988

theorem globalCoverNode05990 : (⟨(3 / 16), (1 / 4), (3 / 4), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (13 / 16) globalCoverNode05964 globalCoverNode05989

theorem globalCoverNode05991 : (⟨(1 / 8), (1 / 4), (3 / 4), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (3 / 16) globalCoverNode05951 globalCoverNode05990

theorem globalCoverNode05992 : (⟨(1 / 8), (5 / 32), (7 / 8), (15 / 16)⟩ : Rectangle).Covered :=
  globalBox2999 globalEscape1515

theorem globalCoverNode05993 : (⟨(5 / 32), (3 / 16), (7 / 8), (29 / 32)⟩ : Rectangle).Covered :=
  globalBox3000 globalEscape1516

theorem globalCoverNode05994 : (⟨(5 / 32), (3 / 16), (29 / 32), (15 / 16)⟩ : Rectangle).Covered :=
  globalBox3001 globalEscape1517

theorem globalCoverNode05995 : (⟨(5 / 32), (3 / 16), (7 / 8), (15 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (29 / 32) globalCoverNode05993 globalCoverNode05994

theorem globalCoverNode05996 : (⟨(1 / 8), (3 / 16), (7 / 8), (15 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (5 / 32) globalCoverNode05992 globalCoverNode05995

theorem globalCoverNode05997 : (⟨(1 / 8), (3 / 16), (15 / 16), 1⟩ : Rectangle).Covered :=
  globalBox3002 globalEscape1518

theorem globalCoverNode05998 : (⟨(1 / 8), (3 / 16), (7 / 8), 1⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (15 / 16) globalCoverNode05996 globalCoverNode05997

theorem globalCoverNode05999 : (⟨(3 / 16), (7 / 32), (7 / 8), (29 / 32)⟩ : Rectangle).Covered :=
  globalBox3003 globalEscape1519

theorem globalCoverNode06000 : (⟨(3 / 16), (7 / 32), (29 / 32), (15 / 16)⟩ : Rectangle).Covered :=
  globalBox3004 globalEscape1520

theorem globalCoverNode06001 : (⟨(3 / 16), (7 / 32), (7 / 8), (15 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (29 / 32) globalCoverNode05999 globalCoverNode06000

theorem globalCoverNode06002 : (⟨(7 / 32), (15 / 64), (7 / 8), (29 / 32)⟩ : Rectangle).Covered :=
  globalBox3005 globalEscape1521

theorem globalCoverNode06003 : (⟨(15 / 64), (1 / 4), (7 / 8), (57 / 64)⟩ : Rectangle).Covered :=
  globalBox3006 globalEscape1522

theorem globalCoverNode06004 : (⟨(15 / 64), (1 / 4), (57 / 64), (29 / 32)⟩ : Rectangle).Covered :=
  globalBox3007 globalEscape1523

theorem globalCoverNode06005 : (⟨(15 / 64), (1 / 4), (7 / 8), (29 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (57 / 64) globalCoverNode06003 globalCoverNode06004

theorem globalCoverNode06006 : (⟨(7 / 32), (1 / 4), (7 / 8), (29 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (15 / 64) globalCoverNode06002 globalCoverNode06005

theorem globalCoverNode06007 : (⟨(7 / 32), (1 / 4), (29 / 32), (15 / 16)⟩ : Rectangle).Covered :=
  globalBox3008 globalEscape1524

theorem globalCoverNode06008 : (⟨(7 / 32), (1 / 4), (7 / 8), (15 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (29 / 32) globalCoverNode06006 globalCoverNode06007

theorem globalCoverNode06009 : (⟨(3 / 16), (1 / 4), (7 / 8), (15 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (7 / 32) globalCoverNode06001 globalCoverNode06008

theorem globalCoverNode06010 : (⟨(3 / 16), (7 / 32), (15 / 16), (31 / 32)⟩ : Rectangle).Covered :=
  globalBox3009 globalEscape1525

theorem globalCoverNode06011 : (⟨(3 / 16), (7 / 32), (31 / 32), 1⟩ : Rectangle).Covered :=
  globalBox3010 globalEscape1526

theorem globalCoverNode06012 : (⟨(3 / 16), (7 / 32), (15 / 16), 1⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (31 / 32) globalCoverNode06010 globalCoverNode06011

theorem globalCoverNode06013 : (⟨(7 / 32), (1 / 4), (15 / 16), (31 / 32)⟩ : Rectangle).Covered :=
  globalBox3011 globalEscape1527

theorem globalCoverNode06014 : (⟨(7 / 32), (1 / 4), (31 / 32), 1⟩ : Rectangle).Covered :=
  globalBox3012 globalEscape1528

theorem globalCoverNode06015 : (⟨(7 / 32), (1 / 4), (15 / 16), 1⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (31 / 32) globalCoverNode06013 globalCoverNode06014

theorem globalCoverNode06016 : (⟨(3 / 16), (1 / 4), (15 / 16), 1⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (7 / 32) globalCoverNode06012 globalCoverNode06015

theorem globalCoverNode06017 : (⟨(3 / 16), (1 / 4), (7 / 8), 1⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (15 / 16) globalCoverNode06009 globalCoverNode06016

theorem globalCoverNode06018 : (⟨(1 / 8), (1 / 4), (7 / 8), 1⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (3 / 16) globalCoverNode05998 globalCoverNode06017

theorem globalCoverNode06019 : (⟨(1 / 8), (1 / 4), (3 / 4), 1⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7 / 8) globalCoverNode05991 globalCoverNode06018

theorem globalCoverNode06020 : (⟨0, (1 / 4), (3 / 4), 1⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1 / 8) globalCoverNode05936 globalCoverNode06019

theorem globalCoverNode06021 : (⟨0, (1 / 4), (1 / 2), 1⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 4) globalCoverNode05917 globalCoverNode06020

theorem globalCoverNode06022 : (⟨(1 / 4), (3 / 8), (1 / 2), (5 / 8)⟩ : Rectangle).Covered :=
  globalBox3013 globalRepelling1376

theorem globalCoverNode06023 : (⟨(1 / 4), (5 / 16), (5 / 8), (11 / 16)⟩ : Rectangle).Covered :=
  globalBox3014 globalRepelling1377

theorem globalCoverNode06024 : (⟨(1 / 4), (5 / 16), (11 / 16), (3 / 4)⟩ : Rectangle).Covered :=
  globalBox3015 globalRepelling1378

theorem globalCoverNode06025 : (⟨(1 / 4), (5 / 16), (5 / 8), (3 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (11 / 16) globalCoverNode06023 globalCoverNode06024

theorem globalCoverNode06026 : (⟨(5 / 16), (3 / 8), (5 / 8), (11 / 16)⟩ : Rectangle).Covered :=
  globalBox3016 globalRepelling1379

theorem globalCoverNode06027 : (⟨(5 / 16), (3 / 8), (11 / 16), (3 / 4)⟩ : Rectangle).Covered :=
  globalBox3017 globalRepelling1380

theorem globalCoverNode06028 : (⟨(5 / 16), (3 / 8), (5 / 8), (3 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (11 / 16) globalCoverNode06026 globalCoverNode06027

theorem globalCoverNode06029 : (⟨(1 / 4), (3 / 8), (5 / 8), (3 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (5 / 16) globalCoverNode06025 globalCoverNode06028

theorem globalCoverNode06030 : (⟨(1 / 4), (3 / 8), (1 / 2), (3 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (5 / 8) globalCoverNode06022 globalCoverNode06029

theorem globalCoverNode06031 : (⟨(3 / 8), (1 / 2), (1 / 2), (5 / 8)⟩ : Rectangle).Covered :=
  globalBox3018 globalRepelling1381

theorem globalCoverNode06032 : (⟨(3 / 8), (1 / 2), (5 / 8), (3 / 4)⟩ : Rectangle).Covered :=
  globalBox3019 globalRepelling1382

theorem globalCoverNode06033 : (⟨(3 / 8), (1 / 2), (1 / 2), (3 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (5 / 8) globalCoverNode06031 globalCoverNode06032

theorem globalCoverNode06034 : (⟨(1 / 4), (1 / 2), (1 / 2), (3 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (3 / 8) globalCoverNode06030 globalCoverNode06033

theorem globalCoverNode06035 : (⟨(1 / 4), (9 / 32), (3 / 4), (25 / 32)⟩ : Rectangle).Covered :=
  globalBox3020 globalRepelling1383

theorem globalCoverNode06036 : (⟨(1 / 4), (17 / 64), (25 / 32), (51 / 64)⟩ : Rectangle).Covered :=
  globalBox3021 globalRepelling1384

theorem globalCoverNode06037 : (⟨(1 / 4), (17 / 64), (51 / 64), (13 / 16)⟩ : Rectangle).Covered :=
  globalBox3022 globalRepelling1385

theorem globalCoverNode06038 : (⟨(1 / 4), (17 / 64), (25 / 32), (13 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (51 / 64) globalCoverNode06036 globalCoverNode06037

theorem globalCoverNode06039 : (⟨(17 / 64), (9 / 32), (25 / 32), (51 / 64)⟩ : Rectangle).Covered :=
  globalBox3023 globalRepelling1386

theorem globalCoverNode06040 : (⟨(17 / 64), (9 / 32), (51 / 64), (13 / 16)⟩ : Rectangle).Covered :=
  globalBox3024 globalRepelling1387

theorem globalCoverNode06041 : (⟨(17 / 64), (9 / 32), (25 / 32), (13 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (51 / 64) globalCoverNode06039 globalCoverNode06040

theorem globalCoverNode06042 : (⟨(1 / 4), (9 / 32), (25 / 32), (13 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (17 / 64) globalCoverNode06038 globalCoverNode06041

theorem globalCoverNode06043 : (⟨(1 / 4), (9 / 32), (3 / 4), (13 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (25 / 32) globalCoverNode06035 globalCoverNode06042

theorem globalCoverNode06044 : (⟨(9 / 32), (5 / 16), (3 / 4), (25 / 32)⟩ : Rectangle).Covered :=
  globalBox3025 globalRepelling1388

theorem globalCoverNode06045 : (⟨(9 / 32), (5 / 16), (25 / 32), (13 / 16)⟩ : Rectangle).Covered :=
  globalBox3026 globalRepelling1389

theorem globalCoverNode06046 : (⟨(9 / 32), (5 / 16), (3 / 4), (13 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (25 / 32) globalCoverNode06044 globalCoverNode06045

theorem globalCoverNode06047 : (⟨(1 / 4), (5 / 16), (3 / 4), (13 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (9 / 32) globalCoverNode06043 globalCoverNode06046

theorem globalCoverNode06048 : (⟨(1 / 4), (17 / 64), (13 / 16), (53 / 64)⟩ : Rectangle).Covered :=
  globalBox3027 globalRepelling1390

theorem globalCoverNode06049 : (⟨(1 / 4), (17 / 64), (53 / 64), (27 / 32)⟩ : Rectangle).Covered :=
  globalBox3028 globalRepelling1391

theorem globalCoverNode06050 : (⟨(1 / 4), (17 / 64), (13 / 16), (27 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (53 / 64) globalCoverNode06048 globalCoverNode06049

theorem globalCoverNode06051 : (⟨(17 / 64), (9 / 32), (13 / 16), (53 / 64)⟩ : Rectangle).Covered :=
  globalBox3029 globalRepelling1392

theorem globalCoverNode06052 : (⟨(17 / 64), (9 / 32), (53 / 64), (27 / 32)⟩ : Rectangle).Covered :=
  globalBox3030 globalRepelling1393

theorem globalCoverNode06053 : (⟨(17 / 64), (9 / 32), (13 / 16), (27 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (53 / 64) globalCoverNode06051 globalCoverNode06052

theorem globalCoverNode06054 : (⟨(1 / 4), (9 / 32), (13 / 16), (27 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (17 / 64) globalCoverNode06050 globalCoverNode06053

theorem globalCoverNode06055 : (⟨(1 / 4), (33 / 128), (27 / 32), (55 / 64)⟩ : Rectangle).Covered :=
  globalBox3031 globalEscape1529

theorem globalCoverNode06056 : (⟨(33 / 128), (17 / 64), (27 / 32), (109 / 128)⟩ : Rectangle).Covered :=
  globalBox3032 globalEscape1530

theorem globalCoverNode06057 : (⟨(33 / 128), (17 / 64), (109 / 128), (55 / 64)⟩ : Rectangle).Covered :=
  globalBox3033 globalEscape1531

theorem globalCoverNode06058 : (⟨(33 / 128), (17 / 64), (27 / 32), (55 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (109 / 128) globalCoverNode06056 globalCoverNode06057

theorem globalCoverNode06059 : (⟨(1 / 4), (17 / 64), (27 / 32), (55 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (33 / 128) globalCoverNode06055 globalCoverNode06058

theorem globalCoverNode06060 : (⟨(1 / 4), (33 / 128), (55 / 64), (7 / 8)⟩ : Rectangle).Covered :=
  globalBox3034 globalEscape1532

theorem globalCoverNode06061 : (⟨(33 / 128), (17 / 64), (55 / 64), (7 / 8)⟩ : Rectangle).Covered :=
  globalBox3035 globalEscape1533

theorem globalCoverNode06062 : (⟨(1 / 4), (17 / 64), (55 / 64), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (33 / 128) globalCoverNode06060 globalCoverNode06061

theorem globalCoverNode06063 : (⟨(1 / 4), (17 / 64), (27 / 32), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (55 / 64) globalCoverNode06059 globalCoverNode06062

theorem globalCoverNode06064 : (⟨(17 / 64), (35 / 128), (27 / 32), (109 / 128)⟩ : Rectangle).Covered :=
  globalBox3036 globalEscape1534

theorem globalCoverNode06065 : (⟨(17 / 64), (35 / 128), (109 / 128), (55 / 64)⟩ : Rectangle).Covered :=
  globalBox3037 globalEscape1535

theorem globalCoverNode06066 : (⟨(17 / 64), (35 / 128), (27 / 32), (55 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (109 / 128) globalCoverNode06064 globalCoverNode06065

theorem globalCoverNode06067 : (⟨(35 / 128), (9 / 32), (27 / 32), (109 / 128)⟩ : Rectangle).Covered :=
  globalBox3038 globalRepelling1394

theorem globalCoverNode06068 : (⟨(35 / 128), (9 / 32), (109 / 128), (55 / 64)⟩ : Rectangle).Covered :=
  globalBox3039 globalRepelling1395

theorem globalCoverNode06069 : (⟨(35 / 128), (9 / 32), (27 / 32), (55 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (109 / 128) globalCoverNode06067 globalCoverNode06068

theorem globalCoverNode06070 : (⟨(17 / 64), (9 / 32), (27 / 32), (55 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (35 / 128) globalCoverNode06066 globalCoverNode06069

theorem globalCoverNode06071 : (⟨(17 / 64), (35 / 128), (55 / 64), (111 / 128)⟩ : Rectangle).Covered :=
  globalBox3040 globalEscape1536

theorem globalCoverNode06072 : (⟨(17 / 64), (35 / 128), (111 / 128), (7 / 8)⟩ : Rectangle).Covered :=
  globalBox3041 globalEscape1537

theorem globalCoverNode06073 : (⟨(17 / 64), (35 / 128), (55 / 64), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (111 / 128) globalCoverNode06071 globalCoverNode06072

theorem globalCoverNode06074 : (⟨(35 / 128), (9 / 32), (55 / 64), (111 / 128)⟩ : Rectangle).Covered :=
  globalBox3042 globalEscape1538

theorem globalCoverNode06075 : (⟨(35 / 128), (9 / 32), (111 / 128), (7 / 8)⟩ : Rectangle).Covered :=
  globalBox3043 globalEscape1539

theorem globalCoverNode06076 : (⟨(35 / 128), (9 / 32), (55 / 64), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (111 / 128) globalCoverNode06074 globalCoverNode06075

theorem globalCoverNode06077 : (⟨(17 / 64), (9 / 32), (55 / 64), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (35 / 128) globalCoverNode06073 globalCoverNode06076

theorem globalCoverNode06078 : (⟨(17 / 64), (9 / 32), (27 / 32), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (55 / 64) globalCoverNode06070 globalCoverNode06077

theorem globalCoverNode06079 : (⟨(1 / 4), (9 / 32), (27 / 32), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (17 / 64) globalCoverNode06063 globalCoverNode06078

theorem globalCoverNode06080 : (⟨(1 / 4), (9 / 32), (13 / 16), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (27 / 32) globalCoverNode06054 globalCoverNode06079

theorem globalCoverNode06081 : (⟨(9 / 32), (37 / 128), (13 / 16), (105 / 128)⟩ : Rectangle).Covered :=
  globalBox3044 globalRepelling1396

theorem globalCoverNode06082 : (⟨(9 / 32), (37 / 128), (105 / 128), (53 / 64)⟩ : Rectangle).Covered :=
  globalBox3045 globalRepelling1397

theorem globalCoverNode06083 : (⟨(9 / 32), (37 / 128), (13 / 16), (53 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (105 / 128) globalCoverNode06081 globalCoverNode06082

theorem globalCoverNode06084 : (⟨(37 / 128), (19 / 64), (13 / 16), (105 / 128)⟩ : Rectangle).Covered :=
  globalBox3046 globalRepelling1398

theorem globalCoverNode06085 : (⟨(37 / 128), (19 / 64), (105 / 128), (53 / 64)⟩ : Rectangle).Covered :=
  globalBox3047 globalRepelling1399

theorem globalCoverNode06086 : (⟨(37 / 128), (19 / 64), (13 / 16), (53 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (105 / 128) globalCoverNode06084 globalCoverNode06085

theorem globalCoverNode06087 : (⟨(9 / 32), (19 / 64), (13 / 16), (53 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (37 / 128) globalCoverNode06083 globalCoverNode06086

theorem globalCoverNode06088 : (⟨(9 / 32), (37 / 128), (53 / 64), (107 / 128)⟩ : Rectangle).Covered :=
  globalBox3048 globalRepelling1400

theorem globalCoverNode06089 : (⟨(9 / 32), (37 / 128), (107 / 128), (27 / 32)⟩ : Rectangle).Covered :=
  globalBox3049 globalRepelling1401

theorem globalCoverNode06090 : (⟨(9 / 32), (37 / 128), (53 / 64), (27 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (107 / 128) globalCoverNode06088 globalCoverNode06089

theorem globalCoverNode06091 : (⟨(37 / 128), (19 / 64), (53 / 64), (107 / 128)⟩ : Rectangle).Covered :=
  globalBox3050 globalRepelling1402

theorem globalCoverNode06092 : (⟨(37 / 128), (75 / 256), (107 / 128), (215 / 256)⟩ : Rectangle).Covered :=
  globalBox3051 globalRepelling1403

theorem globalCoverNode06093 : (⟨(37 / 128), (75 / 256), (215 / 256), (27 / 32)⟩ : Rectangle).Covered :=
  globalBox3052 globalRepelling1404

theorem globalCoverNode06094 : (⟨(37 / 128), (75 / 256), (107 / 128), (27 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (215 / 256) globalCoverNode06092 globalCoverNode06093

theorem globalCoverNode06095 : (⟨(75 / 256), (19 / 64), (107 / 128), (215 / 256)⟩ : Rectangle).Covered :=
  globalBox3053 globalRepelling1405

theorem globalCoverNode06096 : (⟨(75 / 256), (19 / 64), (215 / 256), (27 / 32)⟩ : Rectangle).Covered :=
  globalBox3054 globalRepelling1406

theorem globalCoverNode06097 : (⟨(75 / 256), (19 / 64), (107 / 128), (27 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (215 / 256) globalCoverNode06095 globalCoverNode06096

theorem globalCoverNode06098 : (⟨(37 / 128), (19 / 64), (107 / 128), (27 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (75 / 256) globalCoverNode06094 globalCoverNode06097

theorem globalCoverNode06099 : (⟨(37 / 128), (19 / 64), (53 / 64), (27 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (107 / 128) globalCoverNode06091 globalCoverNode06098

theorem globalCoverNode06100 : (⟨(9 / 32), (19 / 64), (53 / 64), (27 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (37 / 128) globalCoverNode06090 globalCoverNode06099

theorem globalCoverNode06101 : (⟨(9 / 32), (19 / 64), (13 / 16), (27 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (53 / 64) globalCoverNode06087 globalCoverNode06100

theorem globalCoverNode06102 : (⟨(19 / 64), (5 / 16), (13 / 16), (53 / 64)⟩ : Rectangle).Covered :=
  globalBox3055 globalRepelling1407

theorem globalCoverNode06103 : (⟨(19 / 64), (39 / 128), (53 / 64), (107 / 128)⟩ : Rectangle).Covered :=
  globalBox3056 globalRepelling1408

theorem globalCoverNode06104 : (⟨(19 / 64), (77 / 256), (107 / 128), (215 / 256)⟩ : Rectangle).Covered :=
  globalBox3057 globalRepelling1409

theorem globalCoverNode06105 : (⟨(19 / 64), (77 / 256), (215 / 256), (27 / 32)⟩ : Rectangle).Covered :=
  globalBox3058 globalRepelling1410

theorem globalCoverNode06106 : (⟨(19 / 64), (77 / 256), (107 / 128), (27 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (215 / 256) globalCoverNode06104 globalCoverNode06105

theorem globalCoverNode06107 : (⟨(77 / 256), (39 / 128), (107 / 128), (215 / 256)⟩ : Rectangle).Covered :=
  globalBox3059 globalRepelling1411

theorem globalCoverNode06108 : (⟨(77 / 256), (39 / 128), (215 / 256), (27 / 32)⟩ : Rectangle).Covered :=
  globalBox3060 globalRepelling1412

theorem globalCoverNode06109 : (⟨(77 / 256), (39 / 128), (107 / 128), (27 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (215 / 256) globalCoverNode06107 globalCoverNode06108

theorem globalCoverNode06110 : (⟨(19 / 64), (39 / 128), (107 / 128), (27 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (77 / 256) globalCoverNode06106 globalCoverNode06109

theorem globalCoverNode06111 : (⟨(19 / 64), (39 / 128), (53 / 64), (27 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (107 / 128) globalCoverNode06103 globalCoverNode06110

theorem globalCoverNode06112 : (⟨(39 / 128), (5 / 16), (53 / 64), (107 / 128)⟩ : Rectangle).Covered :=
  globalBox3061 globalRepelling1413

theorem globalCoverNode06113 : (⟨(39 / 128), (5 / 16), (107 / 128), (27 / 32)⟩ : Rectangle).Covered :=
  globalBox3062 globalRepelling1414

theorem globalCoverNode06114 : (⟨(39 / 128), (5 / 16), (53 / 64), (27 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (107 / 128) globalCoverNode06112 globalCoverNode06113

theorem globalCoverNode06115 : (⟨(19 / 64), (5 / 16), (53 / 64), (27 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (39 / 128) globalCoverNode06111 globalCoverNode06114

theorem globalCoverNode06116 : (⟨(19 / 64), (5 / 16), (13 / 16), (27 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (53 / 64) globalCoverNode06102 globalCoverNode06115

theorem globalCoverNode06117 : (⟨(9 / 32), (5 / 16), (13 / 16), (27 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (19 / 64) globalCoverNode06101 globalCoverNode06116

theorem globalCoverNode06118 : (⟨(9 / 32), (37 / 128), (27 / 32), (109 / 128)⟩ : Rectangle).Covered :=
  globalBox3063 globalRepelling1415

theorem globalCoverNode06119 : (⟨(9 / 32), (37 / 128), (109 / 128), (55 / 64)⟩ : Rectangle).Covered :=
  globalBox3064 globalRepelling1416

theorem globalCoverNode06120 : (⟨(9 / 32), (37 / 128), (27 / 32), (55 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (109 / 128) globalCoverNode06118 globalCoverNode06119

theorem globalCoverNode06121 : (⟨(37 / 128), (19 / 64), (27 / 32), (109 / 128)⟩ : Rectangle).Covered :=
  globalBox3065 globalRepelling1417

theorem globalCoverNode06122 : (⟨(37 / 128), (19 / 64), (109 / 128), (55 / 64)⟩ : Rectangle).Covered :=
  globalBox3066 globalRepelling1418

theorem globalCoverNode06123 : (⟨(37 / 128), (19 / 64), (27 / 32), (55 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (109 / 128) globalCoverNode06121 globalCoverNode06122

theorem globalCoverNode06124 : (⟨(9 / 32), (19 / 64), (27 / 32), (55 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (37 / 128) globalCoverNode06120 globalCoverNode06123

theorem globalCoverNode06125 : (⟨(9 / 32), (73 / 256), (55 / 64), (111 / 128)⟩ : Rectangle).Covered :=
  globalBox3067 globalEscape1540

theorem globalCoverNode06126 : (⟨(73 / 256), (37 / 128), (55 / 64), (221 / 256)⟩ : Rectangle).Covered :=
  globalBox3068 globalEscape1541

theorem globalCoverNode06127 : (⟨(73 / 256), (37 / 128), (221 / 256), (111 / 128)⟩ : Rectangle).Covered :=
  globalBox3069 globalEscape1542

theorem globalCoverNode06128 : (⟨(73 / 256), (37 / 128), (55 / 64), (111 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (221 / 256) globalCoverNode06126 globalCoverNode06127

theorem globalCoverNode06129 : (⟨(9 / 32), (37 / 128), (55 / 64), (111 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (73 / 256) globalCoverNode06125 globalCoverNode06128

theorem globalCoverNode06130 : (⟨(9 / 32), (37 / 128), (111 / 128), (7 / 8)⟩ : Rectangle).Covered :=
  globalBox3070 globalEscape1543

theorem globalCoverNode06131 : (⟨(9 / 32), (37 / 128), (55 / 64), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (111 / 128) globalCoverNode06129 globalCoverNode06130

theorem globalCoverNode06132 : (⟨(37 / 128), (75 / 256), (55 / 64), (221 / 256)⟩ : Rectangle).Covered :=
  globalBox3071 globalEscape1544

theorem globalCoverNode06133 : (⟨(37 / 128), (75 / 256), (221 / 256), (111 / 128)⟩ : Rectangle).Covered :=
  globalBox3072 globalEscape1545

theorem globalCoverNode06134 : (⟨(37 / 128), (75 / 256), (55 / 64), (111 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (221 / 256) globalCoverNode06132 globalCoverNode06133

theorem globalCoverNode06135 : (⟨(75 / 256), (19 / 64), (55 / 64), (221 / 256)⟩ : Rectangle).Covered :=
  globalBox3073 globalEscape1546

theorem globalCoverNode06136 : (⟨(75 / 256), (19 / 64), (221 / 256), (111 / 128)⟩ : Rectangle).Covered :=
  globalBox3074 globalEscape1547

theorem globalCoverNode06137 : (⟨(75 / 256), (19 / 64), (55 / 64), (111 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (221 / 256) globalCoverNode06135 globalCoverNode06136

theorem globalCoverNode06138 : (⟨(37 / 128), (19 / 64), (55 / 64), (111 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (75 / 256) globalCoverNode06134 globalCoverNode06137

theorem globalCoverNode06139 : (⟨(37 / 128), (75 / 256), (111 / 128), (7 / 8)⟩ : Rectangle).Covered :=
  globalBox3075 globalEscape1548

theorem globalCoverNode06140 : (⟨(75 / 256), (19 / 64), (111 / 128), (223 / 256)⟩ : Rectangle).Covered :=
  globalBox3076 globalEscape1549

theorem globalCoverNode06141 : (⟨(75 / 256), (19 / 64), (223 / 256), (7 / 8)⟩ : Rectangle).Covered :=
  globalBox3077 globalEscape1550

theorem globalCoverNode06142 : (⟨(75 / 256), (19 / 64), (111 / 128), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (223 / 256) globalCoverNode06140 globalCoverNode06141

theorem globalCoverNode06143 : (⟨(37 / 128), (19 / 64), (111 / 128), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (75 / 256) globalCoverNode06139 globalCoverNode06142

end Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalParameterCover
