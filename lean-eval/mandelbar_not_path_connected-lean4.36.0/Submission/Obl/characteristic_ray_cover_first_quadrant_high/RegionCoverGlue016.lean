import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_first_quadrant_high.RegionCoverGlue015

namespace Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalParameterCover

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalCoverNode09993 : (⟨(14699 / 16384), (29399 / 32768), (12279 / 8192), (24559 / 16384)⟩ : Rectangle).Covered :=
  globalBox5008 globalEscape2562

theorem globalCoverNode09994 : (⟨(29399 / 32768), (3675 / 4096), (12279 / 8192), (24559 / 16384)⟩ : Rectangle).Covered :=
  globalBox5009 globalEscape2563

theorem globalCoverNode09995 : (⟨(14699 / 16384), (3675 / 4096), (12279 / 8192), (24559 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (29399 / 32768) globalCoverNode09993 globalCoverNode09994

theorem globalCoverNode09996 : (⟨(14699 / 16384), (3675 / 4096), (24559 / 16384), (1535 / 1024)⟩ : Rectangle).Covered :=
  globalBox5010 globalRepelling2300

theorem globalCoverNode09997 : (⟨(14699 / 16384), (3675 / 4096), (12279 / 8192), (1535 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (24559 / 16384) globalCoverNode09995 globalCoverNode09996

theorem globalCoverNode09998 : (⟨(7349 / 8192), (3675 / 4096), (12279 / 8192), (1535 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (14699 / 16384) globalCoverNode09992 globalCoverNode09997

theorem globalCoverNode09999 : (⟨(7349 / 8192), (3675 / 4096), (6139 / 4096), (1535 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (12279 / 8192) globalCoverNode09989 globalCoverNode09998

theorem globalCoverNode10000 : (⟨(1837 / 2048), (3675 / 4096), (6139 / 4096), (1535 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (7349 / 8192) globalCoverNode09982 globalCoverNode09999

theorem globalCoverNode10001 : (⟨(1837 / 2048), (3675 / 4096), (3069 / 2048), (1535 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (6139 / 4096) globalCoverNode09979 globalCoverNode10000

theorem globalCoverNode10002 : (⟨(3675 / 4096), (7351 / 8192), (3069 / 2048), (12277 / 8192)⟩ : Rectangle).Covered :=
  globalBox5011 globalRepelling2301

theorem globalCoverNode10003 : (⟨(3675 / 4096), (14701 / 16384), (12277 / 8192), (24555 / 16384)⟩ : Rectangle).Covered :=
  globalBox5012 globalEscape2564

theorem globalCoverNode10004 : (⟨(3675 / 4096), (14701 / 16384), (24555 / 16384), (6139 / 4096)⟩ : Rectangle).Covered :=
  globalBox5013 globalEscape2565

theorem globalCoverNode10005 : (⟨(3675 / 4096), (14701 / 16384), (12277 / 8192), (6139 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (24555 / 16384) globalCoverNode10003 globalCoverNode10004

theorem globalCoverNode10006 : (⟨(14701 / 16384), (7351 / 8192), (12277 / 8192), (24555 / 16384)⟩ : Rectangle).Covered :=
  globalBox5014 globalRepelling2302

theorem globalCoverNode10007 : (⟨(14701 / 16384), (7351 / 8192), (24555 / 16384), (6139 / 4096)⟩ : Rectangle).Covered :=
  globalBox5015 globalRepelling2303

theorem globalCoverNode10008 : (⟨(14701 / 16384), (7351 / 8192), (12277 / 8192), (6139 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (24555 / 16384) globalCoverNode10006 globalCoverNode10007

theorem globalCoverNode10009 : (⟨(3675 / 4096), (7351 / 8192), (12277 / 8192), (6139 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (14701 / 16384) globalCoverNode10005 globalCoverNode10008

theorem globalCoverNode10010 : (⟨(3675 / 4096), (7351 / 8192), (3069 / 2048), (6139 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (12277 / 8192) globalCoverNode10002 globalCoverNode10009

theorem globalCoverNode10011 : (⟨(7351 / 8192), (919 / 1024), (3069 / 2048), (12277 / 8192)⟩ : Rectangle).Covered :=
  globalBox5016 globalRepelling2304

theorem globalCoverNode10012 : (⟨(7351 / 8192), (919 / 1024), (12277 / 8192), (6139 / 4096)⟩ : Rectangle).Covered :=
  globalBox5017 globalRepelling2305

theorem globalCoverNode10013 : (⟨(7351 / 8192), (919 / 1024), (3069 / 2048), (6139 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (12277 / 8192) globalCoverNode10011 globalCoverNode10012

theorem globalCoverNode10014 : (⟨(3675 / 4096), (919 / 1024), (3069 / 2048), (6139 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (7351 / 8192) globalCoverNode10010 globalCoverNode10013

theorem globalCoverNode10015 : (⟨(3675 / 4096), (14701 / 16384), (6139 / 4096), (24557 / 16384)⟩ : Rectangle).Covered :=
  globalBox5018 globalEscape2566

theorem globalCoverNode10016 : (⟨(3675 / 4096), (29401 / 32768), (24557 / 16384), (12279 / 8192)⟩ : Rectangle).Covered :=
  globalBox5019 globalEscape2567

theorem globalCoverNode10017 : (⟨(29401 / 32768), (14701 / 16384), (24557 / 16384), (12279 / 8192)⟩ : Rectangle).Covered :=
  globalBox5020 globalEscape2568

theorem globalCoverNode10018 : (⟨(3675 / 4096), (14701 / 16384), (24557 / 16384), (12279 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (29401 / 32768) globalCoverNode10016 globalCoverNode10017

theorem globalCoverNode10019 : (⟨(3675 / 4096), (14701 / 16384), (6139 / 4096), (12279 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (24557 / 16384) globalCoverNode10015 globalCoverNode10018

theorem globalCoverNode10020 : (⟨(14701 / 16384), (7351 / 8192), (6139 / 4096), (24557 / 16384)⟩ : Rectangle).Covered :=
  globalBox5021 globalRepelling2306

theorem globalCoverNode10021 : (⟨(14701 / 16384), (7351 / 8192), (24557 / 16384), (12279 / 8192)⟩ : Rectangle).Covered :=
  globalBox5022 globalRepelling2307

theorem globalCoverNode10022 : (⟨(14701 / 16384), (7351 / 8192), (6139 / 4096), (12279 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (24557 / 16384) globalCoverNode10020 globalCoverNode10021

theorem globalCoverNode10023 : (⟨(3675 / 4096), (7351 / 8192), (6139 / 4096), (12279 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (14701 / 16384) globalCoverNode10019 globalCoverNode10022

theorem globalCoverNode10024 : (⟨(3675 / 4096), (29401 / 32768), (12279 / 8192), (24559 / 16384)⟩ : Rectangle).Covered :=
  globalBox5023 globalEscape2569

theorem globalCoverNode10025 : (⟨(29401 / 32768), (14701 / 16384), (12279 / 8192), (24559 / 16384)⟩ : Rectangle).Covered :=
  globalBox5024 globalEscape2570

theorem globalCoverNode10026 : (⟨(3675 / 4096), (14701 / 16384), (12279 / 8192), (24559 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (29401 / 32768) globalCoverNode10024 globalCoverNode10025

theorem globalCoverNode10027 : (⟨(3675 / 4096), (29401 / 32768), (24559 / 16384), (49119 / 32768)⟩ : Rectangle).Covered :=
  globalBox5025 globalEscape2571

theorem globalCoverNode10028 : (⟨(3675 / 4096), (29401 / 32768), (49119 / 32768), (1535 / 1024)⟩ : Rectangle).Covered :=
  globalBox5026 globalEscape2572

theorem globalCoverNode10029 : (⟨(3675 / 4096), (29401 / 32768), (24559 / 16384), (1535 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (49119 / 32768) globalCoverNode10027 globalCoverNode10028

theorem globalCoverNode10030 : (⟨(29401 / 32768), (14701 / 16384), (24559 / 16384), (49119 / 32768)⟩ : Rectangle).Covered :=
  globalBox5027 globalEscape2573

theorem globalCoverNode10031 : (⟨(29401 / 32768), (14701 / 16384), (49119 / 32768), (1535 / 1024)⟩ : Rectangle).Covered :=
  globalBox5028 globalEscape2574

theorem globalCoverNode10032 : (⟨(29401 / 32768), (14701 / 16384), (24559 / 16384), (1535 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (49119 / 32768) globalCoverNode10030 globalCoverNode10031

theorem globalCoverNode10033 : (⟨(3675 / 4096), (14701 / 16384), (24559 / 16384), (1535 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (29401 / 32768) globalCoverNode10029 globalCoverNode10032

theorem globalCoverNode10034 : (⟨(3675 / 4096), (14701 / 16384), (12279 / 8192), (1535 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (24559 / 16384) globalCoverNode10026 globalCoverNode10033

theorem globalCoverNode10035 : (⟨(14701 / 16384), (29403 / 32768), (12279 / 8192), (24559 / 16384)⟩ : Rectangle).Covered :=
  globalBox5029 globalEscape2575

theorem globalCoverNode10036 : (⟨(29403 / 32768), (7351 / 8192), (12279 / 8192), (24559 / 16384)⟩ : Rectangle).Covered :=
  globalBox5030 globalEscape2576

theorem globalCoverNode10037 : (⟨(14701 / 16384), (7351 / 8192), (12279 / 8192), (24559 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (29403 / 32768) globalCoverNode10035 globalCoverNode10036

theorem globalCoverNode10038 : (⟨(14701 / 16384), (29403 / 32768), (24559 / 16384), (49119 / 32768)⟩ : Rectangle).Covered :=
  globalBox5031 globalEscape2577

theorem globalCoverNode10039 : (⟨(14701 / 16384), (29403 / 32768), (49119 / 32768), (1535 / 1024)⟩ : Rectangle).Covered :=
  globalBox5032 globalEscape2578

theorem globalCoverNode10040 : (⟨(14701 / 16384), (29403 / 32768), (24559 / 16384), (1535 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (49119 / 32768) globalCoverNode10038 globalCoverNode10039

theorem globalCoverNode10041 : (⟨(29403 / 32768), (7351 / 8192), (24559 / 16384), (49119 / 32768)⟩ : Rectangle).Covered :=
  globalBox5033 globalEscape2579

theorem globalCoverNode10042 : (⟨(29403 / 32768), (7351 / 8192), (49119 / 32768), (1535 / 1024)⟩ : Rectangle).Covered :=
  globalBox5034 globalEscape2580

theorem globalCoverNode10043 : (⟨(29403 / 32768), (7351 / 8192), (24559 / 16384), (1535 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (49119 / 32768) globalCoverNode10041 globalCoverNode10042

theorem globalCoverNode10044 : (⟨(14701 / 16384), (7351 / 8192), (24559 / 16384), (1535 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (29403 / 32768) globalCoverNode10040 globalCoverNode10043

theorem globalCoverNode10045 : (⟨(14701 / 16384), (7351 / 8192), (12279 / 8192), (1535 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (24559 / 16384) globalCoverNode10037 globalCoverNode10044

theorem globalCoverNode10046 : (⟨(3675 / 4096), (7351 / 8192), (12279 / 8192), (1535 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (14701 / 16384) globalCoverNode10034 globalCoverNode10045

theorem globalCoverNode10047 : (⟨(3675 / 4096), (7351 / 8192), (6139 / 4096), (1535 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (12279 / 8192) globalCoverNode10023 globalCoverNode10046

theorem globalCoverNode10048 : (⟨(7351 / 8192), (919 / 1024), (6139 / 4096), (12279 / 8192)⟩ : Rectangle).Covered :=
  globalBox5035 globalRepelling2308

theorem globalCoverNode10049 : (⟨(7351 / 8192), (14703 / 16384), (12279 / 8192), (24559 / 16384)⟩ : Rectangle).Covered :=
  globalBox5036 globalRepelling2309

theorem globalCoverNode10050 : (⟨(7351 / 8192), (14703 / 16384), (24559 / 16384), (1535 / 1024)⟩ : Rectangle).Covered :=
  globalBox5037 globalRepelling2310

theorem globalCoverNode10051 : (⟨(7351 / 8192), (14703 / 16384), (12279 / 8192), (1535 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (24559 / 16384) globalCoverNode10049 globalCoverNode10050

theorem globalCoverNode10052 : (⟨(14703 / 16384), (919 / 1024), (12279 / 8192), (24559 / 16384)⟩ : Rectangle).Covered :=
  globalBox5038 globalRepelling2311

theorem globalCoverNode10053 : (⟨(14703 / 16384), (919 / 1024), (24559 / 16384), (1535 / 1024)⟩ : Rectangle).Covered :=
  globalBox5039 globalRepelling2312

theorem globalCoverNode10054 : (⟨(14703 / 16384), (919 / 1024), (12279 / 8192), (1535 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (24559 / 16384) globalCoverNode10052 globalCoverNode10053

theorem globalCoverNode10055 : (⟨(7351 / 8192), (919 / 1024), (12279 / 8192), (1535 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (14703 / 16384) globalCoverNode10051 globalCoverNode10054

theorem globalCoverNode10056 : (⟨(7351 / 8192), (919 / 1024), (6139 / 4096), (1535 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (12279 / 8192) globalCoverNode10048 globalCoverNode10055

theorem globalCoverNode10057 : (⟨(3675 / 4096), (919 / 1024), (6139 / 4096), (1535 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (7351 / 8192) globalCoverNode10047 globalCoverNode10056

theorem globalCoverNode10058 : (⟨(3675 / 4096), (919 / 1024), (3069 / 2048), (1535 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (6139 / 4096) globalCoverNode10014 globalCoverNode10057

theorem globalCoverNode10059 : (⟨(1837 / 2048), (919 / 1024), (3069 / 2048), (1535 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (3675 / 4096) globalCoverNode10001 globalCoverNode10058

theorem globalCoverNode10060 : (⟨(1837 / 2048), (919 / 1024), (767 / 512), (1535 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3069 / 2048) globalCoverNode09948 globalCoverNode10059

theorem globalCoverNode10061 : (⟨(459 / 512), (919 / 1024), (767 / 512), (1535 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1837 / 2048) globalCoverNode09903 globalCoverNode10060

theorem globalCoverNode10062 : (⟨(459 / 512), (1837 / 2048), (1535 / 1024), (3071 / 2048)⟩ : Rectangle).Covered :=
  globalBox5040 globalRepelling2313

theorem globalCoverNode10063 : (⟨(459 / 512), (1837 / 2048), (3071 / 2048), (3 / 2)⟩ : Rectangle).Covered :=
  globalBox5041 globalRepelling2314

theorem globalCoverNode10064 : (⟨(459 / 512), (1837 / 2048), (1535 / 1024), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3071 / 2048) globalCoverNode10062 globalCoverNode10063

theorem globalCoverNode10065 : (⟨(1837 / 2048), (7349 / 8192), (1535 / 1024), (12281 / 8192)⟩ : Rectangle).Covered :=
  globalBox5042 globalRepelling2315

theorem globalCoverNode10066 : (⟨(1837 / 2048), (7349 / 8192), (12281 / 8192), (6141 / 4096)⟩ : Rectangle).Covered :=
  globalBox5043 globalRepelling2316

theorem globalCoverNode10067 : (⟨(1837 / 2048), (7349 / 8192), (1535 / 1024), (6141 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (12281 / 8192) globalCoverNode10065 globalCoverNode10066

theorem globalCoverNode10068 : (⟨(7349 / 8192), (3675 / 4096), (1535 / 1024), (12281 / 8192)⟩ : Rectangle).Covered :=
  globalBox5044 globalRepelling2317

theorem globalCoverNode10069 : (⟨(7349 / 8192), (3675 / 4096), (12281 / 8192), (6141 / 4096)⟩ : Rectangle).Covered :=
  globalBox5045 globalRepelling2318

theorem globalCoverNode10070 : (⟨(7349 / 8192), (3675 / 4096), (1535 / 1024), (6141 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (12281 / 8192) globalCoverNode10068 globalCoverNode10069

theorem globalCoverNode10071 : (⟨(1837 / 2048), (3675 / 4096), (1535 / 1024), (6141 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (7349 / 8192) globalCoverNode10067 globalCoverNode10070

theorem globalCoverNode10072 : (⟨(1837 / 2048), (3675 / 4096), (6141 / 4096), (3071 / 2048)⟩ : Rectangle).Covered :=
  globalBox5046 globalRepelling2319

theorem globalCoverNode10073 : (⟨(1837 / 2048), (3675 / 4096), (1535 / 1024), (3071 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (6141 / 4096) globalCoverNode10071 globalCoverNode10072

theorem globalCoverNode10074 : (⟨(3675 / 4096), (29401 / 32768), (1535 / 1024), (49121 / 32768)⟩ : Rectangle).Covered :=
  globalBox5047 globalEscape2581

theorem globalCoverNode10075 : (⟨(3675 / 4096), (29401 / 32768), (49121 / 32768), (24561 / 16384)⟩ : Rectangle).Covered :=
  globalBox5048 globalEscape2582

theorem globalCoverNode10076 : (⟨(3675 / 4096), (29401 / 32768), (1535 / 1024), (24561 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (49121 / 32768) globalCoverNode10074 globalCoverNode10075

theorem globalCoverNode10077 : (⟨(29401 / 32768), (14701 / 16384), (1535 / 1024), (49121 / 32768)⟩ : Rectangle).Covered :=
  globalBox5049 globalEscape2583

theorem globalCoverNode10078 : (⟨(29401 / 32768), (14701 / 16384), (49121 / 32768), (24561 / 16384)⟩ : Rectangle).Covered :=
  globalBox5050 globalEscape2584

theorem globalCoverNode10079 : (⟨(29401 / 32768), (14701 / 16384), (1535 / 1024), (24561 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (49121 / 32768) globalCoverNode10077 globalCoverNode10078

theorem globalCoverNode10080 : (⟨(3675 / 4096), (14701 / 16384), (1535 / 1024), (24561 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (29401 / 32768) globalCoverNode10076 globalCoverNode10079

theorem globalCoverNode10081 : (⟨(3675 / 4096), (14701 / 16384), (24561 / 16384), (12281 / 8192)⟩ : Rectangle).Covered :=
  globalBox5051 globalRepelling2320

theorem globalCoverNode10082 : (⟨(3675 / 4096), (14701 / 16384), (1535 / 1024), (12281 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (24561 / 16384) globalCoverNode10080 globalCoverNode10081

theorem globalCoverNode10083 : (⟨(14701 / 16384), (29403 / 32768), (1535 / 1024), (49121 / 32768)⟩ : Rectangle).Covered :=
  globalBox5052 globalEscape2585

theorem globalCoverNode10084 : (⟨(14701 / 16384), (29403 / 32768), (49121 / 32768), (24561 / 16384)⟩ : Rectangle).Covered :=
  globalBox5053 globalEscape2586

theorem globalCoverNode10085 : (⟨(14701 / 16384), (29403 / 32768), (1535 / 1024), (24561 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (49121 / 32768) globalCoverNode10083 globalCoverNode10084

theorem globalCoverNode10086 : (⟨(29403 / 32768), (7351 / 8192), (1535 / 1024), (49121 / 32768)⟩ : Rectangle).Covered :=
  globalBox5054 globalEscape2587

theorem globalCoverNode10087 : (⟨(29403 / 32768), (7351 / 8192), (49121 / 32768), (24561 / 16384)⟩ : Rectangle).Covered :=
  globalBox5055 globalEscape2588

theorem globalCoverNode10088 : (⟨(29403 / 32768), (7351 / 8192), (1535 / 1024), (24561 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (49121 / 32768) globalCoverNode10086 globalCoverNode10087

theorem globalCoverNode10089 : (⟨(14701 / 16384), (7351 / 8192), (1535 / 1024), (24561 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (29403 / 32768) globalCoverNode10085 globalCoverNode10088

theorem globalCoverNode10090 : (⟨(14701 / 16384), (29403 / 32768), (24561 / 16384), (49123 / 32768)⟩ : Rectangle).Covered :=
  globalBox5056 globalEscape2589

theorem globalCoverNode10091 : (⟨(14701 / 16384), (29403 / 32768), (49123 / 32768), (12281 / 8192)⟩ : Rectangle).Covered :=
  globalBox5057 globalEscape2590

theorem globalCoverNode10092 : (⟨(14701 / 16384), (29403 / 32768), (24561 / 16384), (12281 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (49123 / 32768) globalCoverNode10090 globalCoverNode10091

theorem globalCoverNode10093 : (⟨(29403 / 32768), (7351 / 8192), (24561 / 16384), (49123 / 32768)⟩ : Rectangle).Covered :=
  globalBox5058 globalEscape2591

theorem globalCoverNode10094 : (⟨(29403 / 32768), (7351 / 8192), (49123 / 32768), (12281 / 8192)⟩ : Rectangle).Covered :=
  globalBox5059 globalEscape2592

theorem globalCoverNode10095 : (⟨(29403 / 32768), (7351 / 8192), (24561 / 16384), (12281 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (49123 / 32768) globalCoverNode10093 globalCoverNode10094

theorem globalCoverNode10096 : (⟨(14701 / 16384), (7351 / 8192), (24561 / 16384), (12281 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (29403 / 32768) globalCoverNode10092 globalCoverNode10095

theorem globalCoverNode10097 : (⟨(14701 / 16384), (7351 / 8192), (1535 / 1024), (12281 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (24561 / 16384) globalCoverNode10089 globalCoverNode10096

theorem globalCoverNode10098 : (⟨(3675 / 4096), (7351 / 8192), (1535 / 1024), (12281 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (14701 / 16384) globalCoverNode10082 globalCoverNode10097

theorem globalCoverNode10099 : (⟨(3675 / 4096), (14701 / 16384), (12281 / 8192), (24563 / 16384)⟩ : Rectangle).Covered :=
  globalBox5060 globalRepelling2321

theorem globalCoverNode10100 : (⟨(3675 / 4096), (14701 / 16384), (24563 / 16384), (6141 / 4096)⟩ : Rectangle).Covered :=
  globalBox5061 globalRepelling2322

theorem globalCoverNode10101 : (⟨(3675 / 4096), (14701 / 16384), (12281 / 8192), (6141 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (24563 / 16384) globalCoverNode10099 globalCoverNode10100

theorem globalCoverNode10102 : (⟨(14701 / 16384), (29403 / 32768), (12281 / 8192), (49125 / 32768)⟩ : Rectangle).Covered :=
  globalBox5062 globalEscape2593

theorem globalCoverNode10103 : (⟨(14701 / 16384), (29403 / 32768), (49125 / 32768), (24563 / 16384)⟩ : Rectangle).Covered :=
  globalBox5063 globalRepelling2323

theorem globalCoverNode10104 : (⟨(14701 / 16384), (29403 / 32768), (12281 / 8192), (24563 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (49125 / 32768) globalCoverNode10102 globalCoverNode10103

theorem globalCoverNode10105 : (⟨(29403 / 32768), (58807 / 65536), (12281 / 8192), (49125 / 32768)⟩ : Rectangle).Covered :=
  globalBox5064 globalEscape2594

theorem globalCoverNode10106 : (⟨(58807 / 65536), (7351 / 8192), (12281 / 8192), (49125 / 32768)⟩ : Rectangle).Covered :=
  globalBox5065 globalEscape2595

theorem globalCoverNode10107 : (⟨(29403 / 32768), (7351 / 8192), (12281 / 8192), (49125 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (58807 / 65536) globalCoverNode10105 globalCoverNode10106

theorem globalCoverNode10108 : (⟨(29403 / 32768), (7351 / 8192), (49125 / 32768), (24563 / 16384)⟩ : Rectangle).Covered :=
  globalBox5066 globalRepelling2324

theorem globalCoverNode10109 : (⟨(29403 / 32768), (7351 / 8192), (12281 / 8192), (24563 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (49125 / 32768) globalCoverNode10107 globalCoverNode10108

theorem globalCoverNode10110 : (⟨(14701 / 16384), (7351 / 8192), (12281 / 8192), (24563 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (29403 / 32768) globalCoverNode10104 globalCoverNode10109

theorem globalCoverNode10111 : (⟨(14701 / 16384), (7351 / 8192), (24563 / 16384), (6141 / 4096)⟩ : Rectangle).Covered :=
  globalBox5067 globalRepelling2325

theorem globalCoverNode10112 : (⟨(14701 / 16384), (7351 / 8192), (12281 / 8192), (6141 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (24563 / 16384) globalCoverNode10110 globalCoverNode10111

theorem globalCoverNode10113 : (⟨(3675 / 4096), (7351 / 8192), (12281 / 8192), (6141 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (14701 / 16384) globalCoverNode10101 globalCoverNode10112

theorem globalCoverNode10114 : (⟨(3675 / 4096), (7351 / 8192), (1535 / 1024), (6141 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (12281 / 8192) globalCoverNode10098 globalCoverNode10113

theorem globalCoverNode10115 : (⟨(7351 / 8192), (29405 / 32768), (1535 / 1024), (49121 / 32768)⟩ : Rectangle).Covered :=
  globalBox5068 globalEscape2596

theorem globalCoverNode10116 : (⟨(7351 / 8192), (29405 / 32768), (49121 / 32768), (24561 / 16384)⟩ : Rectangle).Covered :=
  globalBox5069 globalEscape2597

theorem globalCoverNode10117 : (⟨(7351 / 8192), (29405 / 32768), (1535 / 1024), (24561 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (49121 / 32768) globalCoverNode10115 globalCoverNode10116

theorem globalCoverNode10118 : (⟨(29405 / 32768), (14703 / 16384), (1535 / 1024), (49121 / 32768)⟩ : Rectangle).Covered :=
  globalBox5070 globalEscape2598

theorem globalCoverNode10119 : (⟨(29405 / 32768), (14703 / 16384), (49121 / 32768), (24561 / 16384)⟩ : Rectangle).Covered :=
  globalBox5071 globalEscape2599

theorem globalCoverNode10120 : (⟨(29405 / 32768), (14703 / 16384), (1535 / 1024), (24561 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (49121 / 32768) globalCoverNode10118 globalCoverNode10119

end Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalParameterCover
