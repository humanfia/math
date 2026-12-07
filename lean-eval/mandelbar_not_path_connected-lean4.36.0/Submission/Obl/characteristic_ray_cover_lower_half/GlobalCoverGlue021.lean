import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalBoxBatch021
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalBoxBatch022
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalCoverGlue020
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalEscapeBatch010
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalEscapeBatch011
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalNotCommonCertificates
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalRepellingBatch0152
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalRepellingBatch0153
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalRepellingBatch0154
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalRepellingBatch0155
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalRepellingBatch0156
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalRepellingBatch0157
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalRepellingBatch0158
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalRepellingBatch0159
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalRepellingBatch0160

open Submission.Obl.attachment_periodic_access_height

namespace Submission.Obl.characteristic_ray_cover_lower_half.GlobalParameterCover

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalCoverNode05376 : (⟨(495 / 512), (991 / 1024), (-863 / 512), (-1725 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1981 / 2048) globalCoverNode05370 globalCoverNode05375

theorem globalCoverNode05377 : (⟨(495 / 512), (1981 / 2048), (-1725 / 1024), (-3449 / 2048)⟩ : Rectangle).Covered :=
  globalBox2695 globalEscape1391

theorem globalCoverNode05378 : (⟨(495 / 512), (3961 / 4096), (-3449 / 2048), (-431 / 256)⟩ : Rectangle).Covered :=
  globalBox2696 globalEscape1392

theorem globalCoverNode05379 : (⟨(3961 / 4096), (1981 / 2048), (-3449 / 2048), (-6897 / 4096)⟩ : Rectangle).Covered :=
  globalBox2697 globalEscape1393

theorem globalCoverNode05380 : (⟨(3961 / 4096), (7923 / 8192), (-6897 / 4096), (-431 / 256)⟩ : Rectangle).Covered :=
  globalBox2698 globalEscape1394

theorem globalCoverNode05381 : (⟨(7923 / 8192), (1981 / 2048), (-6897 / 4096), (-13793 / 8192)⟩ : Rectangle).Covered :=
  globalBox2699 globalEscape1395

theorem globalCoverNode05382 : (⟨(7923 / 8192), (1981 / 2048), (-13793 / 8192), (-431 / 256)⟩ : Rectangle).Covered :=
  globalBox2700 globalRepelling1218

theorem globalCoverNode05383 : (⟨(7923 / 8192), (1981 / 2048), (-6897 / 4096), (-431 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-13793 / 8192) globalCoverNode05381 globalCoverNode05382

theorem globalCoverNode05384 : (⟨(3961 / 4096), (1981 / 2048), (-6897 / 4096), (-431 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (7923 / 8192) globalCoverNode05380 globalCoverNode05383

theorem globalCoverNode05385 : (⟨(3961 / 4096), (1981 / 2048), (-3449 / 2048), (-431 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-6897 / 4096) globalCoverNode05379 globalCoverNode05384

theorem globalCoverNode05386 : (⟨(495 / 512), (1981 / 2048), (-3449 / 2048), (-431 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (3961 / 4096) globalCoverNode05378 globalCoverNode05385

theorem globalCoverNode05387 : (⟨(495 / 512), (1981 / 2048), (-1725 / 1024), (-431 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-3449 / 2048) globalCoverNode05377 globalCoverNode05386

theorem globalCoverNode05388 : (⟨(1981 / 2048), (3963 / 4096), (-1725 / 1024), (-6899 / 4096)⟩ : Rectangle).Covered :=
  globalBox2701 globalEscape1396

theorem globalCoverNode05389 : (⟨(1981 / 2048), (3963 / 4096), (-6899 / 4096), (-3449 / 2048)⟩ : Rectangle).Covered :=
  globalBox2702 globalEscape1397

theorem globalCoverNode05390 : (⟨(1981 / 2048), (3963 / 4096), (-1725 / 1024), (-3449 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-6899 / 4096) globalCoverNode05388 globalCoverNode05389

theorem globalCoverNode05391 : (⟨(3963 / 4096), (991 / 1024), (-1725 / 1024), (-6899 / 4096)⟩ : Rectangle).Covered :=
  globalBox2703 globalEscape1398

theorem globalCoverNode05392 : (⟨(3963 / 4096), (7927 / 8192), (-6899 / 4096), (-3449 / 2048)⟩ : Rectangle).Covered :=
  globalBox2704 globalEscape1399

theorem globalCoverNode05393 : (⟨(7927 / 8192), (991 / 1024), (-6899 / 4096), (-3449 / 2048)⟩ : Rectangle).Covered :=
  globalBox2705 globalEscape1400

theorem globalCoverNode05394 : (⟨(3963 / 4096), (991 / 1024), (-6899 / 4096), (-3449 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (7927 / 8192) globalCoverNode05392 globalCoverNode05393

theorem globalCoverNode05395 : (⟨(3963 / 4096), (991 / 1024), (-1725 / 1024), (-3449 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-6899 / 4096) globalCoverNode05391 globalCoverNode05394

theorem globalCoverNode05396 : (⟨(1981 / 2048), (991 / 1024), (-1725 / 1024), (-3449 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (3963 / 4096) globalCoverNode05390 globalCoverNode05395

theorem globalCoverNode05397 : (⟨(1981 / 2048), (7925 / 8192), (-3449 / 2048), (-13795 / 8192)⟩ : Rectangle).Covered :=
  globalBox2706 globalEscape1401

theorem globalCoverNode05398 : (⟨(1981 / 2048), (7925 / 8192), (-13795 / 8192), (-6897 / 4096)⟩ : Rectangle).Covered :=
  globalBox2707 globalEscape1402

theorem globalCoverNode05399 : (⟨(1981 / 2048), (7925 / 8192), (-3449 / 2048), (-6897 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-13795 / 8192) globalCoverNode05397 globalCoverNode05398

theorem globalCoverNode05400 : (⟨(7925 / 8192), (3963 / 4096), (-3449 / 2048), (-13795 / 8192)⟩ : Rectangle).Covered :=
  globalBox2708 globalEscape1403

theorem globalCoverNode05401 : (⟨(7925 / 8192), (3963 / 4096), (-13795 / 8192), (-6897 / 4096)⟩ : Rectangle).Covered :=
  globalBox2709 globalEscape1404

theorem globalCoverNode05402 : (⟨(7925 / 8192), (3963 / 4096), (-3449 / 2048), (-6897 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-13795 / 8192) globalCoverNode05400 globalCoverNode05401

theorem globalCoverNode05403 : (⟨(1981 / 2048), (3963 / 4096), (-3449 / 2048), (-6897 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (7925 / 8192) globalCoverNode05399 globalCoverNode05402

theorem globalCoverNode05404 : (⟨(1981 / 2048), (15849 / 16384), (-6897 / 4096), (-13793 / 8192)⟩ : Rectangle).Covered :=
  globalBox2710 globalEscape1405

theorem globalCoverNode05405 : (⟨(15849 / 16384), (7925 / 8192), (-6897 / 4096), (-27587 / 16384)⟩ : Rectangle).Covered :=
  globalBox2711 globalEscape1406

theorem globalCoverNode05406 : (⟨(15849 / 16384), (7925 / 8192), (-27587 / 16384), (-13793 / 8192)⟩ : Rectangle).Covered :=
  globalBox2712 globalEscape1407

theorem globalCoverNode05407 : (⟨(15849 / 16384), (7925 / 8192), (-6897 / 4096), (-13793 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-27587 / 16384) globalCoverNode05405 globalCoverNode05406

theorem globalCoverNode05408 : (⟨(1981 / 2048), (7925 / 8192), (-6897 / 4096), (-13793 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (15849 / 16384) globalCoverNode05404 globalCoverNode05407

theorem globalCoverNode05409 : (⟨(1981 / 2048), (15849 / 16384), (-13793 / 8192), (-27585 / 16384)⟩ : Rectangle).Covered :=
  globalBox2713 globalEscape1408

theorem globalCoverNode05410 : (⟨(1981 / 2048), (15849 / 16384), (-27585 / 16384), (-431 / 256)⟩ : Rectangle).Covered :=
  globalBox2714 globalRepelling1219

theorem globalCoverNode05411 : (⟨(1981 / 2048), (15849 / 16384), (-13793 / 8192), (-431 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-27585 / 16384) globalCoverNode05409 globalCoverNode05410

theorem globalCoverNode05412 : (⟨(15849 / 16384), (7925 / 8192), (-13793 / 8192), (-27585 / 16384)⟩ : Rectangle).Covered :=
  globalBox2715 globalEscape1409

theorem globalCoverNode05413 : (⟨(15849 / 16384), (31699 / 32768), (-27585 / 16384), (-431 / 256)⟩ : Rectangle).Covered :=
  globalBox2716 globalEscape1410

theorem globalCoverNode05414 : (⟨(31699 / 32768), (7925 / 8192), (-27585 / 16384), (-431 / 256)⟩ : Rectangle).Covered :=
  globalBox2717 globalEscape1411

theorem globalCoverNode05415 : (⟨(15849 / 16384), (7925 / 8192), (-27585 / 16384), (-431 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (31699 / 32768) globalCoverNode05413 globalCoverNode05414

theorem globalCoverNode05416 : (⟨(15849 / 16384), (7925 / 8192), (-13793 / 8192), (-431 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-27585 / 16384) globalCoverNode05412 globalCoverNode05415

theorem globalCoverNode05417 : (⟨(1981 / 2048), (7925 / 8192), (-13793 / 8192), (-431 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (15849 / 16384) globalCoverNode05411 globalCoverNode05416

theorem globalCoverNode05418 : (⟨(1981 / 2048), (7925 / 8192), (-6897 / 4096), (-431 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-13793 / 8192) globalCoverNode05408 globalCoverNode05417

theorem globalCoverNode05419 : (⟨(7925 / 8192), (15851 / 16384), (-6897 / 4096), (-27587 / 16384)⟩ : Rectangle).Covered :=
  globalBox2718 globalEscape1412

theorem globalCoverNode05420 : (⟨(7925 / 8192), (15851 / 16384), (-27587 / 16384), (-13793 / 8192)⟩ : Rectangle).Covered :=
  globalBox2719 globalEscape1413

theorem globalCoverNode05421 : (⟨(7925 / 8192), (15851 / 16384), (-6897 / 4096), (-13793 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-27587 / 16384) globalCoverNode05419 globalCoverNode05420

theorem globalCoverNode05422 : (⟨(15851 / 16384), (3963 / 4096), (-6897 / 4096), (-27587 / 16384)⟩ : Rectangle).Covered :=
  globalBox2720 globalEscape1414

theorem globalCoverNode05423 : (⟨(15851 / 16384), (3963 / 4096), (-27587 / 16384), (-13793 / 8192)⟩ : Rectangle).Covered :=
  globalBox2721 globalEscape1415

theorem globalCoverNode05424 : (⟨(15851 / 16384), (3963 / 4096), (-6897 / 4096), (-13793 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-27587 / 16384) globalCoverNode05422 globalCoverNode05423

theorem globalCoverNode05425 : (⟨(7925 / 8192), (3963 / 4096), (-6897 / 4096), (-13793 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (15851 / 16384) globalCoverNode05421 globalCoverNode05424

theorem globalCoverNode05426 : (⟨(7925 / 8192), (15851 / 16384), (-13793 / 8192), (-27585 / 16384)⟩ : Rectangle).Covered :=
  globalBox2722 globalEscape1416

theorem globalCoverNode05427 : (⟨(7925 / 8192), (31701 / 32768), (-27585 / 16384), (-431 / 256)⟩ : Rectangle).Covered :=
  globalBox2723 globalEscape1417

theorem globalCoverNode05428 : (⟨(31701 / 32768), (15851 / 16384), (-27585 / 16384), (-431 / 256)⟩ : Rectangle).Covered :=
  globalBox2724 globalEscape1418

theorem globalCoverNode05429 : (⟨(7925 / 8192), (15851 / 16384), (-27585 / 16384), (-431 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (31701 / 32768) globalCoverNode05427 globalCoverNode05428

theorem globalCoverNode05430 : (⟨(7925 / 8192), (15851 / 16384), (-13793 / 8192), (-431 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-27585 / 16384) globalCoverNode05426 globalCoverNode05429

theorem globalCoverNode05431 : (⟨(15851 / 16384), (3963 / 4096), (-13793 / 8192), (-27585 / 16384)⟩ : Rectangle).Covered :=
  globalBox2725 globalEscape1419

theorem globalCoverNode05432 : (⟨(15851 / 16384), (3963 / 4096), (-27585 / 16384), (-431 / 256)⟩ : Rectangle).Covered :=
  globalBox2726 globalRepelling1220

theorem globalCoverNode05433 : (⟨(15851 / 16384), (3963 / 4096), (-13793 / 8192), (-431 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-27585 / 16384) globalCoverNode05431 globalCoverNode05432

theorem globalCoverNode05434 : (⟨(7925 / 8192), (3963 / 4096), (-13793 / 8192), (-431 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (15851 / 16384) globalCoverNode05430 globalCoverNode05433

theorem globalCoverNode05435 : (⟨(7925 / 8192), (3963 / 4096), (-6897 / 4096), (-431 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-13793 / 8192) globalCoverNode05425 globalCoverNode05434

theorem globalCoverNode05436 : (⟨(1981 / 2048), (3963 / 4096), (-6897 / 4096), (-431 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (7925 / 8192) globalCoverNode05418 globalCoverNode05435

theorem globalCoverNode05437 : (⟨(1981 / 2048), (3963 / 4096), (-3449 / 2048), (-431 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-6897 / 4096) globalCoverNode05403 globalCoverNode05436

theorem globalCoverNode05438 : (⟨(3963 / 4096), (7927 / 8192), (-3449 / 2048), (-13795 / 8192)⟩ : Rectangle).Covered :=
  globalBox2727 globalEscape1420

theorem globalCoverNode05439 : (⟨(3963 / 4096), (7927 / 8192), (-13795 / 8192), (-6897 / 4096)⟩ : Rectangle).Covered :=
  globalBox2728 globalEscape1421

theorem globalCoverNode05440 : (⟨(3963 / 4096), (7927 / 8192), (-3449 / 2048), (-6897 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-13795 / 8192) globalCoverNode05438 globalCoverNode05439

theorem globalCoverNode05441 : (⟨(7927 / 8192), (991 / 1024), (-3449 / 2048), (-13795 / 8192)⟩ : Rectangle).Covered :=
  globalBox2729 globalEscape1422

theorem globalCoverNode05442 : (⟨(7927 / 8192), (991 / 1024), (-13795 / 8192), (-6897 / 4096)⟩ : Rectangle).Covered :=
  globalBox2730 globalEscape1423

theorem globalCoverNode05443 : (⟨(7927 / 8192), (991 / 1024), (-3449 / 2048), (-6897 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-13795 / 8192) globalCoverNode05441 globalCoverNode05442

theorem globalCoverNode05444 : (⟨(3963 / 4096), (991 / 1024), (-3449 / 2048), (-6897 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (7927 / 8192) globalCoverNode05440 globalCoverNode05443

theorem globalCoverNode05445 : (⟨(3963 / 4096), (7927 / 8192), (-6897 / 4096), (-13793 / 8192)⟩ : Rectangle).Covered :=
  globalBox2731 globalRepelling1221

theorem globalCoverNode05446 : (⟨(3963 / 4096), (7927 / 8192), (-13793 / 8192), (-431 / 256)⟩ : Rectangle).Covered :=
  globalBox2732 globalRepelling1222

theorem globalCoverNode05447 : (⟨(3963 / 4096), (7927 / 8192), (-6897 / 4096), (-431 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-13793 / 8192) globalCoverNode05445 globalCoverNode05446

theorem globalCoverNode05448 : (⟨(7927 / 8192), (991 / 1024), (-6897 / 4096), (-13793 / 8192)⟩ : Rectangle).Covered :=
  globalBox2733 globalRepelling1223

theorem globalCoverNode05449 : (⟨(7927 / 8192), (991 / 1024), (-13793 / 8192), (-431 / 256)⟩ : Rectangle).Covered :=
  globalBox2734 globalRepelling1224

theorem globalCoverNode05450 : (⟨(7927 / 8192), (991 / 1024), (-6897 / 4096), (-431 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-13793 / 8192) globalCoverNode05448 globalCoverNode05449

theorem globalCoverNode05451 : (⟨(3963 / 4096), (991 / 1024), (-6897 / 4096), (-431 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (7927 / 8192) globalCoverNode05447 globalCoverNode05450

theorem globalCoverNode05452 : (⟨(3963 / 4096), (991 / 1024), (-3449 / 2048), (-431 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-6897 / 4096) globalCoverNode05444 globalCoverNode05451

theorem globalCoverNode05453 : (⟨(1981 / 2048), (991 / 1024), (-3449 / 2048), (-431 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (3963 / 4096) globalCoverNode05437 globalCoverNode05452

theorem globalCoverNode05454 : (⟨(1981 / 2048), (991 / 1024), (-1725 / 1024), (-431 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-3449 / 2048) globalCoverNode05396 globalCoverNode05453

theorem globalCoverNode05455 : (⟨(495 / 512), (991 / 1024), (-1725 / 1024), (-431 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1981 / 2048) globalCoverNode05387 globalCoverNode05454

theorem globalCoverNode05456 : (⟨(495 / 512), (991 / 1024), (-863 / 512), (-431 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1725 / 1024) globalCoverNode05376 globalCoverNode05455

theorem globalCoverNode05457 : (⟨(991 / 1024), (1983 / 2048), (-863 / 512), (-3451 / 2048)⟩ : Rectangle).Covered :=
  globalBox2735 globalEscape1424

theorem globalCoverNode05458 : (⟨(991 / 1024), (1983 / 2048), (-3451 / 2048), (-1725 / 1024)⟩ : Rectangle).Covered :=
  globalBox2736 globalRepelling1225

theorem globalCoverNode05459 : (⟨(991 / 1024), (1983 / 2048), (-863 / 512), (-1725 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-3451 / 2048) globalCoverNode05457 globalCoverNode05458

theorem globalCoverNode05460 : (⟨(1983 / 2048), (31 / 32), (-863 / 512), (-3451 / 2048)⟩ : Rectangle).Covered :=
  globalBox2737 globalRepelling1226

theorem globalCoverNode05461 : (⟨(1983 / 2048), (31 / 32), (-3451 / 2048), (-1725 / 1024)⟩ : Rectangle).Covered :=
  globalBox2738 globalRepelling1227

theorem globalCoverNode05462 : (⟨(1983 / 2048), (31 / 32), (-863 / 512), (-1725 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-3451 / 2048) globalCoverNode05460 globalCoverNode05461

theorem globalCoverNode05463 : (⟨(991 / 1024), (31 / 32), (-863 / 512), (-1725 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1983 / 2048) globalCoverNode05459 globalCoverNode05462

theorem globalCoverNode05464 : (⟨(991 / 1024), (1983 / 2048), (-1725 / 1024), (-3449 / 2048)⟩ : Rectangle).Covered :=
  globalBox2739 globalRepelling1228

theorem globalCoverNode05465 : (⟨(991 / 1024), (1983 / 2048), (-3449 / 2048), (-431 / 256)⟩ : Rectangle).Covered :=
  globalBox2740 globalRepelling1229

theorem globalCoverNode05466 : (⟨(991 / 1024), (1983 / 2048), (-1725 / 1024), (-431 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-3449 / 2048) globalCoverNode05464 globalCoverNode05465

theorem globalCoverNode05467 : (⟨(1983 / 2048), (31 / 32), (-1725 / 1024), (-3449 / 2048)⟩ : Rectangle).Covered :=
  globalBox2741 globalRepelling1230

theorem globalCoverNode05468 : (⟨(1983 / 2048), (31 / 32), (-3449 / 2048), (-431 / 256)⟩ : Rectangle).Covered :=
  globalBox2742 globalRepelling1231

theorem globalCoverNode05469 : (⟨(1983 / 2048), (31 / 32), (-1725 / 1024), (-431 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-3449 / 2048) globalCoverNode05467 globalCoverNode05468

theorem globalCoverNode05470 : (⟨(991 / 1024), (31 / 32), (-1725 / 1024), (-431 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1983 / 2048) globalCoverNode05466 globalCoverNode05469

theorem globalCoverNode05471 : (⟨(991 / 1024), (31 / 32), (-863 / 512), (-431 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1725 / 1024) globalCoverNode05463 globalCoverNode05470

theorem globalCoverNode05472 : (⟨(495 / 512), (31 / 32), (-863 / 512), (-431 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (991 / 1024) globalCoverNode05456 globalCoverNode05471

theorem globalCoverNode05473 : (⟨(495 / 512), (31 / 32), (-27 / 16), (-431 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-863 / 512) globalCoverNode05369 globalCoverNode05472

theorem globalCoverNode05474 : (⟨(247 / 256), (31 / 32), (-27 / 16), (-431 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (495 / 512) globalCoverNode05362 globalCoverNode05473

theorem globalCoverNode05475 : (⟨(247 / 256), (989 / 1024), (-431 / 256), (-1723 / 1024)⟩ : Rectangle).Covered :=
  globalBox2743 globalEscape1425

theorem globalCoverNode05476 : (⟨(247 / 256), (989 / 1024), (-1723 / 1024), (-861 / 512)⟩ : Rectangle).Covered :=
  globalBox2744 globalRepelling1232

theorem globalCoverNode05477 : (⟨(247 / 256), (989 / 1024), (-431 / 256), (-861 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1723 / 1024) globalCoverNode05475 globalCoverNode05476

theorem globalCoverNode05478 : (⟨(989 / 1024), (1979 / 2048), (-431 / 256), (-3447 / 2048)⟩ : Rectangle).Covered :=
  globalBox2745 globalEscape1426

theorem globalCoverNode05479 : (⟨(989 / 1024), (1979 / 2048), (-3447 / 2048), (-1723 / 1024)⟩ : Rectangle).Covered :=
  globalBox2746 globalEscape1427

theorem globalCoverNode05480 : (⟨(989 / 1024), (1979 / 2048), (-431 / 256), (-1723 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-3447 / 2048) globalCoverNode05478 globalCoverNode05479

theorem globalCoverNode05481 : (⟨(1979 / 2048), (495 / 512), (-431 / 256), (-3447 / 2048)⟩ : Rectangle).Covered :=
  globalBox2747 globalRepelling1233

theorem globalCoverNode05482 : (⟨(1979 / 2048), (495 / 512), (-3447 / 2048), (-1723 / 1024)⟩ : Rectangle).Covered :=
  globalBox2748 globalRepelling1234

theorem globalCoverNode05483 : (⟨(1979 / 2048), (495 / 512), (-431 / 256), (-1723 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-3447 / 2048) globalCoverNode05481 globalCoverNode05482

theorem globalCoverNode05484 : (⟨(989 / 1024), (495 / 512), (-431 / 256), (-1723 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1979 / 2048) globalCoverNode05480 globalCoverNode05483

theorem globalCoverNode05485 : (⟨(989 / 1024), (495 / 512), (-1723 / 1024), (-861 / 512)⟩ : Rectangle).Covered :=
  globalBox2749 globalRepelling1235

theorem globalCoverNode05486 : (⟨(989 / 1024), (495 / 512), (-431 / 256), (-861 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1723 / 1024) globalCoverNode05484 globalCoverNode05485

theorem globalCoverNode05487 : (⟨(247 / 256), (495 / 512), (-431 / 256), (-861 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (989 / 1024) globalCoverNode05477 globalCoverNode05486

theorem globalCoverNode05488 : (⟨(247 / 256), (989 / 1024), (-861 / 512), (-1721 / 1024)⟩ : Rectangle).Covered :=
  globalBox2750 globalRepelling1236

theorem globalCoverNode05489 : (⟨(247 / 256), (989 / 1024), (-1721 / 1024), (-215 / 128)⟩ : Rectangle).Covered :=
  globalBox2751 globalRepelling1237

theorem globalCoverNode05490 : (⟨(247 / 256), (989 / 1024), (-861 / 512), (-215 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1721 / 1024) globalCoverNode05488 globalCoverNode05489

theorem globalCoverNode05491 : (⟨(989 / 1024), (495 / 512), (-861 / 512), (-1721 / 1024)⟩ : Rectangle).Covered :=
  globalBox2752 globalRepelling1238

theorem globalCoverNode05492 : (⟨(989 / 1024), (495 / 512), (-1721 / 1024), (-215 / 128)⟩ : Rectangle).Covered :=
  globalBox2753 globalRepelling1239

theorem globalCoverNode05493 : (⟨(989 / 1024), (495 / 512), (-861 / 512), (-215 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1721 / 1024) globalCoverNode05491 globalCoverNode05492

theorem globalCoverNode05494 : (⟨(247 / 256), (495 / 512), (-861 / 512), (-215 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (989 / 1024) globalCoverNode05490 globalCoverNode05493

theorem globalCoverNode05495 : (⟨(247 / 256), (495 / 512), (-431 / 256), (-215 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-861 / 512) globalCoverNode05487 globalCoverNode05494

theorem globalCoverNode05496 : (⟨(495 / 512), (3961 / 4096), (-431 / 256), (-6895 / 4096)⟩ : Rectangle).Covered :=
  globalBox2754 globalEscape1428

theorem globalCoverNode05497 : (⟨(495 / 512), (3961 / 4096), (-6895 / 4096), (-3447 / 2048)⟩ : Rectangle).Covered :=
  globalBox2755 globalRepelling1240

theorem globalCoverNode05498 : (⟨(495 / 512), (3961 / 4096), (-431 / 256), (-3447 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-6895 / 4096) globalCoverNode05496 globalCoverNode05497

theorem globalCoverNode05499 : (⟨(3961 / 4096), (7923 / 8192), (-431 / 256), (-13791 / 8192)⟩ : Rectangle).Covered :=
  globalBox2756 globalEscape1429

theorem globalCoverNode05500 : (⟨(3961 / 4096), (7923 / 8192), (-13791 / 8192), (-6895 / 4096)⟩ : Rectangle).Covered :=
  globalBox2757 globalRepelling1241

theorem globalCoverNode05501 : (⟨(3961 / 4096), (7923 / 8192), (-431 / 256), (-6895 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-13791 / 8192) globalCoverNode05499 globalCoverNode05500

theorem globalCoverNode05502 : (⟨(7923 / 8192), (1981 / 2048), (-431 / 256), (-13791 / 8192)⟩ : Rectangle).Covered :=
  globalBox2758 globalRepelling1242

theorem globalCoverNode05503 : (⟨(7923 / 8192), (15847 / 16384), (-13791 / 8192), (-27581 / 16384)⟩ : Rectangle).Covered :=
  globalBox2759 globalRepelling1243

theorem globalCoverNode05504 : (⟨(7923 / 8192), (15847 / 16384), (-27581 / 16384), (-6895 / 4096)⟩ : Rectangle).Covered :=
  globalBox2760 globalRepelling1244

theorem globalCoverNode05505 : (⟨(7923 / 8192), (15847 / 16384), (-13791 / 8192), (-6895 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-27581 / 16384) globalCoverNode05503 globalCoverNode05504

theorem globalCoverNode05506 : (⟨(15847 / 16384), (1981 / 2048), (-13791 / 8192), (-27581 / 16384)⟩ : Rectangle).Covered :=
  globalBox2761 globalRepelling1245

theorem globalCoverNode05507 : (⟨(15847 / 16384), (1981 / 2048), (-27581 / 16384), (-6895 / 4096)⟩ : Rectangle).Covered :=
  globalBox2762 globalRepelling1246

theorem globalCoverNode05508 : (⟨(15847 / 16384), (1981 / 2048), (-13791 / 8192), (-6895 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-27581 / 16384) globalCoverNode05506 globalCoverNode05507

theorem globalCoverNode05509 : (⟨(7923 / 8192), (1981 / 2048), (-13791 / 8192), (-6895 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (15847 / 16384) globalCoverNode05505 globalCoverNode05508

theorem globalCoverNode05510 : (⟨(7923 / 8192), (1981 / 2048), (-431 / 256), (-6895 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-13791 / 8192) globalCoverNode05502 globalCoverNode05509

theorem globalCoverNode05511 : (⟨(3961 / 4096), (1981 / 2048), (-431 / 256), (-6895 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (7923 / 8192) globalCoverNode05501 globalCoverNode05510

theorem globalCoverNode05512 : (⟨(3961 / 4096), (7923 / 8192), (-6895 / 4096), (-13789 / 8192)⟩ : Rectangle).Covered :=
  globalBox2763 globalRepelling1247

theorem globalCoverNode05513 : (⟨(3961 / 4096), (7923 / 8192), (-13789 / 8192), (-3447 / 2048)⟩ : Rectangle).Covered :=
  globalBox2764 globalRepelling1248

theorem globalCoverNode05514 : (⟨(3961 / 4096), (7923 / 8192), (-6895 / 4096), (-3447 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-13789 / 8192) globalCoverNode05512 globalCoverNode05513

theorem globalCoverNode05515 : (⟨(7923 / 8192), (15847 / 16384), (-6895 / 4096), (-27579 / 16384)⟩ : Rectangle).Covered :=
  globalBox2765 globalRepelling1249

theorem globalCoverNode05516 : (⟨(7923 / 8192), (15847 / 16384), (-27579 / 16384), (-13789 / 8192)⟩ : Rectangle).Covered :=
  globalBox2766 globalRepelling1250

theorem globalCoverNode05517 : (⟨(7923 / 8192), (15847 / 16384), (-6895 / 4096), (-13789 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-27579 / 16384) globalCoverNode05515 globalCoverNode05516

theorem globalCoverNode05518 : (⟨(15847 / 16384), (31695 / 32768), (-6895 / 4096), (-55159 / 32768)⟩ : Rectangle).Covered :=
  globalBox2767 globalRepelling1251

theorem globalCoverNode05519 : (⟨(15847 / 16384), (31695 / 32768), (-55159 / 32768), (-27579 / 16384)⟩ : Rectangle).Covered :=
  globalBox2768 globalRepelling1252

theorem globalCoverNode05520 : (⟨(15847 / 16384), (31695 / 32768), (-6895 / 4096), (-27579 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-55159 / 32768) globalCoverNode05518 globalCoverNode05519

theorem globalCoverNode05521 : (⟨(31695 / 32768), (1981 / 2048), (-6895 / 4096), (-55159 / 32768)⟩ : Rectangle).Covered :=
  globalBox2769 globalRepelling1253

theorem globalCoverNode05522 : (⟨(31695 / 32768), (1981 / 2048), (-55159 / 32768), (-27579 / 16384)⟩ : Rectangle).Covered :=
  globalBox2770 globalRepelling1254

theorem globalCoverNode05523 : (⟨(31695 / 32768), (1981 / 2048), (-6895 / 4096), (-27579 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-55159 / 32768) globalCoverNode05521 globalCoverNode05522

theorem globalCoverNode05524 : (⟨(15847 / 16384), (1981 / 2048), (-6895 / 4096), (-27579 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (31695 / 32768) globalCoverNode05520 globalCoverNode05523

theorem globalCoverNode05525 : (⟨(15847 / 16384), (1981 / 2048), (-27579 / 16384), (-13789 / 8192)⟩ : Rectangle).Covered :=
  globalBox2771 globalRepelling1255

theorem globalCoverNode05526 : (⟨(15847 / 16384), (1981 / 2048), (-6895 / 4096), (-13789 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-27579 / 16384) globalCoverNode05524 globalCoverNode05525

theorem globalCoverNode05527 : (⟨(7923 / 8192), (1981 / 2048), (-6895 / 4096), (-13789 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (15847 / 16384) globalCoverNode05517 globalCoverNode05526

theorem globalCoverNode05528 : (⟨(7923 / 8192), (1981 / 2048), (-13789 / 8192), (-3447 / 2048)⟩ : Rectangle).Covered :=
  globalBox2772 globalRepelling1256

theorem globalCoverNode05529 : (⟨(7923 / 8192), (1981 / 2048), (-6895 / 4096), (-3447 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-13789 / 8192) globalCoverNode05527 globalCoverNode05528

theorem globalCoverNode05530 : (⟨(3961 / 4096), (1981 / 2048), (-6895 / 4096), (-3447 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (7923 / 8192) globalCoverNode05514 globalCoverNode05529

theorem globalCoverNode05531 : (⟨(3961 / 4096), (1981 / 2048), (-431 / 256), (-3447 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-6895 / 4096) globalCoverNode05511 globalCoverNode05530

theorem globalCoverNode05532 : (⟨(495 / 512), (1981 / 2048), (-431 / 256), (-3447 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (3961 / 4096) globalCoverNode05498 globalCoverNode05531

theorem globalCoverNode05533 : (⟨(495 / 512), (3961 / 4096), (-3447 / 2048), (-6893 / 4096)⟩ : Rectangle).Covered :=
  globalBox2773 globalRepelling1257

theorem globalCoverNode05534 : (⟨(495 / 512), (3961 / 4096), (-6893 / 4096), (-1723 / 1024)⟩ : Rectangle).Covered :=
  globalBox2774 globalRepelling1258

theorem globalCoverNode05535 : (⟨(495 / 512), (3961 / 4096), (-3447 / 2048), (-1723 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-6893 / 4096) globalCoverNode05533 globalCoverNode05534

theorem globalCoverNode05536 : (⟨(3961 / 4096), (1981 / 2048), (-3447 / 2048), (-6893 / 4096)⟩ : Rectangle).Covered :=
  globalBox2775 globalRepelling1259

theorem globalCoverNode05537 : (⟨(3961 / 4096), (1981 / 2048), (-6893 / 4096), (-1723 / 1024)⟩ : Rectangle).Covered :=
  globalBox2776 globalRepelling1260

theorem globalCoverNode05538 : (⟨(3961 / 4096), (1981 / 2048), (-3447 / 2048), (-1723 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-6893 / 4096) globalCoverNode05536 globalCoverNode05537

theorem globalCoverNode05539 : (⟨(495 / 512), (1981 / 2048), (-3447 / 2048), (-1723 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (3961 / 4096) globalCoverNode05535 globalCoverNode05538

theorem globalCoverNode05540 : (⟨(495 / 512), (1981 / 2048), (-431 / 256), (-1723 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-3447 / 2048) globalCoverNode05532 globalCoverNode05539

theorem globalCoverNode05541 : (⟨(1981 / 2048), (15849 / 16384), (-431 / 256), (-27583 / 16384)⟩ : Rectangle).Covered :=
  globalBox2777 globalRepelling1261

theorem globalCoverNode05542 : (⟨(1981 / 2048), (31697 / 32768), (-27583 / 16384), (-55165 / 32768)⟩ : Rectangle).Covered :=
  globalBox2778 globalRepelling1262

theorem globalCoverNode05543 : (⟨(1981 / 2048), (31697 / 32768), (-55165 / 32768), (-13791 / 8192)⟩ : Rectangle).Covered :=
  globalBox2779 globalRepelling1263

theorem globalCoverNode05544 : (⟨(1981 / 2048), (31697 / 32768), (-27583 / 16384), (-13791 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-55165 / 32768) globalCoverNode05542 globalCoverNode05543

theorem globalCoverNode05545 : (⟨(31697 / 32768), (15849 / 16384), (-27583 / 16384), (-55165 / 32768)⟩ : Rectangle).Covered :=
  globalBox2780 globalRepelling1264

theorem globalCoverNode05546 : (⟨(31697 / 32768), (63395 / 65536), (-55165 / 32768), (-110329 / 65536)⟩ : Rectangle).Covered :=
  globalBox2781 globalEscape1430

theorem globalCoverNode05547 : (⟨(31697 / 32768), (63395 / 65536), (-110329 / 65536), (-13791 / 8192)⟩ : Rectangle).Covered :=
  globalBox2782 globalRepelling1265

theorem globalCoverNode05548 : (⟨(31697 / 32768), (63395 / 65536), (-55165 / 32768), (-13791 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-110329 / 65536) globalCoverNode05546 globalCoverNode05547

theorem globalCoverNode05549 : (⟨(63395 / 65536), (15849 / 16384), (-55165 / 32768), (-110329 / 65536)⟩ : Rectangle).Covered :=
  globalBox2783 globalEscape1431

theorem globalCoverNode05550 : (⟨(63395 / 65536), (15849 / 16384), (-110329 / 65536), (-13791 / 8192)⟩ : Rectangle).Covered :=
  globalBox2784 globalEscape1432

theorem globalCoverNode05551 : (⟨(63395 / 65536), (15849 / 16384), (-55165 / 32768), (-13791 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-110329 / 65536) globalCoverNode05549 globalCoverNode05550

theorem globalCoverNode05552 : (⟨(31697 / 32768), (15849 / 16384), (-55165 / 32768), (-13791 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (63395 / 65536) globalCoverNode05548 globalCoverNode05551

theorem globalCoverNode05553 : (⟨(31697 / 32768), (15849 / 16384), (-27583 / 16384), (-13791 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-55165 / 32768) globalCoverNode05545 globalCoverNode05552

theorem globalCoverNode05554 : (⟨(1981 / 2048), (15849 / 16384), (-27583 / 16384), (-13791 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (31697 / 32768) globalCoverNode05544 globalCoverNode05553

theorem globalCoverNode05555 : (⟨(1981 / 2048), (15849 / 16384), (-431 / 256), (-13791 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-27583 / 16384) globalCoverNode05541 globalCoverNode05554

theorem globalCoverNode05556 : (⟨(15849 / 16384), (31699 / 32768), (-431 / 256), (-55167 / 32768)⟩ : Rectangle).Covered :=
  globalBox2785 globalEscape1433

theorem globalCoverNode05557 : (⟨(15849 / 16384), (31699 / 32768), (-55167 / 32768), (-27583 / 16384)⟩ : Rectangle).Covered :=
  globalBox2786 globalEscape1434

theorem globalCoverNode05558 : (⟨(15849 / 16384), (31699 / 32768), (-431 / 256), (-27583 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-55167 / 32768) globalCoverNode05556 globalCoverNode05557

theorem globalCoverNode05559 : (⟨(31699 / 32768), (7925 / 8192), (-431 / 256), (-55167 / 32768)⟩ : Rectangle).Covered :=
  globalBox2787 globalEscape1435

theorem globalCoverNode05560 : (⟨(31699 / 32768), (7925 / 8192), (-55167 / 32768), (-27583 / 16384)⟩ : Rectangle).Covered :=
  globalBox2788 globalEscape1436

theorem globalCoverNode05561 : (⟨(31699 / 32768), (7925 / 8192), (-431 / 256), (-27583 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-55167 / 32768) globalCoverNode05559 globalCoverNode05560

theorem globalCoverNode05562 : (⟨(15849 / 16384), (7925 / 8192), (-431 / 256), (-27583 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (31699 / 32768) globalCoverNode05558 globalCoverNode05561

theorem globalCoverNode05563 : (⟨(15849 / 16384), (63397 / 65536), (-27583 / 16384), (-55165 / 32768)⟩ : Rectangle).Covered :=
  globalBox2789 globalEscape1437

theorem globalCoverNode05564 : (⟨(63397 / 65536), (31699 / 32768), (-27583 / 16384), (-55165 / 32768)⟩ : Rectangle).Covered :=
  globalBox2790 globalEscape1438

theorem globalCoverNode05565 : (⟨(15849 / 16384), (31699 / 32768), (-27583 / 16384), (-55165 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (63397 / 65536) globalCoverNode05563 globalCoverNode05564

theorem globalCoverNode05566 : (⟨(15849 / 16384), (63397 / 65536), (-55165 / 32768), (-110329 / 65536)⟩ : Rectangle).Covered :=
  globalBox2791 globalEscape1439

theorem globalCoverNode05567 : (⟨(15849 / 16384), (63397 / 65536), (-110329 / 65536), (-13791 / 8192)⟩ : Rectangle).Covered :=
  globalBox2792 globalEscape1440

theorem globalCoverNode05568 : (⟨(15849 / 16384), (63397 / 65536), (-55165 / 32768), (-13791 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-110329 / 65536) globalCoverNode05566 globalCoverNode05567

theorem globalCoverNode05569 : (⟨(63397 / 65536), (31699 / 32768), (-55165 / 32768), (-13791 / 8192)⟩ : Rectangle).Covered :=
  globalBox2793 globalEscape1441

theorem globalCoverNode05570 : (⟨(15849 / 16384), (31699 / 32768), (-55165 / 32768), (-13791 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (63397 / 65536) globalCoverNode05568 globalCoverNode05569

theorem globalCoverNode05571 : (⟨(15849 / 16384), (31699 / 32768), (-27583 / 16384), (-13791 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-55165 / 32768) globalCoverNode05565 globalCoverNode05570

theorem globalCoverNode05572 : (⟨(31699 / 32768), (7925 / 8192), (-27583 / 16384), (-55165 / 32768)⟩ : Rectangle).Covered :=
  globalBox2794 globalEscape1442

theorem globalCoverNode05573 : (⟨(31699 / 32768), (7925 / 8192), (-55165 / 32768), (-13791 / 8192)⟩ : Rectangle).Covered :=
  globalBox2795 globalRepelling1266

theorem globalCoverNode05574 : (⟨(31699 / 32768), (7925 / 8192), (-27583 / 16384), (-13791 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-55165 / 32768) globalCoverNode05572 globalCoverNode05573

theorem globalCoverNode05575 : (⟨(15849 / 16384), (7925 / 8192), (-27583 / 16384), (-13791 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (31699 / 32768) globalCoverNode05571 globalCoverNode05574

theorem globalCoverNode05576 : (⟨(15849 / 16384), (7925 / 8192), (-431 / 256), (-13791 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-27583 / 16384) globalCoverNode05562 globalCoverNode05575

theorem globalCoverNode05577 : (⟨(1981 / 2048), (7925 / 8192), (-431 / 256), (-13791 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (15849 / 16384) globalCoverNode05555 globalCoverNode05576

theorem globalCoverNode05578 : (⟨(1981 / 2048), (31697 / 32768), (-13791 / 8192), (-55163 / 32768)⟩ : Rectangle).Covered :=
  globalBox2796 globalRepelling1267

theorem globalCoverNode05579 : (⟨(1981 / 2048), (31697 / 32768), (-55163 / 32768), (-27581 / 16384)⟩ : Rectangle).Covered :=
  globalBox2797 globalRepelling1268

theorem globalCoverNode05580 : (⟨(1981 / 2048), (31697 / 32768), (-13791 / 8192), (-27581 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-55163 / 32768) globalCoverNode05578 globalCoverNode05579

theorem globalCoverNode05581 : (⟨(31697 / 32768), (63395 / 65536), (-13791 / 8192), (-110327 / 65536)⟩ : Rectangle).Covered :=
  globalBox2798 globalRepelling1269

theorem globalCoverNode05582 : (⟨(31697 / 32768), (63395 / 65536), (-110327 / 65536), (-55163 / 32768)⟩ : Rectangle).Covered :=
  globalBox2799 globalRepelling1270

theorem globalCoverNode05583 : (⟨(31697 / 32768), (63395 / 65536), (-13791 / 8192), (-55163 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-110327 / 65536) globalCoverNode05581 globalCoverNode05582

theorem globalCoverNode05584 : (⟨(63395 / 65536), (126791 / 131072), (-13791 / 8192), (-110327 / 65536)⟩ : Rectangle).Covered :=
  globalBox2800 globalEscape1443

theorem globalCoverNode05585 : (⟨(126791 / 131072), (15849 / 16384), (-13791 / 8192), (-110327 / 65536)⟩ : Rectangle).Covered :=
  globalBox2801 globalEscape1444

theorem globalCoverNode05586 : (⟨(63395 / 65536), (15849 / 16384), (-13791 / 8192), (-110327 / 65536)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (126791 / 131072) globalCoverNode05584 globalCoverNode05585

theorem globalCoverNode05587 : (⟨(63395 / 65536), (126791 / 131072), (-110327 / 65536), (-55163 / 32768)⟩ : Rectangle).Covered :=
  globalBox2802 globalNotCommon03

theorem globalCoverNode05588 : (⟨(126791 / 131072), (15849 / 16384), (-110327 / 65536), (-55163 / 32768)⟩ : Rectangle).Covered :=
  globalBox2803 globalNotCommon03

theorem globalCoverNode05589 : (⟨(63395 / 65536), (15849 / 16384), (-110327 / 65536), (-55163 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (126791 / 131072) globalCoverNode05587 globalCoverNode05588

theorem globalCoverNode05590 : (⟨(63395 / 65536), (15849 / 16384), (-13791 / 8192), (-55163 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-110327 / 65536) globalCoverNode05586 globalCoverNode05589

theorem globalCoverNode05591 : (⟨(31697 / 32768), (15849 / 16384), (-13791 / 8192), (-55163 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (63395 / 65536) globalCoverNode05583 globalCoverNode05590

theorem globalCoverNode05592 : (⟨(31697 / 32768), (15849 / 16384), (-55163 / 32768), (-27581 / 16384)⟩ : Rectangle).Covered :=
  globalBox2804 globalNotCommon03

theorem globalCoverNode05593 : (⟨(31697 / 32768), (15849 / 16384), (-13791 / 8192), (-27581 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-55163 / 32768) globalCoverNode05591 globalCoverNode05592

theorem globalCoverNode05594 : (⟨(1981 / 2048), (15849 / 16384), (-13791 / 8192), (-27581 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (31697 / 32768) globalCoverNode05580 globalCoverNode05593

theorem globalCoverNode05595 : (⟨(1981 / 2048), (15849 / 16384), (-27581 / 16384), (-6895 / 4096)⟩ : Rectangle).Covered :=
  globalBox2805 globalNotCommon03

theorem globalCoverNode05596 : (⟨(1981 / 2048), (15849 / 16384), (-13791 / 8192), (-6895 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-27581 / 16384) globalCoverNode05594 globalCoverNode05595

theorem globalCoverNode05597 : (⟨(15849 / 16384), (7925 / 8192), (-13791 / 8192), (-6895 / 4096)⟩ : Rectangle).Covered :=
  globalBox2806 globalNotCommon03

theorem globalCoverNode05598 : (⟨(1981 / 2048), (7925 / 8192), (-13791 / 8192), (-6895 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (15849 / 16384) globalCoverNode05596 globalCoverNode05597

theorem globalCoverNode05599 : (⟨(1981 / 2048), (7925 / 8192), (-431 / 256), (-6895 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-13791 / 8192) globalCoverNode05577 globalCoverNode05598

theorem globalCoverNode05600 : (⟨(7925 / 8192), (3963 / 4096), (-431 / 256), (-6895 / 4096)⟩ : Rectangle).Covered :=
  globalBox2807 globalNotCommon03

theorem globalCoverNode05601 : (⟨(1981 / 2048), (3963 / 4096), (-431 / 256), (-6895 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (7925 / 8192) globalCoverNode05599 globalCoverNode05600

theorem globalCoverNode05602 : (⟨(1981 / 2048), (3963 / 4096), (-6895 / 4096), (-3447 / 2048)⟩ : Rectangle).Covered :=
  globalBox2808 globalNotCommon03

theorem globalCoverNode05603 : (⟨(1981 / 2048), (3963 / 4096), (-431 / 256), (-3447 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-6895 / 4096) globalCoverNode05601 globalCoverNode05602

theorem globalCoverNode05604 : (⟨(3963 / 4096), (991 / 1024), (-431 / 256), (-3447 / 2048)⟩ : Rectangle).Covered :=
  globalBox2809 globalNotCommon03

theorem globalCoverNode05605 : (⟨(1981 / 2048), (991 / 1024), (-431 / 256), (-3447 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (3963 / 4096) globalCoverNode05603 globalCoverNode05604

theorem globalCoverNode05606 : (⟨(1981 / 2048), (991 / 1024), (-3447 / 2048), (-1723 / 1024)⟩ : Rectangle).Covered :=
  globalBox2810 globalNotCommon03

theorem globalCoverNode05607 : (⟨(1981 / 2048), (991 / 1024), (-431 / 256), (-1723 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-3447 / 2048) globalCoverNode05605 globalCoverNode05606

theorem globalCoverNode05608 : (⟨(495 / 512), (991 / 1024), (-431 / 256), (-1723 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1981 / 2048) globalCoverNode05540 globalCoverNode05607

theorem globalCoverNode05609 : (⟨(495 / 512), (991 / 1024), (-1723 / 1024), (-861 / 512)⟩ : Rectangle).Covered :=
  globalBox2811 globalRepelling1271

theorem globalCoverNode05610 : (⟨(495 / 512), (991 / 1024), (-431 / 256), (-861 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1723 / 1024) globalCoverNode05608 globalCoverNode05609

theorem globalCoverNode05611 : (⟨(991 / 1024), (31 / 32), (-431 / 256), (-1723 / 1024)⟩ : Rectangle).Covered :=
  globalBox2812 globalRepelling1272

theorem globalCoverNode05612 : (⟨(991 / 1024), (31 / 32), (-1723 / 1024), (-861 / 512)⟩ : Rectangle).Covered :=
  globalBox2813 globalRepelling1273

theorem globalCoverNode05613 : (⟨(991 / 1024), (31 / 32), (-431 / 256), (-861 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1723 / 1024) globalCoverNode05611 globalCoverNode05612

theorem globalCoverNode05614 : (⟨(495 / 512), (31 / 32), (-431 / 256), (-861 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (991 / 1024) globalCoverNode05610 globalCoverNode05613

theorem globalCoverNode05615 : (⟨(495 / 512), (31 / 32), (-861 / 512), (-215 / 128)⟩ : Rectangle).Covered :=
  globalBox2814 globalRepelling1274

theorem globalCoverNode05616 : (⟨(495 / 512), (31 / 32), (-431 / 256), (-215 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-861 / 512) globalCoverNode05614 globalCoverNode05615

theorem globalCoverNode05617 : (⟨(247 / 256), (31 / 32), (-431 / 256), (-215 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (495 / 512) globalCoverNode05495 globalCoverNode05616

theorem globalCoverNode05618 : (⟨(247 / 256), (31 / 32), (-27 / 16), (-215 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-431 / 256) globalCoverNode05474 globalCoverNode05617

theorem globalCoverNode05619 : (⟨(123 / 128), (31 / 32), (-27 / 16), (-215 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (247 / 256) globalCoverNode05355 globalCoverNode05618

theorem globalCoverNode05620 : (⟨(123 / 128), (247 / 256), (-215 / 128), (-429 / 256)⟩ : Rectangle).Covered :=
  globalBox2815 globalRepelling1275

theorem globalCoverNode05621 : (⟨(123 / 128), (247 / 256), (-429 / 256), (-107 / 64)⟩ : Rectangle).Covered :=
  globalBox2816 globalRepelling1276

theorem globalCoverNode05622 : (⟨(123 / 128), (247 / 256), (-215 / 128), (-107 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-429 / 256) globalCoverNode05620 globalCoverNode05621

theorem globalCoverNode05623 : (⟨(247 / 256), (31 / 32), (-215 / 128), (-429 / 256)⟩ : Rectangle).Covered :=
  globalBox2817 globalRepelling1277

theorem globalCoverNode05624 : (⟨(247 / 256), (31 / 32), (-429 / 256), (-107 / 64)⟩ : Rectangle).Covered :=
  globalBox2818 globalRepelling1278

theorem globalCoverNode05625 : (⟨(247 / 256), (31 / 32), (-215 / 128), (-107 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-429 / 256) globalCoverNode05623 globalCoverNode05624

theorem globalCoverNode05626 : (⟨(123 / 128), (31 / 32), (-215 / 128), (-107 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (247 / 256) globalCoverNode05622 globalCoverNode05625

theorem globalCoverNode05627 : (⟨(123 / 128), (31 / 32), (-27 / 16), (-107 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-215 / 128) globalCoverNode05619 globalCoverNode05626

theorem globalCoverNode05628 : (⟨(61 / 64), (31 / 32), (-27 / 16), (-107 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (123 / 128) globalCoverNode05342 globalCoverNode05627

theorem globalCoverNode05629 : (⟨(61 / 64), (123 / 128), (-107 / 64), (-213 / 128)⟩ : Rectangle).Covered :=
  globalBox2819 globalRepelling1279

theorem globalCoverNode05630 : (⟨(61 / 64), (123 / 128), (-213 / 128), (-53 / 32)⟩ : Rectangle).Covered :=
  globalBox2820 globalRepelling1280

theorem globalCoverNode05631 : (⟨(61 / 64), (123 / 128), (-107 / 64), (-53 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-213 / 128) globalCoverNode05629 globalCoverNode05630

end Submission.Obl.characteristic_ray_cover_lower_half.GlobalParameterCover
