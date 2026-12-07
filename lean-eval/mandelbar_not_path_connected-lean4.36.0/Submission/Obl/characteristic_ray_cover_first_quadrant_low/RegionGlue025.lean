import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalBoxBatch025
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalBoxBatch026
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalEscapeBatch012
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalNotCommonCertificates
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalRepellingBatch0193
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalRepellingBatch0194
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalRepellingBatch0195
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalRepellingBatch0196
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalRepellingBatch0197
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalRepellingBatch0198
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.RegionGlue024

open Submission.Obl.attachment_periodic_access_height
open Complex Set Filter Topology Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalParameterCover

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalCoverNode06400 : (⟨(1265 / 4096), (633 / 2048), (1755 / 2048), (3511 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (2531 / 8192) globalCoverNode06336 globalCoverNode06399

theorem globalCoverNode06401 : (⟨(1265 / 4096), (633 / 2048), (3511 / 4096), (439 / 512)⟩ : Rectangle).Covered :=
  globalBox3209 globalNotCommon04

theorem globalCoverNode06402 : (⟨(1265 / 4096), (633 / 2048), (1755 / 2048), (439 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3511 / 4096) globalCoverNode06400 globalCoverNode06401

theorem globalCoverNode06403 : (⟨(79 / 256), (633 / 2048), (1755 / 2048), (439 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1265 / 4096) globalCoverNode06327 globalCoverNode06402

theorem globalCoverNode06404 : (⟨(79 / 256), (633 / 2048), (877 / 1024), (439 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1755 / 2048) globalCoverNode06324 globalCoverNode06403

theorem globalCoverNode06405 : (⟨(633 / 2048), (317 / 1024), (877 / 1024), (439 / 512)⟩ : Rectangle).Covered :=
  globalBox3210 globalNotCommon04

theorem globalCoverNode06406 : (⟨(79 / 256), (317 / 1024), (877 / 1024), (439 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (633 / 2048) globalCoverNode06404 globalCoverNode06405

theorem globalCoverNode06407 : (⟨(79 / 256), (317 / 1024), (219 / 256), (439 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (877 / 1024) globalCoverNode06287 globalCoverNode06406

theorem globalCoverNode06408 : (⟨(317 / 1024), (159 / 512), (219 / 256), (877 / 1024)⟩ : Rectangle).Covered :=
  globalBox3211 globalRepelling1544

theorem globalCoverNode06409 : (⟨(317 / 1024), (635 / 2048), (877 / 1024), (1755 / 2048)⟩ : Rectangle).Covered :=
  globalBox3212 globalRepelling1545

theorem globalCoverNode06410 : (⟨(317 / 1024), (635 / 2048), (1755 / 2048), (439 / 512)⟩ : Rectangle).Covered :=
  globalBox3213 globalRepelling1546

theorem globalCoverNode06411 : (⟨(317 / 1024), (635 / 2048), (877 / 1024), (439 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1755 / 2048) globalCoverNode06409 globalCoverNode06410

theorem globalCoverNode06412 : (⟨(635 / 2048), (159 / 512), (877 / 1024), (1755 / 2048)⟩ : Rectangle).Covered :=
  globalBox3214 globalRepelling1547

theorem globalCoverNode06413 : (⟨(635 / 2048), (159 / 512), (1755 / 2048), (439 / 512)⟩ : Rectangle).Covered :=
  globalBox3215 globalRepelling1548

theorem globalCoverNode06414 : (⟨(635 / 2048), (159 / 512), (877 / 1024), (439 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1755 / 2048) globalCoverNode06412 globalCoverNode06413

theorem globalCoverNode06415 : (⟨(317 / 1024), (159 / 512), (877 / 1024), (439 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (635 / 2048) globalCoverNode06411 globalCoverNode06414

theorem globalCoverNode06416 : (⟨(317 / 1024), (159 / 512), (219 / 256), (439 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (877 / 1024) globalCoverNode06408 globalCoverNode06415

theorem globalCoverNode06417 : (⟨(79 / 256), (159 / 512), (219 / 256), (439 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (317 / 1024) globalCoverNode06407 globalCoverNode06416

theorem globalCoverNode06418 : (⟨(79 / 256), (633 / 2048), (439 / 512), (1757 / 2048)⟩ : Rectangle).Covered :=
  globalBox3216 globalNotCommon04

theorem globalCoverNode06419 : (⟨(79 / 256), (633 / 2048), (1757 / 2048), (879 / 1024)⟩ : Rectangle).Covered :=
  globalBox3217 globalRepelling1549

theorem globalCoverNode06420 : (⟨(79 / 256), (633 / 2048), (439 / 512), (879 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1757 / 2048) globalCoverNode06418 globalCoverNode06419

theorem globalCoverNode06421 : (⟨(633 / 2048), (317 / 1024), (439 / 512), (1757 / 2048)⟩ : Rectangle).Covered :=
  globalBox3218 globalNotCommon04

theorem globalCoverNode06422 : (⟨(633 / 2048), (1267 / 4096), (1757 / 2048), (3515 / 4096)⟩ : Rectangle).Covered :=
  globalBox3219 globalRepelling1550

theorem globalCoverNode06423 : (⟨(633 / 2048), (1267 / 4096), (3515 / 4096), (879 / 1024)⟩ : Rectangle).Covered :=
  globalBox3220 globalRepelling1551

theorem globalCoverNode06424 : (⟨(633 / 2048), (1267 / 4096), (1757 / 2048), (879 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3515 / 4096) globalCoverNode06422 globalCoverNode06423

theorem globalCoverNode06425 : (⟨(1267 / 4096), (2535 / 8192), (1757 / 2048), (7029 / 8192)⟩ : Rectangle).Covered :=
  globalBox3221 globalRepelling1552

theorem globalCoverNode06426 : (⟨(1267 / 4096), (2535 / 8192), (7029 / 8192), (3515 / 4096)⟩ : Rectangle).Covered :=
  globalBox3222 globalRepelling1553

theorem globalCoverNode06427 : (⟨(1267 / 4096), (2535 / 8192), (1757 / 2048), (3515 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7029 / 8192) globalCoverNode06425 globalCoverNode06426

theorem globalCoverNode06428 : (⟨(2535 / 8192), (5071 / 16384), (1757 / 2048), (14057 / 16384)⟩ : Rectangle).Covered :=
  globalBox3223 globalNotCommon04

theorem globalCoverNode06429 : (⟨(2535 / 8192), (5071 / 16384), (14057 / 16384), (7029 / 8192)⟩ : Rectangle).Covered :=
  globalBox3224 globalRepelling1554

theorem globalCoverNode06430 : (⟨(2535 / 8192), (5071 / 16384), (1757 / 2048), (7029 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (14057 / 16384) globalCoverNode06428 globalCoverNode06429

theorem globalCoverNode06431 : (⟨(5071 / 16384), (10143 / 32768), (1757 / 2048), (14057 / 16384)⟩ : Rectangle).Covered :=
  globalBox3225 globalNotCommon04

theorem globalCoverNode06432 : (⟨(10143 / 32768), (317 / 1024), (1757 / 2048), (28113 / 32768)⟩ : Rectangle).Covered :=
  globalBox3226 globalNotCommon04

theorem globalCoverNode06433 : (⟨(10143 / 32768), (317 / 1024), (28113 / 32768), (14057 / 16384)⟩ : Rectangle).Covered :=
  globalBox3227 globalEscape1551

theorem globalCoverNode06434 : (⟨(10143 / 32768), (317 / 1024), (1757 / 2048), (14057 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (28113 / 32768) globalCoverNode06432 globalCoverNode06433

theorem globalCoverNode06435 : (⟨(5071 / 16384), (317 / 1024), (1757 / 2048), (14057 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (10143 / 32768) globalCoverNode06431 globalCoverNode06434

theorem globalCoverNode06436 : (⟨(5071 / 16384), (317 / 1024), (14057 / 16384), (7029 / 8192)⟩ : Rectangle).Covered :=
  globalBox3228 globalRepelling1555

theorem globalCoverNode06437 : (⟨(5071 / 16384), (317 / 1024), (1757 / 2048), (7029 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (14057 / 16384) globalCoverNode06435 globalCoverNode06436

theorem globalCoverNode06438 : (⟨(2535 / 8192), (317 / 1024), (1757 / 2048), (7029 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (5071 / 16384) globalCoverNode06430 globalCoverNode06437

theorem globalCoverNode06439 : (⟨(2535 / 8192), (5071 / 16384), (7029 / 8192), (14059 / 16384)⟩ : Rectangle).Covered :=
  globalBox3229 globalRepelling1556

theorem globalCoverNode06440 : (⟨(2535 / 8192), (5071 / 16384), (14059 / 16384), (3515 / 4096)⟩ : Rectangle).Covered :=
  globalBox3230 globalRepelling1557

theorem globalCoverNode06441 : (⟨(2535 / 8192), (5071 / 16384), (7029 / 8192), (3515 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (14059 / 16384) globalCoverNode06439 globalCoverNode06440

theorem globalCoverNode06442 : (⟨(5071 / 16384), (317 / 1024), (7029 / 8192), (14059 / 16384)⟩ : Rectangle).Covered :=
  globalBox3231 globalRepelling1558

theorem globalCoverNode06443 : (⟨(5071 / 16384), (317 / 1024), (14059 / 16384), (3515 / 4096)⟩ : Rectangle).Covered :=
  globalBox3232 globalRepelling1559

theorem globalCoverNode06444 : (⟨(5071 / 16384), (317 / 1024), (7029 / 8192), (3515 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (14059 / 16384) globalCoverNode06442 globalCoverNode06443

theorem globalCoverNode06445 : (⟨(2535 / 8192), (317 / 1024), (7029 / 8192), (3515 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (5071 / 16384) globalCoverNode06441 globalCoverNode06444

theorem globalCoverNode06446 : (⟨(2535 / 8192), (317 / 1024), (1757 / 2048), (3515 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7029 / 8192) globalCoverNode06438 globalCoverNode06445

theorem globalCoverNode06447 : (⟨(1267 / 4096), (317 / 1024), (1757 / 2048), (3515 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (2535 / 8192) globalCoverNode06427 globalCoverNode06446

theorem globalCoverNode06448 : (⟨(1267 / 4096), (2535 / 8192), (3515 / 4096), (7031 / 8192)⟩ : Rectangle).Covered :=
  globalBox3233 globalRepelling1560

theorem globalCoverNode06449 : (⟨(1267 / 4096), (2535 / 8192), (7031 / 8192), (879 / 1024)⟩ : Rectangle).Covered :=
  globalBox3234 globalRepelling1561

theorem globalCoverNode06450 : (⟨(1267 / 4096), (2535 / 8192), (3515 / 4096), (879 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7031 / 8192) globalCoverNode06448 globalCoverNode06449

theorem globalCoverNode06451 : (⟨(2535 / 8192), (317 / 1024), (3515 / 4096), (7031 / 8192)⟩ : Rectangle).Covered :=
  globalBox3235 globalRepelling1562

theorem globalCoverNode06452 : (⟨(2535 / 8192), (317 / 1024), (7031 / 8192), (879 / 1024)⟩ : Rectangle).Covered :=
  globalBox3236 globalRepelling1563

theorem globalCoverNode06453 : (⟨(2535 / 8192), (317 / 1024), (3515 / 4096), (879 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7031 / 8192) globalCoverNode06451 globalCoverNode06452

theorem globalCoverNode06454 : (⟨(1267 / 4096), (317 / 1024), (3515 / 4096), (879 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (2535 / 8192) globalCoverNode06450 globalCoverNode06453

theorem globalCoverNode06455 : (⟨(1267 / 4096), (317 / 1024), (1757 / 2048), (879 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3515 / 4096) globalCoverNode06447 globalCoverNode06454

theorem globalCoverNode06456 : (⟨(633 / 2048), (317 / 1024), (1757 / 2048), (879 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1267 / 4096) globalCoverNode06424 globalCoverNode06455

theorem globalCoverNode06457 : (⟨(633 / 2048), (317 / 1024), (439 / 512), (879 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1757 / 2048) globalCoverNode06421 globalCoverNode06456

theorem globalCoverNode06458 : (⟨(79 / 256), (317 / 1024), (439 / 512), (879 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (633 / 2048) globalCoverNode06420 globalCoverNode06457

theorem globalCoverNode06459 : (⟨(79 / 256), (633 / 2048), (879 / 1024), (1759 / 2048)⟩ : Rectangle).Covered :=
  globalBox3237 globalRepelling1564

theorem globalCoverNode06460 : (⟨(79 / 256), (633 / 2048), (1759 / 2048), (55 / 64)⟩ : Rectangle).Covered :=
  globalBox3238 globalRepelling1565

theorem globalCoverNode06461 : (⟨(79 / 256), (633 / 2048), (879 / 1024), (55 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1759 / 2048) globalCoverNode06459 globalCoverNode06460

theorem globalCoverNode06462 : (⟨(633 / 2048), (1267 / 4096), (879 / 1024), (3517 / 4096)⟩ : Rectangle).Covered :=
  globalBox3239 globalRepelling1566

theorem globalCoverNode06463 : (⟨(633 / 2048), (1267 / 4096), (3517 / 4096), (1759 / 2048)⟩ : Rectangle).Covered :=
  globalBox3240 globalRepelling1567

theorem globalCoverNode06464 : (⟨(633 / 2048), (1267 / 4096), (879 / 1024), (1759 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3517 / 4096) globalCoverNode06462 globalCoverNode06463

theorem globalCoverNode06465 : (⟨(1267 / 4096), (317 / 1024), (879 / 1024), (3517 / 4096)⟩ : Rectangle).Covered :=
  globalBox3241 globalRepelling1568

theorem globalCoverNode06466 : (⟨(1267 / 4096), (317 / 1024), (3517 / 4096), (1759 / 2048)⟩ : Rectangle).Covered :=
  globalBox3242 globalRepelling1569

theorem globalCoverNode06467 : (⟨(1267 / 4096), (317 / 1024), (879 / 1024), (1759 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3517 / 4096) globalCoverNode06465 globalCoverNode06466

theorem globalCoverNode06468 : (⟨(633 / 2048), (317 / 1024), (879 / 1024), (1759 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1267 / 4096) globalCoverNode06464 globalCoverNode06467

theorem globalCoverNode06469 : (⟨(633 / 2048), (317 / 1024), (1759 / 2048), (55 / 64)⟩ : Rectangle).Covered :=
  globalBox3243 globalRepelling1570

theorem globalCoverNode06470 : (⟨(633 / 2048), (317 / 1024), (879 / 1024), (55 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1759 / 2048) globalCoverNode06468 globalCoverNode06469

theorem globalCoverNode06471 : (⟨(79 / 256), (317 / 1024), (879 / 1024), (55 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (633 / 2048) globalCoverNode06461 globalCoverNode06470

theorem globalCoverNode06472 : (⟨(79 / 256), (317 / 1024), (439 / 512), (55 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (879 / 1024) globalCoverNode06458 globalCoverNode06471

theorem globalCoverNode06473 : (⟨(317 / 1024), (1269 / 4096), (439 / 512), (3513 / 4096)⟩ : Rectangle).Covered :=
  globalBox3244 globalNotCommon04

theorem globalCoverNode06474 : (⟨(317 / 1024), (2537 / 8192), (3513 / 4096), (7027 / 8192)⟩ : Rectangle).Covered :=
  globalBox3245 globalNotCommon04

theorem globalCoverNode06475 : (⟨(317 / 1024), (5073 / 16384), (7027 / 8192), (1757 / 2048)⟩ : Rectangle).Covered :=
  globalBox3246 globalNotCommon04

theorem globalCoverNode06476 : (⟨(5073 / 16384), (2537 / 8192), (7027 / 8192), (14055 / 16384)⟩ : Rectangle).Covered :=
  globalBox3247 globalNotCommon04

theorem globalCoverNode06477 : (⟨(5073 / 16384), (10147 / 32768), (14055 / 16384), (28111 / 32768)⟩ : Rectangle).Covered :=
  globalBox3248 globalNotCommon04

theorem globalCoverNode06478 : (⟨(5073 / 16384), (10147 / 32768), (28111 / 32768), (1757 / 2048)⟩ : Rectangle).Covered :=
  globalBox3249 globalEscape1552

theorem globalCoverNode06479 : (⟨(5073 / 16384), (10147 / 32768), (14055 / 16384), (1757 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (28111 / 32768) globalCoverNode06477 globalCoverNode06478

theorem globalCoverNode06480 : (⟨(10147 / 32768), (2537 / 8192), (14055 / 16384), (28111 / 32768)⟩ : Rectangle).Covered :=
  globalBox3250 globalEscape1553

theorem globalCoverNode06481 : (⟨(10147 / 32768), (2537 / 8192), (28111 / 32768), (1757 / 2048)⟩ : Rectangle).Covered :=
  globalBox3251 globalEscape1554

theorem globalCoverNode06482 : (⟨(10147 / 32768), (2537 / 8192), (14055 / 16384), (1757 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (28111 / 32768) globalCoverNode06480 globalCoverNode06481

theorem globalCoverNode06483 : (⟨(5073 / 16384), (2537 / 8192), (14055 / 16384), (1757 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (10147 / 32768) globalCoverNode06479 globalCoverNode06482

theorem globalCoverNode06484 : (⟨(5073 / 16384), (2537 / 8192), (7027 / 8192), (1757 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (14055 / 16384) globalCoverNode06476 globalCoverNode06483

theorem globalCoverNode06485 : (⟨(317 / 1024), (2537 / 8192), (7027 / 8192), (1757 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (5073 / 16384) globalCoverNode06475 globalCoverNode06484

theorem globalCoverNode06486 : (⟨(317 / 1024), (2537 / 8192), (3513 / 4096), (1757 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7027 / 8192) globalCoverNode06474 globalCoverNode06485

theorem globalCoverNode06487 : (⟨(2537 / 8192), (1269 / 4096), (3513 / 4096), (7027 / 8192)⟩ : Rectangle).Covered :=
  globalBox3252 globalRepelling1571

theorem globalCoverNode06488 : (⟨(2537 / 8192), (5075 / 16384), (7027 / 8192), (14055 / 16384)⟩ : Rectangle).Covered :=
  globalBox3253 globalRepelling1572

theorem globalCoverNode06489 : (⟨(2537 / 8192), (5075 / 16384), (14055 / 16384), (1757 / 2048)⟩ : Rectangle).Covered :=
  globalBox3254 globalRepelling1573

theorem globalCoverNode06490 : (⟨(2537 / 8192), (5075 / 16384), (7027 / 8192), (1757 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (14055 / 16384) globalCoverNode06488 globalCoverNode06489

theorem globalCoverNode06491 : (⟨(5075 / 16384), (1269 / 4096), (7027 / 8192), (14055 / 16384)⟩ : Rectangle).Covered :=
  globalBox3255 globalRepelling1574

theorem globalCoverNode06492 : (⟨(5075 / 16384), (1269 / 4096), (14055 / 16384), (1757 / 2048)⟩ : Rectangle).Covered :=
  globalBox3256 globalRepelling1575

theorem globalCoverNode06493 : (⟨(5075 / 16384), (1269 / 4096), (7027 / 8192), (1757 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (14055 / 16384) globalCoverNode06491 globalCoverNode06492

theorem globalCoverNode06494 : (⟨(2537 / 8192), (1269 / 4096), (7027 / 8192), (1757 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (5075 / 16384) globalCoverNode06490 globalCoverNode06493

theorem globalCoverNode06495 : (⟨(2537 / 8192), (1269 / 4096), (3513 / 4096), (1757 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7027 / 8192) globalCoverNode06487 globalCoverNode06494

theorem globalCoverNode06496 : (⟨(317 / 1024), (1269 / 4096), (3513 / 4096), (1757 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (2537 / 8192) globalCoverNode06486 globalCoverNode06495

theorem globalCoverNode06497 : (⟨(317 / 1024), (1269 / 4096), (439 / 512), (1757 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3513 / 4096) globalCoverNode06473 globalCoverNode06496

theorem globalCoverNode06498 : (⟨(1269 / 4096), (635 / 2048), (439 / 512), (3513 / 4096)⟩ : Rectangle).Covered :=
  globalBox3257 globalRepelling1576

theorem globalCoverNode06499 : (⟨(1269 / 4096), (635 / 2048), (3513 / 4096), (1757 / 2048)⟩ : Rectangle).Covered :=
  globalBox3258 globalRepelling1577

theorem globalCoverNode06500 : (⟨(1269 / 4096), (635 / 2048), (439 / 512), (1757 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3513 / 4096) globalCoverNode06498 globalCoverNode06499

theorem globalCoverNode06501 : (⟨(317 / 1024), (635 / 2048), (439 / 512), (1757 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1269 / 4096) globalCoverNode06497 globalCoverNode06500

theorem globalCoverNode06502 : (⟨(317 / 1024), (10145 / 32768), (1757 / 2048), (28113 / 32768)⟩ : Rectangle).Covered :=
  globalBox3259 globalNotCommon04

theorem globalCoverNode06503 : (⟨(317 / 1024), (10145 / 32768), (28113 / 32768), (14057 / 16384)⟩ : Rectangle).Covered :=
  globalBox3260 globalEscape1555

theorem globalCoverNode06504 : (⟨(317 / 1024), (10145 / 32768), (1757 / 2048), (14057 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (28113 / 32768) globalCoverNode06502 globalCoverNode06503

theorem globalCoverNode06505 : (⟨(10145 / 32768), (5073 / 16384), (1757 / 2048), (28113 / 32768)⟩ : Rectangle).Covered :=
  globalBox3261 globalEscape1556

theorem globalCoverNode06506 : (⟨(10145 / 32768), (5073 / 16384), (28113 / 32768), (14057 / 16384)⟩ : Rectangle).Covered :=
  globalBox3262 globalEscape1557

theorem globalCoverNode06507 : (⟨(10145 / 32768), (5073 / 16384), (1757 / 2048), (14057 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (28113 / 32768) globalCoverNode06505 globalCoverNode06506

theorem globalCoverNode06508 : (⟨(317 / 1024), (5073 / 16384), (1757 / 2048), (14057 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (10145 / 32768) globalCoverNode06504 globalCoverNode06507

theorem globalCoverNode06509 : (⟨(317 / 1024), (10145 / 32768), (14057 / 16384), (28115 / 32768)⟩ : Rectangle).Covered :=
  globalBox3263 globalEscape1558

theorem globalCoverNode06510 : (⟨(317 / 1024), (10145 / 32768), (28115 / 32768), (7029 / 8192)⟩ : Rectangle).Covered :=
  globalBox3264 globalEscape1559

theorem globalCoverNode06511 : (⟨(317 / 1024), (10145 / 32768), (14057 / 16384), (7029 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (28115 / 32768) globalCoverNode06509 globalCoverNode06510

theorem globalCoverNode06512 : (⟨(10145 / 32768), (5073 / 16384), (14057 / 16384), (28115 / 32768)⟩ : Rectangle).Covered :=
  globalBox3265 globalEscape1560

theorem globalCoverNode06513 : (⟨(10145 / 32768), (5073 / 16384), (28115 / 32768), (7029 / 8192)⟩ : Rectangle).Covered :=
  globalBox3266 globalEscape1561

theorem globalCoverNode06514 : (⟨(10145 / 32768), (5073 / 16384), (14057 / 16384), (7029 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (28115 / 32768) globalCoverNode06512 globalCoverNode06513

theorem globalCoverNode06515 : (⟨(317 / 1024), (5073 / 16384), (14057 / 16384), (7029 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (10145 / 32768) globalCoverNode06511 globalCoverNode06514

theorem globalCoverNode06516 : (⟨(317 / 1024), (5073 / 16384), (1757 / 2048), (7029 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (14057 / 16384) globalCoverNode06508 globalCoverNode06515

theorem globalCoverNode06517 : (⟨(5073 / 16384), (10147 / 32768), (1757 / 2048), (28113 / 32768)⟩ : Rectangle).Covered :=
  globalBox3267 globalEscape1562

theorem globalCoverNode06518 : (⟨(5073 / 16384), (10147 / 32768), (28113 / 32768), (14057 / 16384)⟩ : Rectangle).Covered :=
  globalBox3268 globalEscape1563

theorem globalCoverNode06519 : (⟨(5073 / 16384), (10147 / 32768), (1757 / 2048), (14057 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (28113 / 32768) globalCoverNode06517 globalCoverNode06518

theorem globalCoverNode06520 : (⟨(10147 / 32768), (2537 / 8192), (1757 / 2048), (28113 / 32768)⟩ : Rectangle).Covered :=
  globalBox3269 globalEscape1564

theorem globalCoverNode06521 : (⟨(10147 / 32768), (2537 / 8192), (28113 / 32768), (14057 / 16384)⟩ : Rectangle).Covered :=
  globalBox3270 globalEscape1565

theorem globalCoverNode06522 : (⟨(10147 / 32768), (2537 / 8192), (1757 / 2048), (14057 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (28113 / 32768) globalCoverNode06520 globalCoverNode06521

theorem globalCoverNode06523 : (⟨(5073 / 16384), (2537 / 8192), (1757 / 2048), (14057 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (10147 / 32768) globalCoverNode06519 globalCoverNode06522

theorem globalCoverNode06524 : (⟨(5073 / 16384), (10147 / 32768), (14057 / 16384), (28115 / 32768)⟩ : Rectangle).Covered :=
  globalBox3271 globalEscape1566

theorem globalCoverNode06525 : (⟨(5073 / 16384), (10147 / 32768), (28115 / 32768), (7029 / 8192)⟩ : Rectangle).Covered :=
  globalBox3272 globalEscape1567

theorem globalCoverNode06526 : (⟨(5073 / 16384), (10147 / 32768), (14057 / 16384), (7029 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (28115 / 32768) globalCoverNode06524 globalCoverNode06525

theorem globalCoverNode06527 : (⟨(10147 / 32768), (2537 / 8192), (14057 / 16384), (28115 / 32768)⟩ : Rectangle).Covered :=
  globalBox3273 globalEscape1568

theorem globalCoverNode06528 : (⟨(10147 / 32768), (2537 / 8192), (28115 / 32768), (7029 / 8192)⟩ : Rectangle).Covered :=
  globalBox3274 globalEscape1569

theorem globalCoverNode06529 : (⟨(10147 / 32768), (2537 / 8192), (14057 / 16384), (7029 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (28115 / 32768) globalCoverNode06527 globalCoverNode06528

theorem globalCoverNode06530 : (⟨(5073 / 16384), (2537 / 8192), (14057 / 16384), (7029 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (10147 / 32768) globalCoverNode06526 globalCoverNode06529

theorem globalCoverNode06531 : (⟨(5073 / 16384), (2537 / 8192), (1757 / 2048), (7029 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (14057 / 16384) globalCoverNode06523 globalCoverNode06530

theorem globalCoverNode06532 : (⟨(317 / 1024), (2537 / 8192), (1757 / 2048), (7029 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (5073 / 16384) globalCoverNode06516 globalCoverNode06531

theorem globalCoverNode06533 : (⟨(317 / 1024), (10145 / 32768), (7029 / 8192), (28117 / 32768)⟩ : Rectangle).Covered :=
  globalBox3275 globalEscape1570

theorem globalCoverNode06534 : (⟨(317 / 1024), (10145 / 32768), (28117 / 32768), (14059 / 16384)⟩ : Rectangle).Covered :=
  globalBox3276 globalEscape1571

theorem globalCoverNode06535 : (⟨(317 / 1024), (10145 / 32768), (7029 / 8192), (14059 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (28117 / 32768) globalCoverNode06533 globalCoverNode06534

theorem globalCoverNode06536 : (⟨(10145 / 32768), (5073 / 16384), (7029 / 8192), (28117 / 32768)⟩ : Rectangle).Covered :=
  globalBox3277 globalEscape1572

theorem globalCoverNode06537 : (⟨(10145 / 32768), (5073 / 16384), (28117 / 32768), (14059 / 16384)⟩ : Rectangle).Covered :=
  globalBox3278 globalEscape1573

theorem globalCoverNode06538 : (⟨(10145 / 32768), (5073 / 16384), (7029 / 8192), (14059 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (28117 / 32768) globalCoverNode06536 globalCoverNode06537

theorem globalCoverNode06539 : (⟨(317 / 1024), (5073 / 16384), (7029 / 8192), (14059 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (10145 / 32768) globalCoverNode06535 globalCoverNode06538

theorem globalCoverNode06540 : (⟨(317 / 1024), (10145 / 32768), (14059 / 16384), (3515 / 4096)⟩ : Rectangle).Covered :=
  globalBox3279 globalEscape1574

theorem globalCoverNode06541 : (⟨(10145 / 32768), (5073 / 16384), (14059 / 16384), (3515 / 4096)⟩ : Rectangle).Covered :=
  globalBox3280 globalEscape1575

theorem globalCoverNode06542 : (⟨(317 / 1024), (5073 / 16384), (14059 / 16384), (3515 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (10145 / 32768) globalCoverNode06540 globalCoverNode06541

theorem globalCoverNode06543 : (⟨(317 / 1024), (5073 / 16384), (7029 / 8192), (3515 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (14059 / 16384) globalCoverNode06539 globalCoverNode06542

theorem globalCoverNode06544 : (⟨(5073 / 16384), (10147 / 32768), (7029 / 8192), (28117 / 32768)⟩ : Rectangle).Covered :=
  globalBox3281 globalEscape1576

theorem globalCoverNode06545 : (⟨(5073 / 16384), (10147 / 32768), (28117 / 32768), (14059 / 16384)⟩ : Rectangle).Covered :=
  globalBox3282 globalEscape1577

theorem globalCoverNode06546 : (⟨(5073 / 16384), (10147 / 32768), (7029 / 8192), (14059 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (28117 / 32768) globalCoverNode06544 globalCoverNode06545

theorem globalCoverNode06547 : (⟨(10147 / 32768), (2537 / 8192), (7029 / 8192), (28117 / 32768)⟩ : Rectangle).Covered :=
  globalBox3283 globalEscape1578

theorem globalCoverNode06548 : (⟨(10147 / 32768), (2537 / 8192), (28117 / 32768), (14059 / 16384)⟩ : Rectangle).Covered :=
  globalBox3284 globalEscape1579

theorem globalCoverNode06549 : (⟨(10147 / 32768), (2537 / 8192), (7029 / 8192), (14059 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (28117 / 32768) globalCoverNode06547 globalCoverNode06548

theorem globalCoverNode06550 : (⟨(5073 / 16384), (2537 / 8192), (7029 / 8192), (14059 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (10147 / 32768) globalCoverNode06546 globalCoverNode06549

theorem globalCoverNode06551 : (⟨(5073 / 16384), (10147 / 32768), (14059 / 16384), (3515 / 4096)⟩ : Rectangle).Covered :=
  globalBox3285 globalEscape1580

theorem globalCoverNode06552 : (⟨(10147 / 32768), (2537 / 8192), (14059 / 16384), (3515 / 4096)⟩ : Rectangle).Covered :=
  globalBox3286 globalEscape1581

theorem globalCoverNode06553 : (⟨(5073 / 16384), (2537 / 8192), (14059 / 16384), (3515 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (10147 / 32768) globalCoverNode06551 globalCoverNode06552

theorem globalCoverNode06554 : (⟨(5073 / 16384), (2537 / 8192), (7029 / 8192), (3515 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (14059 / 16384) globalCoverNode06550 globalCoverNode06553

theorem globalCoverNode06555 : (⟨(317 / 1024), (2537 / 8192), (7029 / 8192), (3515 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (5073 / 16384) globalCoverNode06543 globalCoverNode06554

theorem globalCoverNode06556 : (⟨(317 / 1024), (2537 / 8192), (1757 / 2048), (3515 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7029 / 8192) globalCoverNode06532 globalCoverNode06555

theorem globalCoverNode06557 : (⟨(2537 / 8192), (5075 / 16384), (1757 / 2048), (14057 / 16384)⟩ : Rectangle).Covered :=
  globalBox3287 globalRepelling1578

theorem globalCoverNode06558 : (⟨(2537 / 8192), (10149 / 32768), (14057 / 16384), (28115 / 32768)⟩ : Rectangle).Covered :=
  globalBox3288 globalEscape1582

theorem globalCoverNode06559 : (⟨(2537 / 8192), (10149 / 32768), (28115 / 32768), (7029 / 8192)⟩ : Rectangle).Covered :=
  globalBox3289 globalEscape1583

theorem globalCoverNode06560 : (⟨(2537 / 8192), (10149 / 32768), (14057 / 16384), (7029 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (28115 / 32768) globalCoverNode06558 globalCoverNode06559

theorem globalCoverNode06561 : (⟨(10149 / 32768), (5075 / 16384), (14057 / 16384), (28115 / 32768)⟩ : Rectangle).Covered :=
  globalBox3290 globalEscape1584

theorem globalCoverNode06562 : (⟨(10149 / 32768), (5075 / 16384), (28115 / 32768), (7029 / 8192)⟩ : Rectangle).Covered :=
  globalBox3291 globalEscape1585

theorem globalCoverNode06563 : (⟨(10149 / 32768), (5075 / 16384), (14057 / 16384), (7029 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (28115 / 32768) globalCoverNode06561 globalCoverNode06562

theorem globalCoverNode06564 : (⟨(2537 / 8192), (5075 / 16384), (14057 / 16384), (7029 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (10149 / 32768) globalCoverNode06560 globalCoverNode06563

theorem globalCoverNode06565 : (⟨(2537 / 8192), (5075 / 16384), (1757 / 2048), (7029 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (14057 / 16384) globalCoverNode06557 globalCoverNode06564

theorem globalCoverNode06566 : (⟨(5075 / 16384), (1269 / 4096), (1757 / 2048), (14057 / 16384)⟩ : Rectangle).Covered :=
  globalBox3292 globalRepelling1579

theorem globalCoverNode06567 : (⟨(5075 / 16384), (1269 / 4096), (14057 / 16384), (7029 / 8192)⟩ : Rectangle).Covered :=
  globalBox3293 globalRepelling1580

theorem globalCoverNode06568 : (⟨(5075 / 16384), (1269 / 4096), (1757 / 2048), (7029 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (14057 / 16384) globalCoverNode06566 globalCoverNode06567

theorem globalCoverNode06569 : (⟨(2537 / 8192), (1269 / 4096), (1757 / 2048), (7029 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (5075 / 16384) globalCoverNode06565 globalCoverNode06568

theorem globalCoverNode06570 : (⟨(2537 / 8192), (10149 / 32768), (7029 / 8192), (28117 / 32768)⟩ : Rectangle).Covered :=
  globalBox3294 globalEscape1586

theorem globalCoverNode06571 : (⟨(2537 / 8192), (10149 / 32768), (28117 / 32768), (14059 / 16384)⟩ : Rectangle).Covered :=
  globalBox3295 globalEscape1587

theorem globalCoverNode06572 : (⟨(2537 / 8192), (10149 / 32768), (7029 / 8192), (14059 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (28117 / 32768) globalCoverNode06570 globalCoverNode06571

theorem globalCoverNode06573 : (⟨(10149 / 32768), (5075 / 16384), (7029 / 8192), (28117 / 32768)⟩ : Rectangle).Covered :=
  globalBox3296 globalEscape1588

theorem globalCoverNode06574 : (⟨(10149 / 32768), (5075 / 16384), (28117 / 32768), (14059 / 16384)⟩ : Rectangle).Covered :=
  globalBox3297 globalEscape1589

theorem globalCoverNode06575 : (⟨(10149 / 32768), (5075 / 16384), (7029 / 8192), (14059 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (28117 / 32768) globalCoverNode06573 globalCoverNode06574

theorem globalCoverNode06576 : (⟨(2537 / 8192), (5075 / 16384), (7029 / 8192), (14059 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (10149 / 32768) globalCoverNode06572 globalCoverNode06575

theorem globalCoverNode06577 : (⟨(2537 / 8192), (10149 / 32768), (14059 / 16384), (28119 / 32768)⟩ : Rectangle).Covered :=
  globalBox3298 globalEscape1590

theorem globalCoverNode06578 : (⟨(2537 / 8192), (10149 / 32768), (28119 / 32768), (3515 / 4096)⟩ : Rectangle).Covered :=
  globalBox3299 globalEscape1591

theorem globalCoverNode06579 : (⟨(2537 / 8192), (10149 / 32768), (14059 / 16384), (3515 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (28119 / 32768) globalCoverNode06577 globalCoverNode06578

theorem globalCoverNode06580 : (⟨(10149 / 32768), (5075 / 16384), (14059 / 16384), (28119 / 32768)⟩ : Rectangle).Covered :=
  globalBox3300 globalEscape1592

theorem globalCoverNode06581 : (⟨(10149 / 32768), (5075 / 16384), (28119 / 32768), (3515 / 4096)⟩ : Rectangle).Covered :=
  globalBox3301 globalEscape1593

theorem globalCoverNode06582 : (⟨(10149 / 32768), (5075 / 16384), (14059 / 16384), (3515 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (28119 / 32768) globalCoverNode06580 globalCoverNode06581

theorem globalCoverNode06583 : (⟨(2537 / 8192), (5075 / 16384), (14059 / 16384), (3515 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (10149 / 32768) globalCoverNode06579 globalCoverNode06582

theorem globalCoverNode06584 : (⟨(2537 / 8192), (5075 / 16384), (7029 / 8192), (3515 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (14059 / 16384) globalCoverNode06576 globalCoverNode06583

theorem globalCoverNode06585 : (⟨(5075 / 16384), (1269 / 4096), (7029 / 8192), (14059 / 16384)⟩ : Rectangle).Covered :=
  globalBox3302 globalRepelling1581

theorem globalCoverNode06586 : (⟨(5075 / 16384), (1269 / 4096), (14059 / 16384), (3515 / 4096)⟩ : Rectangle).Covered :=
  globalBox3303 globalRepelling1582

theorem globalCoverNode06587 : (⟨(5075 / 16384), (1269 / 4096), (7029 / 8192), (3515 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (14059 / 16384) globalCoverNode06585 globalCoverNode06586

theorem globalCoverNode06588 : (⟨(2537 / 8192), (1269 / 4096), (7029 / 8192), (3515 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (5075 / 16384) globalCoverNode06584 globalCoverNode06587

theorem globalCoverNode06589 : (⟨(2537 / 8192), (1269 / 4096), (1757 / 2048), (3515 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7029 / 8192) globalCoverNode06569 globalCoverNode06588

theorem globalCoverNode06590 : (⟨(317 / 1024), (1269 / 4096), (1757 / 2048), (3515 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (2537 / 8192) globalCoverNode06556 globalCoverNode06589

theorem globalCoverNode06591 : (⟨(317 / 1024), (5073 / 16384), (3515 / 4096), (14061 / 16384)⟩ : Rectangle).Covered :=
  globalBox3304 globalRepelling1583

theorem globalCoverNode06592 : (⟨(317 / 1024), (5073 / 16384), (14061 / 16384), (7031 / 8192)⟩ : Rectangle).Covered :=
  globalBox3305 globalEscape1594

theorem globalCoverNode06593 : (⟨(317 / 1024), (5073 / 16384), (3515 / 4096), (7031 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (14061 / 16384) globalCoverNode06591 globalCoverNode06592

theorem globalCoverNode06594 : (⟨(5073 / 16384), (10147 / 32768), (3515 / 4096), (14061 / 16384)⟩ : Rectangle).Covered :=
  globalBox3306 globalEscape1595

theorem globalCoverNode06595 : (⟨(10147 / 32768), (2537 / 8192), (3515 / 4096), (14061 / 16384)⟩ : Rectangle).Covered :=
  globalBox3307 globalEscape1596

theorem globalCoverNode06596 : (⟨(5073 / 16384), (2537 / 8192), (3515 / 4096), (14061 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (10147 / 32768) globalCoverNode06594 globalCoverNode06595

theorem globalCoverNode06597 : (⟨(5073 / 16384), (10147 / 32768), (14061 / 16384), (7031 / 8192)⟩ : Rectangle).Covered :=
  globalBox3308 globalEscape1597

theorem globalCoverNode06598 : (⟨(10147 / 32768), (2537 / 8192), (14061 / 16384), (7031 / 8192)⟩ : Rectangle).Covered :=
  globalBox3309 globalEscape1598

theorem globalCoverNode06599 : (⟨(5073 / 16384), (2537 / 8192), (14061 / 16384), (7031 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (10147 / 32768) globalCoverNode06597 globalCoverNode06598

theorem globalCoverNode06600 : (⟨(5073 / 16384), (2537 / 8192), (3515 / 4096), (7031 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (14061 / 16384) globalCoverNode06596 globalCoverNode06599

theorem globalCoverNode06601 : (⟨(317 / 1024), (2537 / 8192), (3515 / 4096), (7031 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (5073 / 16384) globalCoverNode06593 globalCoverNode06600

theorem globalCoverNode06602 : (⟨(317 / 1024), (5073 / 16384), (7031 / 8192), (14063 / 16384)⟩ : Rectangle).Covered :=
  globalBox3310 globalEscape1599

theorem globalCoverNode06603 : (⟨(317 / 1024), (5073 / 16384), (14063 / 16384), (879 / 1024)⟩ : Rectangle).Covered :=
  globalBox3311 globalEscape1600

theorem globalCoverNode06604 : (⟨(317 / 1024), (5073 / 16384), (7031 / 8192), (879 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (14063 / 16384) globalCoverNode06602 globalCoverNode06603

theorem globalCoverNode06605 : (⟨(5073 / 16384), (2537 / 8192), (7031 / 8192), (14063 / 16384)⟩ : Rectangle).Covered :=
  globalBox3312 globalEscape1601

theorem globalCoverNode06606 : (⟨(5073 / 16384), (2537 / 8192), (14063 / 16384), (879 / 1024)⟩ : Rectangle).Covered :=
  globalBox3313 globalEscape1602

theorem globalCoverNode06607 : (⟨(5073 / 16384), (2537 / 8192), (7031 / 8192), (879 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (14063 / 16384) globalCoverNode06605 globalCoverNode06606

theorem globalCoverNode06608 : (⟨(317 / 1024), (2537 / 8192), (7031 / 8192), (879 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (5073 / 16384) globalCoverNode06604 globalCoverNode06607

theorem globalCoverNode06609 : (⟨(317 / 1024), (2537 / 8192), (3515 / 4096), (879 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7031 / 8192) globalCoverNode06601 globalCoverNode06608

theorem globalCoverNode06610 : (⟨(2537 / 8192), (10149 / 32768), (3515 / 4096), (14061 / 16384)⟩ : Rectangle).Covered :=
  globalBox3314 globalEscape1603

theorem globalCoverNode06611 : (⟨(10149 / 32768), (5075 / 16384), (3515 / 4096), (14061 / 16384)⟩ : Rectangle).Covered :=
  globalBox3315 globalEscape1604

theorem globalCoverNode06612 : (⟨(2537 / 8192), (5075 / 16384), (3515 / 4096), (14061 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (10149 / 32768) globalCoverNode06610 globalCoverNode06611

theorem globalCoverNode06613 : (⟨(2537 / 8192), (10149 / 32768), (14061 / 16384), (7031 / 8192)⟩ : Rectangle).Covered :=
  globalBox3316 globalEscape1605

theorem globalCoverNode06614 : (⟨(10149 / 32768), (5075 / 16384), (14061 / 16384), (7031 / 8192)⟩ : Rectangle).Covered :=
  globalBox3317 globalEscape1606

theorem globalCoverNode06615 : (⟨(2537 / 8192), (5075 / 16384), (14061 / 16384), (7031 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (10149 / 32768) globalCoverNode06613 globalCoverNode06614

theorem globalCoverNode06616 : (⟨(2537 / 8192), (5075 / 16384), (3515 / 4096), (7031 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (14061 / 16384) globalCoverNode06612 globalCoverNode06615

theorem globalCoverNode06617 : (⟨(5075 / 16384), (10151 / 32768), (3515 / 4096), (28121 / 32768)⟩ : Rectangle).Covered :=
  globalBox3318 globalEscape1607

theorem globalCoverNode06618 : (⟨(5075 / 16384), (10151 / 32768), (28121 / 32768), (14061 / 16384)⟩ : Rectangle).Covered :=
  globalBox3319 globalEscape1608

theorem globalCoverNode06619 : (⟨(5075 / 16384), (10151 / 32768), (3515 / 4096), (14061 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (28121 / 32768) globalCoverNode06617 globalCoverNode06618

theorem globalCoverNode06620 : (⟨(10151 / 32768), (1269 / 4096), (3515 / 4096), (28121 / 32768)⟩ : Rectangle).Covered :=
  globalBox3320 globalEscape1609

theorem globalCoverNode06621 : (⟨(10151 / 32768), (1269 / 4096), (28121 / 32768), (14061 / 16384)⟩ : Rectangle).Covered :=
  globalBox3321 globalEscape1610

theorem globalCoverNode06622 : (⟨(10151 / 32768), (1269 / 4096), (3515 / 4096), (14061 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (28121 / 32768) globalCoverNode06620 globalCoverNode06621

theorem globalCoverNode06623 : (⟨(5075 / 16384), (1269 / 4096), (3515 / 4096), (14061 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (10151 / 32768) globalCoverNode06619 globalCoverNode06622

theorem globalCoverNode06624 : (⟨(5075 / 16384), (10151 / 32768), (14061 / 16384), (7031 / 8192)⟩ : Rectangle).Covered :=
  globalBox3322 globalEscape1611

theorem globalCoverNode06625 : (⟨(10151 / 32768), (1269 / 4096), (14061 / 16384), (7031 / 8192)⟩ : Rectangle).Covered :=
  globalBox3323 globalEscape1612

theorem globalCoverNode06626 : (⟨(5075 / 16384), (1269 / 4096), (14061 / 16384), (7031 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (10151 / 32768) globalCoverNode06624 globalCoverNode06625

theorem globalCoverNode06627 : (⟨(5075 / 16384), (1269 / 4096), (3515 / 4096), (7031 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (14061 / 16384) globalCoverNode06623 globalCoverNode06626

theorem globalCoverNode06628 : (⟨(2537 / 8192), (1269 / 4096), (3515 / 4096), (7031 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (5075 / 16384) globalCoverNode06616 globalCoverNode06627

theorem globalCoverNode06629 : (⟨(2537 / 8192), (10149 / 32768), (7031 / 8192), (14063 / 16384)⟩ : Rectangle).Covered :=
  globalBox3324 globalEscape1613

theorem globalCoverNode06630 : (⟨(10149 / 32768), (5075 / 16384), (7031 / 8192), (14063 / 16384)⟩ : Rectangle).Covered :=
  globalBox3325 globalEscape1614

theorem globalCoverNode06631 : (⟨(2537 / 8192), (5075 / 16384), (7031 / 8192), (14063 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (10149 / 32768) globalCoverNode06629 globalCoverNode06630

theorem globalCoverNode06632 : (⟨(2537 / 8192), (5075 / 16384), (14063 / 16384), (879 / 1024)⟩ : Rectangle).Covered :=
  globalBox3326 globalEscape1615

theorem globalCoverNode06633 : (⟨(2537 / 8192), (5075 / 16384), (7031 / 8192), (879 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (14063 / 16384) globalCoverNode06631 globalCoverNode06632

theorem globalCoverNode06634 : (⟨(5075 / 16384), (10151 / 32768), (7031 / 8192), (14063 / 16384)⟩ : Rectangle).Covered :=
  globalBox3327 globalEscape1616

theorem globalCoverNode06635 : (⟨(10151 / 32768), (1269 / 4096), (7031 / 8192), (14063 / 16384)⟩ : Rectangle).Covered :=
  globalBox3328 globalEscape1617

theorem globalCoverNode06636 : (⟨(5075 / 16384), (1269 / 4096), (7031 / 8192), (14063 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (10151 / 32768) globalCoverNode06634 globalCoverNode06635

theorem globalCoverNode06637 : (⟨(5075 / 16384), (10151 / 32768), (14063 / 16384), (879 / 1024)⟩ : Rectangle).Covered :=
  globalBox3329 globalEscape1618

theorem globalCoverNode06638 : (⟨(10151 / 32768), (1269 / 4096), (14063 / 16384), (879 / 1024)⟩ : Rectangle).Covered :=
  globalBox3330 globalEscape1619

theorem globalCoverNode06639 : (⟨(5075 / 16384), (1269 / 4096), (14063 / 16384), (879 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (10151 / 32768) globalCoverNode06637 globalCoverNode06638

theorem globalCoverNode06640 : (⟨(5075 / 16384), (1269 / 4096), (7031 / 8192), (879 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (14063 / 16384) globalCoverNode06636 globalCoverNode06639

theorem globalCoverNode06641 : (⟨(2537 / 8192), (1269 / 4096), (7031 / 8192), (879 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (5075 / 16384) globalCoverNode06633 globalCoverNode06640

theorem globalCoverNode06642 : (⟨(2537 / 8192), (1269 / 4096), (3515 / 4096), (879 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7031 / 8192) globalCoverNode06628 globalCoverNode06641

theorem globalCoverNode06643 : (⟨(317 / 1024), (1269 / 4096), (3515 / 4096), (879 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (2537 / 8192) globalCoverNode06609 globalCoverNode06642

theorem globalCoverNode06644 : (⟨(317 / 1024), (1269 / 4096), (1757 / 2048), (879 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3515 / 4096) globalCoverNode06590 globalCoverNode06643

theorem globalCoverNode06645 : (⟨(1269 / 4096), (2539 / 8192), (1757 / 2048), (7029 / 8192)⟩ : Rectangle).Covered :=
  globalBox3331 globalRepelling1584

theorem globalCoverNode06646 : (⟨(1269 / 4096), (2539 / 8192), (7029 / 8192), (3515 / 4096)⟩ : Rectangle).Covered :=
  globalBox3332 globalRepelling1585

theorem globalCoverNode06647 : (⟨(1269 / 4096), (2539 / 8192), (1757 / 2048), (3515 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7029 / 8192) globalCoverNode06645 globalCoverNode06646

theorem globalCoverNode06648 : (⟨(2539 / 8192), (635 / 2048), (1757 / 2048), (7029 / 8192)⟩ : Rectangle).Covered :=
  globalBox3333 globalRepelling1586

theorem globalCoverNode06649 : (⟨(2539 / 8192), (635 / 2048), (7029 / 8192), (3515 / 4096)⟩ : Rectangle).Covered :=
  globalBox3334 globalRepelling1587

theorem globalCoverNode06650 : (⟨(2539 / 8192), (635 / 2048), (1757 / 2048), (3515 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7029 / 8192) globalCoverNode06648 globalCoverNode06649

theorem globalCoverNode06651 : (⟨(1269 / 4096), (635 / 2048), (1757 / 2048), (3515 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (2539 / 8192) globalCoverNode06647 globalCoverNode06650

theorem globalCoverNode06652 : (⟨(1269 / 4096), (5077 / 16384), (3515 / 4096), (14061 / 16384)⟩ : Rectangle).Covered :=
  globalBox3335 globalRepelling1588

theorem globalCoverNode06653 : (⟨(1269 / 4096), (5077 / 16384), (14061 / 16384), (7031 / 8192)⟩ : Rectangle).Covered :=
  globalBox3336 globalRepelling1589

theorem globalCoverNode06654 : (⟨(1269 / 4096), (5077 / 16384), (3515 / 4096), (7031 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (14061 / 16384) globalCoverNode06652 globalCoverNode06653

theorem globalCoverNode06655 : (⟨(5077 / 16384), (2539 / 8192), (3515 / 4096), (14061 / 16384)⟩ : Rectangle).Covered :=
  globalBox3337 globalRepelling1590

end Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalParameterCover
