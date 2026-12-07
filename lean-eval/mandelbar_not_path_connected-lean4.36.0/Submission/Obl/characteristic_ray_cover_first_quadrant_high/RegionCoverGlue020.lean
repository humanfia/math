import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_first_quadrant_high.RegionCoverGlue019

namespace Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalParameterCover

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalCoverNode10505 : (⟨(115 / 128), (461 / 512), (3 / 2), (385 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (769 / 512) globalCoverNode10503 globalCoverNode10504

theorem globalCoverNode10506 : (⟨(461 / 512), (231 / 256), (3 / 2), (769 / 512)⟩ : Rectangle).Covered :=
  globalBox5258 globalRepelling2417

theorem globalCoverNode10507 : (⟨(461 / 512), (231 / 256), (769 / 512), (385 / 256)⟩ : Rectangle).Covered :=
  globalBox5259 globalRepelling2418

theorem globalCoverNode10508 : (⟨(461 / 512), (231 / 256), (3 / 2), (385 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (769 / 512) globalCoverNode10506 globalCoverNode10507

theorem globalCoverNode10509 : (⟨(115 / 128), (231 / 256), (3 / 2), (385 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (461 / 512) globalCoverNode10505 globalCoverNode10508

theorem globalCoverNode10510 : (⟨(115 / 128), (461 / 512), (385 / 256), (771 / 512)⟩ : Rectangle).Covered :=
  globalBox5260 globalRepelling2419

theorem globalCoverNode10511 : (⟨(115 / 128), (461 / 512), (771 / 512), (193 / 128)⟩ : Rectangle).Covered :=
  globalBox5261 globalRepelling2420

theorem globalCoverNode10512 : (⟨(115 / 128), (461 / 512), (385 / 256), (193 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (771 / 512) globalCoverNode10510 globalCoverNode10511

theorem globalCoverNode10513 : (⟨(461 / 512), (231 / 256), (385 / 256), (771 / 512)⟩ : Rectangle).Covered :=
  globalBox5262 globalRepelling2421

theorem globalCoverNode10514 : (⟨(461 / 512), (231 / 256), (771 / 512), (193 / 128)⟩ : Rectangle).Covered :=
  globalBox5263 globalRepelling2422

theorem globalCoverNode10515 : (⟨(461 / 512), (231 / 256), (385 / 256), (193 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (771 / 512) globalCoverNode10513 globalCoverNode10514

theorem globalCoverNode10516 : (⟨(115 / 128), (231 / 256), (385 / 256), (193 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (461 / 512) globalCoverNode10512 globalCoverNode10515

theorem globalCoverNode10517 : (⟨(115 / 128), (231 / 256), (3 / 2), (193 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (385 / 256) globalCoverNode10509 globalCoverNode10516

theorem globalCoverNode10518 : (⟨(231 / 256), (29 / 32), (3 / 2), (385 / 256)⟩ : Rectangle).Covered :=
  globalBox5264 globalRepelling2423

theorem globalCoverNode10519 : (⟨(231 / 256), (29 / 32), (385 / 256), (193 / 128)⟩ : Rectangle).Covered :=
  globalBox5265 globalRepelling2424

theorem globalCoverNode10520 : (⟨(231 / 256), (29 / 32), (3 / 2), (193 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (385 / 256) globalCoverNode10518 globalCoverNode10519

theorem globalCoverNode10521 : (⟨(115 / 128), (29 / 32), (3 / 2), (193 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (231 / 256) globalCoverNode10517 globalCoverNode10520

theorem globalCoverNode10522 : (⟨(115 / 128), (231 / 256), (193 / 128), (387 / 256)⟩ : Rectangle).Covered :=
  globalBox5266 globalRepelling2425

theorem globalCoverNode10523 : (⟨(115 / 128), (231 / 256), (387 / 256), (97 / 64)⟩ : Rectangle).Covered :=
  globalBox5267 globalRepelling2426

theorem globalCoverNode10524 : (⟨(115 / 128), (231 / 256), (193 / 128), (97 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (387 / 256) globalCoverNode10522 globalCoverNode10523

theorem globalCoverNode10525 : (⟨(231 / 256), (29 / 32), (193 / 128), (387 / 256)⟩ : Rectangle).Covered :=
  globalBox5268 globalRepelling2427

theorem globalCoverNode10526 : (⟨(231 / 256), (29 / 32), (387 / 256), (97 / 64)⟩ : Rectangle).Covered :=
  globalBox5269 globalRepelling2428

theorem globalCoverNode10527 : (⟨(231 / 256), (29 / 32), (193 / 128), (97 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (387 / 256) globalCoverNode10525 globalCoverNode10526

theorem globalCoverNode10528 : (⟨(115 / 128), (29 / 32), (193 / 128), (97 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (231 / 256) globalCoverNode10524 globalCoverNode10527

theorem globalCoverNode10529 : (⟨(115 / 128), (29 / 32), (3 / 2), (97 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (193 / 128) globalCoverNode10521 globalCoverNode10528

theorem globalCoverNode10530 : (⟨(57 / 64), (29 / 32), (3 / 2), (97 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (115 / 128) globalCoverNode10496 globalCoverNode10529

theorem globalCoverNode10531 : (⟨(57 / 64), (115 / 128), (97 / 64), (195 / 128)⟩ : Rectangle).Covered :=
  globalBox5270 globalRepelling2429

theorem globalCoverNode10532 : (⟨(57 / 64), (115 / 128), (195 / 128), (49 / 32)⟩ : Rectangle).Covered :=
  globalBox5271 globalRepelling2430

theorem globalCoverNode10533 : (⟨(57 / 64), (115 / 128), (97 / 64), (49 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (195 / 128) globalCoverNode10531 globalCoverNode10532

theorem globalCoverNode10534 : (⟨(115 / 128), (29 / 32), (97 / 64), (195 / 128)⟩ : Rectangle).Covered :=
  globalBox5272 globalRepelling2431

theorem globalCoverNode10535 : (⟨(115 / 128), (29 / 32), (195 / 128), (49 / 32)⟩ : Rectangle).Covered :=
  globalBox5273 globalRepelling2432

theorem globalCoverNode10536 : (⟨(115 / 128), (29 / 32), (97 / 64), (49 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (195 / 128) globalCoverNode10534 globalCoverNode10535

theorem globalCoverNode10537 : (⟨(57 / 64), (29 / 32), (97 / 64), (49 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (115 / 128) globalCoverNode10533 globalCoverNode10536

theorem globalCoverNode10538 : (⟨(57 / 64), (29 / 32), (3 / 2), (49 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (97 / 64) globalCoverNode10530 globalCoverNode10537

theorem globalCoverNode10539 : (⟨(7 / 8), (29 / 32), (3 / 2), (49 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (57 / 64) globalCoverNode10439 globalCoverNode10538

theorem globalCoverNode10540 : (⟨(7 / 8), (57 / 64), (49 / 32), (99 / 64)⟩ : Rectangle).Covered :=
  globalBox5274 globalRepelling2433

theorem globalCoverNode10541 : (⟨(7 / 8), (57 / 64), (99 / 64), (25 / 16)⟩ : Rectangle).Covered :=
  globalBox5275 globalRepelling2434

theorem globalCoverNode10542 : (⟨(7 / 8), (57 / 64), (49 / 32), (25 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (99 / 64) globalCoverNode10540 globalCoverNode10541

theorem globalCoverNode10543 : (⟨(57 / 64), (29 / 32), (49 / 32), (99 / 64)⟩ : Rectangle).Covered :=
  globalBox5276 globalRepelling2435

theorem globalCoverNode10544 : (⟨(57 / 64), (29 / 32), (99 / 64), (25 / 16)⟩ : Rectangle).Covered :=
  globalBox5277 globalRepelling2436

theorem globalCoverNode10545 : (⟨(57 / 64), (29 / 32), (49 / 32), (25 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (99 / 64) globalCoverNode10543 globalCoverNode10544

theorem globalCoverNode10546 : (⟨(7 / 8), (29 / 32), (49 / 32), (25 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (57 / 64) globalCoverNode10542 globalCoverNode10545

theorem globalCoverNode10547 : (⟨(7 / 8), (29 / 32), (3 / 2), (25 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (49 / 32) globalCoverNode10539 globalCoverNode10546

theorem globalCoverNode10548 : (⟨(29 / 32), (117 / 128), (3 / 2), (193 / 128)⟩ : Rectangle).Covered :=
  globalBox5278 globalRepelling2437

theorem globalCoverNode10549 : (⟨(29 / 32), (117 / 128), (193 / 128), (97 / 64)⟩ : Rectangle).Covered :=
  globalBox5279 globalRepelling2438

theorem globalCoverNode10550 : (⟨(29 / 32), (117 / 128), (3 / 2), (97 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (193 / 128) globalCoverNode10548 globalCoverNode10549

theorem globalCoverNode10551 : (⟨(117 / 128), (59 / 64), (3 / 2), (193 / 128)⟩ : Rectangle).Covered :=
  globalBox5280 globalRepelling2439

theorem globalCoverNode10552 : (⟨(117 / 128), (59 / 64), (193 / 128), (97 / 64)⟩ : Rectangle).Covered :=
  globalBox5281 globalRepelling2440

theorem globalCoverNode10553 : (⟨(117 / 128), (59 / 64), (3 / 2), (97 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (193 / 128) globalCoverNode10551 globalCoverNode10552

theorem globalCoverNode10554 : (⟨(29 / 32), (59 / 64), (3 / 2), (97 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (117 / 128) globalCoverNode10550 globalCoverNode10553

theorem globalCoverNode10555 : (⟨(29 / 32), (59 / 64), (97 / 64), (49 / 32)⟩ : Rectangle).Covered :=
  globalBox5282 globalRepelling2441

theorem globalCoverNode10556 : (⟨(29 / 32), (59 / 64), (3 / 2), (49 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (97 / 64) globalCoverNode10554 globalCoverNode10555

theorem globalCoverNode10557 : (⟨(59 / 64), (15 / 16), (3 / 2), (97 / 64)⟩ : Rectangle).Covered :=
  globalBox5283 globalRepelling2442

theorem globalCoverNode10558 : (⟨(59 / 64), (15 / 16), (97 / 64), (49 / 32)⟩ : Rectangle).Covered :=
  globalBox5284 globalRepelling2443

theorem globalCoverNode10559 : (⟨(59 / 64), (15 / 16), (3 / 2), (49 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (97 / 64) globalCoverNode10557 globalCoverNode10558

theorem globalCoverNode10560 : (⟨(29 / 32), (15 / 16), (3 / 2), (49 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (59 / 64) globalCoverNode10556 globalCoverNode10559

theorem globalCoverNode10561 : (⟨(29 / 32), (59 / 64), (49 / 32), (99 / 64)⟩ : Rectangle).Covered :=
  globalBox5285 globalRepelling2444

theorem globalCoverNode10562 : (⟨(29 / 32), (59 / 64), (99 / 64), (25 / 16)⟩ : Rectangle).Covered :=
  globalBox5286 globalRepelling2445

theorem globalCoverNode10563 : (⟨(29 / 32), (59 / 64), (49 / 32), (25 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (99 / 64) globalCoverNode10561 globalCoverNode10562

theorem globalCoverNode10564 : (⟨(59 / 64), (15 / 16), (49 / 32), (99 / 64)⟩ : Rectangle).Covered :=
  globalBox5287 globalRepelling2446

theorem globalCoverNode10565 : (⟨(59 / 64), (15 / 16), (99 / 64), (25 / 16)⟩ : Rectangle).Covered :=
  globalBox5288 globalRepelling2447

theorem globalCoverNode10566 : (⟨(59 / 64), (15 / 16), (49 / 32), (25 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (99 / 64) globalCoverNode10564 globalCoverNode10565

theorem globalCoverNode10567 : (⟨(29 / 32), (15 / 16), (49 / 32), (25 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (59 / 64) globalCoverNode10563 globalCoverNode10566

theorem globalCoverNode10568 : (⟨(29 / 32), (15 / 16), (3 / 2), (25 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (49 / 32) globalCoverNode10560 globalCoverNode10567

theorem globalCoverNode10569 : (⟨(7 / 8), (15 / 16), (3 / 2), (25 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (29 / 32) globalCoverNode10547 globalCoverNode10568

theorem globalCoverNode10570 : (⟨(7 / 8), (29 / 32), (25 / 16), (51 / 32)⟩ : Rectangle).Covered :=
  globalBox5289 globalRepelling2448

theorem globalCoverNode10571 : (⟨(7 / 8), (57 / 64), (51 / 32), (103 / 64)⟩ : Rectangle).Covered :=
  globalBox5290 globalRepelling2449

theorem globalCoverNode10572 : (⟨(7 / 8), (57 / 64), (103 / 64), (13 / 8)⟩ : Rectangle).Covered :=
  globalBox5291 globalRepelling2450

theorem globalCoverNode10573 : (⟨(7 / 8), (57 / 64), (51 / 32), (13 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (103 / 64) globalCoverNode10571 globalCoverNode10572

theorem globalCoverNode10574 : (⟨(57 / 64), (29 / 32), (51 / 32), (103 / 64)⟩ : Rectangle).Covered :=
  globalBox5292 globalRepelling2451

theorem globalCoverNode10575 : (⟨(57 / 64), (29 / 32), (103 / 64), (13 / 8)⟩ : Rectangle).Covered :=
  globalBox5293 globalRepelling2452

theorem globalCoverNode10576 : (⟨(57 / 64), (29 / 32), (51 / 32), (13 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (103 / 64) globalCoverNode10574 globalCoverNode10575

theorem globalCoverNode10577 : (⟨(7 / 8), (29 / 32), (51 / 32), (13 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (57 / 64) globalCoverNode10573 globalCoverNode10576

theorem globalCoverNode10578 : (⟨(7 / 8), (29 / 32), (25 / 16), (13 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (51 / 32) globalCoverNode10570 globalCoverNode10577

theorem globalCoverNode10579 : (⟨(29 / 32), (15 / 16), (25 / 16), (51 / 32)⟩ : Rectangle).Covered :=
  globalBox5294 globalRepelling2453

theorem globalCoverNode10580 : (⟨(29 / 32), (59 / 64), (51 / 32), (103 / 64)⟩ : Rectangle).Covered :=
  globalBox5295 globalRepelling2454

theorem globalCoverNode10581 : (⟨(29 / 32), (117 / 128), (103 / 64), (207 / 128)⟩ : Rectangle).Covered :=
  globalBox5296 globalRepelling2455

theorem globalCoverNode10582 : (⟨(29 / 32), (117 / 128), (207 / 128), (13 / 8)⟩ : Rectangle).Covered :=
  globalBox5297 globalEscape2687

theorem globalCoverNode10583 : (⟨(29 / 32), (117 / 128), (103 / 64), (13 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (207 / 128) globalCoverNode10581 globalCoverNode10582

theorem globalCoverNode10584 : (⟨(117 / 128), (59 / 64), (103 / 64), (207 / 128)⟩ : Rectangle).Covered :=
  globalBox5298 globalRepelling2456

theorem globalCoverNode10585 : (⟨(117 / 128), (59 / 64), (207 / 128), (13 / 8)⟩ : Rectangle).Covered :=
  globalBox5299 globalRepelling2457

theorem globalCoverNode10586 : (⟨(117 / 128), (59 / 64), (103 / 64), (13 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (207 / 128) globalCoverNode10584 globalCoverNode10585

theorem globalCoverNode10587 : (⟨(29 / 32), (59 / 64), (103 / 64), (13 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (117 / 128) globalCoverNode10583 globalCoverNode10586

theorem globalCoverNode10588 : (⟨(29 / 32), (59 / 64), (51 / 32), (13 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (103 / 64) globalCoverNode10580 globalCoverNode10587

theorem globalCoverNode10589 : (⟨(59 / 64), (15 / 16), (51 / 32), (103 / 64)⟩ : Rectangle).Covered :=
  globalBox5300 globalRepelling2458

theorem globalCoverNode10590 : (⟨(59 / 64), (119 / 128), (103 / 64), (207 / 128)⟩ : Rectangle).Covered :=
  globalBox5301 globalRepelling2459

theorem globalCoverNode10591 : (⟨(59 / 64), (119 / 128), (207 / 128), (13 / 8)⟩ : Rectangle).Covered :=
  globalBox5302 globalRepelling2460

theorem globalCoverNode10592 : (⟨(59 / 64), (119 / 128), (103 / 64), (13 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (207 / 128) globalCoverNode10590 globalCoverNode10591

theorem globalCoverNode10593 : (⟨(119 / 128), (15 / 16), (103 / 64), (207 / 128)⟩ : Rectangle).Covered :=
  globalBox5303 globalRepelling2461

theorem globalCoverNode10594 : (⟨(119 / 128), (239 / 256), (207 / 128), (415 / 256)⟩ : Rectangle).Covered :=
  globalBox5304 globalRepelling2462

theorem globalCoverNode10595 : (⟨(119 / 128), (239 / 256), (415 / 256), (13 / 8)⟩ : Rectangle).Covered :=
  globalBox5305 globalRepelling2463

theorem globalCoverNode10596 : (⟨(119 / 128), (239 / 256), (207 / 128), (13 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (415 / 256) globalCoverNode10594 globalCoverNode10595

theorem globalCoverNode10597 : (⟨(239 / 256), (15 / 16), (207 / 128), (415 / 256)⟩ : Rectangle).Covered :=
  globalBox5306 globalRepelling2464

theorem globalCoverNode10598 : (⟨(239 / 256), (15 / 16), (415 / 256), (13 / 8)⟩ : Rectangle).Covered :=
  globalBox5307 globalRepelling2465

theorem globalCoverNode10599 : (⟨(239 / 256), (15 / 16), (207 / 128), (13 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (415 / 256) globalCoverNode10597 globalCoverNode10598

theorem globalCoverNode10600 : (⟨(119 / 128), (15 / 16), (207 / 128), (13 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (239 / 256) globalCoverNode10596 globalCoverNode10599

theorem globalCoverNode10601 : (⟨(119 / 128), (15 / 16), (103 / 64), (13 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (207 / 128) globalCoverNode10593 globalCoverNode10600

theorem globalCoverNode10602 : (⟨(59 / 64), (15 / 16), (103 / 64), (13 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (119 / 128) globalCoverNode10592 globalCoverNode10601

theorem globalCoverNode10603 : (⟨(59 / 64), (15 / 16), (51 / 32), (13 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (103 / 64) globalCoverNode10589 globalCoverNode10602

theorem globalCoverNode10604 : (⟨(29 / 32), (15 / 16), (51 / 32), (13 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (59 / 64) globalCoverNode10588 globalCoverNode10603

theorem globalCoverNode10605 : (⟨(29 / 32), (15 / 16), (25 / 16), (13 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (51 / 32) globalCoverNode10579 globalCoverNode10604

theorem globalCoverNode10606 : (⟨(7 / 8), (15 / 16), (25 / 16), (13 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (29 / 32) globalCoverNode10578 globalCoverNode10605

theorem globalCoverNode10607 : (⟨(7 / 8), (15 / 16), (3 / 2), (13 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (25 / 16) globalCoverNode10569 globalCoverNode10606

theorem globalCoverNode10608 : (⟨(15 / 16), (31 / 32), (3 / 2), (49 / 32)⟩ : Rectangle).Covered :=
  globalBox5308 globalRepelling2466

theorem globalCoverNode10609 : (⟨(15 / 16), (31 / 32), (49 / 32), (25 / 16)⟩ : Rectangle).Covered :=
  globalBox5309 globalRepelling2467

theorem globalCoverNode10610 : (⟨(15 / 16), (31 / 32), (3 / 2), (25 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (49 / 32) globalCoverNode10608 globalCoverNode10609

theorem globalCoverNode10611 : (⟨(31 / 32), 1, (3 / 2), (49 / 32)⟩ : Rectangle).Covered :=
  globalBox5310 globalEscape2688

theorem globalCoverNode10612 : (⟨(31 / 32), 1, (49 / 32), (25 / 16)⟩ : Rectangle).Covered :=
  globalBox5311 globalRepelling2468

theorem globalCoverNode10613 : (⟨(31 / 32), 1, (3 / 2), (25 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (49 / 32) globalCoverNode10611 globalCoverNode10612

theorem globalCoverNode10614 : (⟨(15 / 16), 1, (3 / 2), (25 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (31 / 32) globalCoverNode10610 globalCoverNode10613

theorem globalCoverNode10615 : (⟨(15 / 16), (31 / 32), (25 / 16), (51 / 32)⟩ : Rectangle).Covered :=
  globalBox5312 globalRepelling2469

theorem globalCoverNode10616 : (⟨(15 / 16), (61 / 64), (51 / 32), (103 / 64)⟩ : Rectangle).Covered :=
  globalBox5313 globalRepelling2470

theorem globalCoverNode10617 : (⟨(15 / 16), (121 / 128), (103 / 64), (207 / 128)⟩ : Rectangle).Covered :=
  globalBox5314 globalRepelling2471

theorem globalCoverNode10618 : (⟨(15 / 16), (241 / 256), (207 / 128), (415 / 256)⟩ : Rectangle).Covered :=
  globalBox5315 globalRepelling2472

theorem globalCoverNode10619 : (⟨(15 / 16), (241 / 256), (415 / 256), (13 / 8)⟩ : Rectangle).Covered :=
  globalBox5316 globalRepelling2473

theorem globalCoverNode10620 : (⟨(15 / 16), (241 / 256), (207 / 128), (13 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (415 / 256) globalCoverNode10618 globalCoverNode10619

theorem globalCoverNode10621 : (⟨(241 / 256), (121 / 128), (207 / 128), (415 / 256)⟩ : Rectangle).Covered :=
  globalBox5317 globalRepelling2474

theorem globalCoverNode10622 : (⟨(241 / 256), (121 / 128), (415 / 256), (13 / 8)⟩ : Rectangle).Covered :=
  globalBox5318 globalRepelling2475

theorem globalCoverNode10623 : (⟨(241 / 256), (121 / 128), (207 / 128), (13 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (415 / 256) globalCoverNode10621 globalCoverNode10622

theorem globalCoverNode10624 : (⟨(15 / 16), (121 / 128), (207 / 128), (13 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (241 / 256) globalCoverNode10620 globalCoverNode10623

theorem globalCoverNode10625 : (⟨(15 / 16), (121 / 128), (103 / 64), (13 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (207 / 128) globalCoverNode10617 globalCoverNode10624

theorem globalCoverNode10626 : (⟨(121 / 128), (61 / 64), (103 / 64), (207 / 128)⟩ : Rectangle).Covered :=
  globalBox5319 globalRepelling2476

theorem globalCoverNode10627 : (⟨(121 / 128), (61 / 64), (207 / 128), (13 / 8)⟩ : Rectangle).Covered :=
  globalBox5320 globalRepelling2477

theorem globalCoverNode10628 : (⟨(121 / 128), (61 / 64), (103 / 64), (13 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (207 / 128) globalCoverNode10626 globalCoverNode10627

theorem globalCoverNode10629 : (⟨(15 / 16), (61 / 64), (103 / 64), (13 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (121 / 128) globalCoverNode10625 globalCoverNode10628

theorem globalCoverNode10630 : (⟨(15 / 16), (61 / 64), (51 / 32), (13 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (103 / 64) globalCoverNode10616 globalCoverNode10629

theorem globalCoverNode10631 : (⟨(61 / 64), (31 / 32), (51 / 32), (103 / 64)⟩ : Rectangle).Covered :=
  globalBox5321 globalRepelling2478

theorem globalCoverNode10632 : (⟨(61 / 64), (31 / 32), (103 / 64), (13 / 8)⟩ : Rectangle).Covered :=
  globalBox5322 globalRepelling2479

end Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalParameterCover
