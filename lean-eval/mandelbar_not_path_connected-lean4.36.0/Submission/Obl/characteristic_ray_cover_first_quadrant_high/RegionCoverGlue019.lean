import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_first_quadrant_high.RegionCoverGlue018

namespace Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalParameterCover

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalCoverNode10377 : (⟨(31 / 32), 1, (23 / 16), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (47 / 32) globalCoverNode10375 globalCoverNode10376

theorem globalCoverNode10378 : (⟨(15 / 16), 1, (23 / 16), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (31 / 32) globalCoverNode10374 globalCoverNode10377

theorem globalCoverNode10379 : (⟨(15 / 16), 1, (11 / 8), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (23 / 16) globalCoverNode10365 globalCoverNode10378

theorem globalCoverNode10380 : (⟨(7 / 8), 1, (11 / 8), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (15 / 16) globalCoverNode10358 globalCoverNode10379

theorem globalCoverNode10381 : (⟨(7 / 8), 1, (5 / 4), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (11 / 8) globalCoverNode09405 globalCoverNode10380

theorem globalCoverNode10382 : (⟨(3 / 4), 1, (5 / 4), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (7 / 8) globalCoverNode09398 globalCoverNode10381

theorem globalCoverNode10383 : (⟨(3 / 4), 1, 1, (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (5 / 4) globalCoverNode09371 globalCoverNode10382

theorem globalCoverNode10384 : (⟨(1 / 2), 1, 1, (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (3 / 4) globalCoverNode09364 globalCoverNode10383

theorem globalCoverNode10385 : (⟨(1 / 2), (9 / 16), (3 / 2), (13 / 8)⟩ : Rectangle).Covered :=
  globalBox5195 globalEscape2673

theorem globalCoverNode10386 : (⟨(9 / 16), (5 / 8), (3 / 2), (25 / 16)⟩ : Rectangle).Covered :=
  globalBox5196 globalEscape2674

theorem globalCoverNode10387 : (⟨(9 / 16), (5 / 8), (25 / 16), (13 / 8)⟩ : Rectangle).Covered :=
  globalBox5197 globalEscape2675

theorem globalCoverNode10388 : (⟨(9 / 16), (5 / 8), (3 / 2), (13 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (25 / 16) globalCoverNode10386 globalCoverNode10387

theorem globalCoverNode10389 : (⟨(1 / 2), (5 / 8), (3 / 2), (13 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (9 / 16) globalCoverNode10385 globalCoverNode10388

theorem globalCoverNode10390 : (⟨(1 / 2), (5 / 8), (13 / 8), (7 / 4)⟩ : Rectangle).Covered :=
  globalBox5198 globalEscape2676

theorem globalCoverNode10391 : (⟨(1 / 2), (5 / 8), (3 / 2), (7 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (13 / 8) globalCoverNode10389 globalCoverNode10390

theorem globalCoverNode10392 : (⟨(5 / 8), (3 / 4), (3 / 2), (13 / 8)⟩ : Rectangle).Covered :=
  globalBox5199 globalRepelling2370

theorem globalCoverNode10393 : (⟨(5 / 8), (3 / 4), (13 / 8), (7 / 4)⟩ : Rectangle).Covered :=
  globalBox5200 globalRepelling2371

theorem globalCoverNode10394 : (⟨(5 / 8), (3 / 4), (3 / 2), (7 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (13 / 8) globalCoverNode10392 globalCoverNode10393

theorem globalCoverNode10395 : (⟨(1 / 2), (3 / 4), (3 / 2), (7 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (5 / 8) globalCoverNode10391 globalCoverNode10394

theorem globalCoverNode10396 : (⟨(1 / 2), (5 / 8), (7 / 4), 2⟩ : Rectangle).Covered :=
  globalBox5201 globalEscape2677

theorem globalCoverNode10397 : (⟨(5 / 8), (3 / 4), (7 / 4), (15 / 8)⟩ : Rectangle).Covered :=
  globalBox5202 globalEscape2678

theorem globalCoverNode10398 : (⟨(5 / 8), (3 / 4), (15 / 8), 2⟩ : Rectangle).Covered :=
  globalBox5203 globalEscape2679

theorem globalCoverNode10399 : (⟨(5 / 8), (3 / 4), (7 / 4), 2⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (15 / 8) globalCoverNode10397 globalCoverNode10398

theorem globalCoverNode10400 : (⟨(1 / 2), (3 / 4), (7 / 4), 2⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (5 / 8) globalCoverNode10396 globalCoverNode10399

theorem globalCoverNode10401 : (⟨(1 / 2), (3 / 4), (3 / 2), 2⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7 / 4) globalCoverNode10395 globalCoverNode10400

theorem globalCoverNode10402 : (⟨(3 / 4), (13 / 16), (3 / 2), (25 / 16)⟩ : Rectangle).Covered :=
  globalBox5204 globalRepelling2372

theorem globalCoverNode10403 : (⟨(3 / 4), (13 / 16), (25 / 16), (13 / 8)⟩ : Rectangle).Covered :=
  globalBox5205 globalRepelling2373

theorem globalCoverNode10404 : (⟨(3 / 4), (13 / 16), (3 / 2), (13 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (25 / 16) globalCoverNode10402 globalCoverNode10403

theorem globalCoverNode10405 : (⟨(13 / 16), (27 / 32), (3 / 2), (49 / 32)⟩ : Rectangle).Covered :=
  globalBox5206 globalRepelling2374

theorem globalCoverNode10406 : (⟨(13 / 16), (27 / 32), (49 / 32), (25 / 16)⟩ : Rectangle).Covered :=
  globalBox5207 globalRepelling2375

theorem globalCoverNode10407 : (⟨(13 / 16), (27 / 32), (3 / 2), (25 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (49 / 32) globalCoverNode10405 globalCoverNode10406

theorem globalCoverNode10408 : (⟨(27 / 32), (7 / 8), (3 / 2), (49 / 32)⟩ : Rectangle).Covered :=
  globalBox5208 globalRepelling2376

theorem globalCoverNode10409 : (⟨(27 / 32), (7 / 8), (49 / 32), (25 / 16)⟩ : Rectangle).Covered :=
  globalBox5209 globalRepelling2377

theorem globalCoverNode10410 : (⟨(27 / 32), (7 / 8), (3 / 2), (25 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (49 / 32) globalCoverNode10408 globalCoverNode10409

theorem globalCoverNode10411 : (⟨(13 / 16), (7 / 8), (3 / 2), (25 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (27 / 32) globalCoverNode10407 globalCoverNode10410

theorem globalCoverNode10412 : (⟨(13 / 16), (27 / 32), (25 / 16), (51 / 32)⟩ : Rectangle).Covered :=
  globalBox5210 globalRepelling2378

theorem globalCoverNode10413 : (⟨(13 / 16), (27 / 32), (51 / 32), (13 / 8)⟩ : Rectangle).Covered :=
  globalBox5211 globalEscape2680

theorem globalCoverNode10414 : (⟨(13 / 16), (27 / 32), (25 / 16), (13 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (51 / 32) globalCoverNode10412 globalCoverNode10413

theorem globalCoverNode10415 : (⟨(27 / 32), (7 / 8), (25 / 16), (51 / 32)⟩ : Rectangle).Covered :=
  globalBox5212 globalRepelling2379

theorem globalCoverNode10416 : (⟨(27 / 32), (7 / 8), (51 / 32), (13 / 8)⟩ : Rectangle).Covered :=
  globalBox5213 globalRepelling2380

theorem globalCoverNode10417 : (⟨(27 / 32), (7 / 8), (25 / 16), (13 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (51 / 32) globalCoverNode10415 globalCoverNode10416

theorem globalCoverNode10418 : (⟨(13 / 16), (7 / 8), (25 / 16), (13 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (27 / 32) globalCoverNode10414 globalCoverNode10417

theorem globalCoverNode10419 : (⟨(13 / 16), (7 / 8), (3 / 2), (13 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (25 / 16) globalCoverNode10411 globalCoverNode10418

theorem globalCoverNode10420 : (⟨(3 / 4), (7 / 8), (3 / 2), (13 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (13 / 16) globalCoverNode10404 globalCoverNode10419

theorem globalCoverNode10421 : (⟨(3 / 4), (13 / 16), (13 / 8), (27 / 16)⟩ : Rectangle).Covered :=
  globalBox5214 globalRepelling2381

theorem globalCoverNode10422 : (⟨(3 / 4), (13 / 16), (27 / 16), (7 / 4)⟩ : Rectangle).Covered :=
  globalBox5215 globalEscape2681

theorem globalCoverNode10423 : (⟨(3 / 4), (13 / 16), (13 / 8), (7 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (27 / 16) globalCoverNode10421 globalCoverNode10422

theorem globalCoverNode10424 : (⟨(13 / 16), (27 / 32), (13 / 8), (53 / 32)⟩ : Rectangle).Covered :=
  globalBox5216 globalEscape2682

theorem globalCoverNode10425 : (⟨(13 / 16), (27 / 32), (53 / 32), (27 / 16)⟩ : Rectangle).Covered :=
  globalBox5217 globalEscape2683

theorem globalCoverNode10426 : (⟨(13 / 16), (27 / 32), (13 / 8), (27 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (53 / 32) globalCoverNode10424 globalCoverNode10425

theorem globalCoverNode10427 : (⟨(27 / 32), (7 / 8), (13 / 8), (53 / 32)⟩ : Rectangle).Covered :=
  globalBox5218 globalRepelling2382

theorem globalCoverNode10428 : (⟨(27 / 32), (7 / 8), (53 / 32), (27 / 16)⟩ : Rectangle).Covered :=
  globalBox5219 globalEscape2684

theorem globalCoverNode10429 : (⟨(27 / 32), (7 / 8), (13 / 8), (27 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (53 / 32) globalCoverNode10427 globalCoverNode10428

theorem globalCoverNode10430 : (⟨(13 / 16), (7 / 8), (13 / 8), (27 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (27 / 32) globalCoverNode10426 globalCoverNode10429

theorem globalCoverNode10431 : (⟨(13 / 16), (27 / 32), (27 / 16), (7 / 4)⟩ : Rectangle).Covered :=
  globalBox5220 globalEscape2685

theorem globalCoverNode10432 : (⟨(27 / 32), (7 / 8), (27 / 16), (7 / 4)⟩ : Rectangle).Covered :=
  globalBox5221 globalEscape2686

theorem globalCoverNode10433 : (⟨(13 / 16), (7 / 8), (27 / 16), (7 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (27 / 32) globalCoverNode10431 globalCoverNode10432

theorem globalCoverNode10434 : (⟨(13 / 16), (7 / 8), (13 / 8), (7 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (27 / 16) globalCoverNode10430 globalCoverNode10433

theorem globalCoverNode10435 : (⟨(3 / 4), (7 / 8), (13 / 8), (7 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (13 / 16) globalCoverNode10423 globalCoverNode10434

theorem globalCoverNode10436 : (⟨(3 / 4), (7 / 8), (3 / 2), (7 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (13 / 8) globalCoverNode10420 globalCoverNode10435

theorem globalCoverNode10437 : (⟨(7 / 8), (57 / 64), (3 / 2), (97 / 64)⟩ : Rectangle).Covered :=
  globalBox5222 globalRepelling2383

theorem globalCoverNode10438 : (⟨(7 / 8), (57 / 64), (97 / 64), (49 / 32)⟩ : Rectangle).Covered :=
  globalBox5223 globalRepelling2384

theorem globalCoverNode10439 : (⟨(7 / 8), (57 / 64), (3 / 2), (49 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (97 / 64) globalCoverNode10437 globalCoverNode10438

theorem globalCoverNode10440 : (⟨(57 / 64), (229 / 256), (3 / 2), (385 / 256)⟩ : Rectangle).Covered :=
  globalBox5224 globalRepelling2385

theorem globalCoverNode10441 : (⟨(57 / 64), (229 / 256), (385 / 256), (193 / 128)⟩ : Rectangle).Covered :=
  globalBox5225 globalRepelling2386

theorem globalCoverNode10442 : (⟨(57 / 64), (229 / 256), (3 / 2), (193 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (385 / 256) globalCoverNode10440 globalCoverNode10441

theorem globalCoverNode10443 : (⟨(229 / 256), (459 / 512), (3 / 2), (769 / 512)⟩ : Rectangle).Covered :=
  globalBox5226 globalRepelling2387

theorem globalCoverNode10444 : (⟨(229 / 256), (459 / 512), (769 / 512), (385 / 256)⟩ : Rectangle).Covered :=
  globalBox5227 globalRepelling2388

theorem globalCoverNode10445 : (⟨(229 / 256), (459 / 512), (3 / 2), (385 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (769 / 512) globalCoverNode10443 globalCoverNode10444

theorem globalCoverNode10446 : (⟨(459 / 512), (1837 / 2048), (3 / 2), (3073 / 2048)⟩ : Rectangle).Covered :=
  globalBox5228 globalRepelling2389

theorem globalCoverNode10447 : (⟨(459 / 512), (1837 / 2048), (3073 / 2048), (1537 / 1024)⟩ : Rectangle).Covered :=
  globalBox5229 globalRepelling2390

theorem globalCoverNode10448 : (⟨(459 / 512), (1837 / 2048), (3 / 2), (1537 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3073 / 2048) globalCoverNode10446 globalCoverNode10447

theorem globalCoverNode10449 : (⟨(1837 / 2048), (919 / 1024), (3 / 2), (3073 / 2048)⟩ : Rectangle).Covered :=
  globalBox5230 globalRepelling2391

theorem globalCoverNode10450 : (⟨(1837 / 2048), (919 / 1024), (3073 / 2048), (1537 / 1024)⟩ : Rectangle).Covered :=
  globalBox5231 globalRepelling2392

theorem globalCoverNode10451 : (⟨(1837 / 2048), (919 / 1024), (3 / 2), (1537 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3073 / 2048) globalCoverNode10449 globalCoverNode10450

theorem globalCoverNode10452 : (⟨(459 / 512), (919 / 1024), (3 / 2), (1537 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1837 / 2048) globalCoverNode10448 globalCoverNode10451

theorem globalCoverNode10453 : (⟨(459 / 512), (919 / 1024), (1537 / 1024), (769 / 512)⟩ : Rectangle).Covered :=
  globalBox5232 globalRepelling2393

theorem globalCoverNode10454 : (⟨(459 / 512), (919 / 1024), (3 / 2), (769 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1537 / 1024) globalCoverNode10452 globalCoverNode10453

theorem globalCoverNode10455 : (⟨(919 / 1024), (3677 / 4096), (3 / 2), (6145 / 4096)⟩ : Rectangle).Covered :=
  globalBox5233 globalNotCommon06

theorem globalCoverNode10456 : (⟨(919 / 1024), (3677 / 4096), (6145 / 4096), (3073 / 2048)⟩ : Rectangle).Covered :=
  globalBox5234 globalRepelling2394

theorem globalCoverNode10457 : (⟨(919 / 1024), (3677 / 4096), (3 / 2), (3073 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (6145 / 4096) globalCoverNode10455 globalCoverNode10456

theorem globalCoverNode10458 : (⟨(3677 / 4096), (1839 / 2048), (3 / 2), (6145 / 4096)⟩ : Rectangle).Covered :=
  globalBox5235 globalNotCommon06

theorem globalCoverNode10459 : (⟨(3677 / 4096), (1839 / 2048), (6145 / 4096), (3073 / 2048)⟩ : Rectangle).Covered :=
  globalBox5236 globalRepelling2395

theorem globalCoverNode10460 : (⟨(3677 / 4096), (1839 / 2048), (3 / 2), (3073 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (6145 / 4096) globalCoverNode10458 globalCoverNode10459

theorem globalCoverNode10461 : (⟨(919 / 1024), (1839 / 2048), (3 / 2), (3073 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (3677 / 4096) globalCoverNode10457 globalCoverNode10460

theorem globalCoverNode10462 : (⟨(919 / 1024), (1839 / 2048), (3073 / 2048), (1537 / 1024)⟩ : Rectangle).Covered :=
  globalBox5237 globalRepelling2396

theorem globalCoverNode10463 : (⟨(919 / 1024), (1839 / 2048), (3 / 2), (1537 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3073 / 2048) globalCoverNode10461 globalCoverNode10462

theorem globalCoverNode10464 : (⟨(1839 / 2048), (115 / 128), (3 / 2), (3073 / 2048)⟩ : Rectangle).Covered :=
  globalBox5238 globalRepelling2397

theorem globalCoverNode10465 : (⟨(1839 / 2048), (115 / 128), (3073 / 2048), (1537 / 1024)⟩ : Rectangle).Covered :=
  globalBox5239 globalRepelling2398

theorem globalCoverNode10466 : (⟨(1839 / 2048), (115 / 128), (3 / 2), (1537 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3073 / 2048) globalCoverNode10464 globalCoverNode10465

theorem globalCoverNode10467 : (⟨(919 / 1024), (115 / 128), (3 / 2), (1537 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1839 / 2048) globalCoverNode10463 globalCoverNode10466

theorem globalCoverNode10468 : (⟨(919 / 1024), (115 / 128), (1537 / 1024), (769 / 512)⟩ : Rectangle).Covered :=
  globalBox5240 globalRepelling2399

theorem globalCoverNode10469 : (⟨(919 / 1024), (115 / 128), (3 / 2), (769 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1537 / 1024) globalCoverNode10467 globalCoverNode10468

theorem globalCoverNode10470 : (⟨(459 / 512), (115 / 128), (3 / 2), (769 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (919 / 1024) globalCoverNode10454 globalCoverNode10469

theorem globalCoverNode10471 : (⟨(459 / 512), (919 / 1024), (769 / 512), (1539 / 1024)⟩ : Rectangle).Covered :=
  globalBox5241 globalRepelling2400

theorem globalCoverNode10472 : (⟨(459 / 512), (919 / 1024), (1539 / 1024), (385 / 256)⟩ : Rectangle).Covered :=
  globalBox5242 globalRepelling2401

theorem globalCoverNode10473 : (⟨(459 / 512), (919 / 1024), (769 / 512), (385 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1539 / 1024) globalCoverNode10471 globalCoverNode10472

theorem globalCoverNode10474 : (⟨(919 / 1024), (115 / 128), (769 / 512), (1539 / 1024)⟩ : Rectangle).Covered :=
  globalBox5243 globalRepelling2402

theorem globalCoverNode10475 : (⟨(919 / 1024), (115 / 128), (1539 / 1024), (385 / 256)⟩ : Rectangle).Covered :=
  globalBox5244 globalRepelling2403

theorem globalCoverNode10476 : (⟨(919 / 1024), (115 / 128), (769 / 512), (385 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1539 / 1024) globalCoverNode10474 globalCoverNode10475

theorem globalCoverNode10477 : (⟨(459 / 512), (115 / 128), (769 / 512), (385 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (919 / 1024) globalCoverNode10473 globalCoverNode10476

theorem globalCoverNode10478 : (⟨(459 / 512), (115 / 128), (3 / 2), (385 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (769 / 512) globalCoverNode10470 globalCoverNode10477

theorem globalCoverNode10479 : (⟨(229 / 256), (115 / 128), (3 / 2), (385 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (459 / 512) globalCoverNode10445 globalCoverNode10478

theorem globalCoverNode10480 : (⟨(229 / 256), (459 / 512), (385 / 256), (771 / 512)⟩ : Rectangle).Covered :=
  globalBox5245 globalRepelling2404

theorem globalCoverNode10481 : (⟨(229 / 256), (459 / 512), (771 / 512), (193 / 128)⟩ : Rectangle).Covered :=
  globalBox5246 globalRepelling2405

theorem globalCoverNode10482 : (⟨(229 / 256), (459 / 512), (385 / 256), (193 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (771 / 512) globalCoverNode10480 globalCoverNode10481

theorem globalCoverNode10483 : (⟨(459 / 512), (115 / 128), (385 / 256), (771 / 512)⟩ : Rectangle).Covered :=
  globalBox5247 globalRepelling2406

theorem globalCoverNode10484 : (⟨(459 / 512), (115 / 128), (771 / 512), (193 / 128)⟩ : Rectangle).Covered :=
  globalBox5248 globalRepelling2407

theorem globalCoverNode10485 : (⟨(459 / 512), (115 / 128), (385 / 256), (193 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (771 / 512) globalCoverNode10483 globalCoverNode10484

theorem globalCoverNode10486 : (⟨(229 / 256), (115 / 128), (385 / 256), (193 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (459 / 512) globalCoverNode10482 globalCoverNode10485

theorem globalCoverNode10487 : (⟨(229 / 256), (115 / 128), (3 / 2), (193 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (385 / 256) globalCoverNode10479 globalCoverNode10486

theorem globalCoverNode10488 : (⟨(57 / 64), (115 / 128), (3 / 2), (193 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (229 / 256) globalCoverNode10442 globalCoverNode10487

theorem globalCoverNode10489 : (⟨(57 / 64), (229 / 256), (193 / 128), (387 / 256)⟩ : Rectangle).Covered :=
  globalBox5249 globalRepelling2408

theorem globalCoverNode10490 : (⟨(57 / 64), (229 / 256), (387 / 256), (97 / 64)⟩ : Rectangle).Covered :=
  globalBox5250 globalRepelling2409

theorem globalCoverNode10491 : (⟨(57 / 64), (229 / 256), (193 / 128), (97 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (387 / 256) globalCoverNode10489 globalCoverNode10490

theorem globalCoverNode10492 : (⟨(229 / 256), (115 / 128), (193 / 128), (387 / 256)⟩ : Rectangle).Covered :=
  globalBox5251 globalRepelling2410

theorem globalCoverNode10493 : (⟨(229 / 256), (115 / 128), (387 / 256), (97 / 64)⟩ : Rectangle).Covered :=
  globalBox5252 globalRepelling2411

theorem globalCoverNode10494 : (⟨(229 / 256), (115 / 128), (193 / 128), (97 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (387 / 256) globalCoverNode10492 globalCoverNode10493

theorem globalCoverNode10495 : (⟨(57 / 64), (115 / 128), (193 / 128), (97 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (229 / 256) globalCoverNode10491 globalCoverNode10494

theorem globalCoverNode10496 : (⟨(57 / 64), (115 / 128), (3 / 2), (97 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (193 / 128) globalCoverNode10488 globalCoverNode10495

theorem globalCoverNode10497 : (⟨(115 / 128), (921 / 1024), (3 / 2), (1537 / 1024)⟩ : Rectangle).Covered :=
  globalBox5253 globalRepelling2412

theorem globalCoverNode10498 : (⟨(115 / 128), (921 / 1024), (1537 / 1024), (769 / 512)⟩ : Rectangle).Covered :=
  globalBox5254 globalRepelling2413

theorem globalCoverNode10499 : (⟨(115 / 128), (921 / 1024), (3 / 2), (769 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1537 / 1024) globalCoverNode10497 globalCoverNode10498

theorem globalCoverNode10500 : (⟨(921 / 1024), (461 / 512), (3 / 2), (1537 / 1024)⟩ : Rectangle).Covered :=
  globalBox5255 globalRepelling2414

theorem globalCoverNode10501 : (⟨(921 / 1024), (461 / 512), (1537 / 1024), (769 / 512)⟩ : Rectangle).Covered :=
  globalBox5256 globalRepelling2415

theorem globalCoverNode10502 : (⟨(921 / 1024), (461 / 512), (3 / 2), (769 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1537 / 1024) globalCoverNode10500 globalCoverNode10501

theorem globalCoverNode10503 : (⟨(115 / 128), (461 / 512), (3 / 2), (769 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (921 / 1024) globalCoverNode10499 globalCoverNode10502

theorem globalCoverNode10504 : (⟨(115 / 128), (461 / 512), (769 / 512), (385 / 256)⟩ : Rectangle).Covered :=
  globalBox5257 globalRepelling2416

end Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalParameterCover
