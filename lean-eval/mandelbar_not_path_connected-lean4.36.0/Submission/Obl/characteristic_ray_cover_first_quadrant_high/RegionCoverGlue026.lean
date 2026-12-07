import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_first_quadrant_high.RegionCoverGlue025

namespace Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalParameterCover

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalCoverNode11273 : (⟨(241 / 256), (121 / 128), (209 / 128), (105 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (419 / 256) globalCoverNode11271 globalCoverNode11272

theorem globalCoverNode11274 : (⟨(15 / 16), (121 / 128), (209 / 128), (105 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (241 / 256) globalCoverNode11264 globalCoverNode11273

theorem globalCoverNode11275 : (⟨(15 / 16), (121 / 128), (13 / 8), (105 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (209 / 128) globalCoverNode11251 globalCoverNode11274

theorem globalCoverNode11276 : (⟨(121 / 128), (61 / 64), (13 / 8), (209 / 128)⟩ : Rectangle).Covered :=
  globalBox5643 globalRepelling2580

theorem globalCoverNode11277 : (⟨(121 / 128), (243 / 256), (209 / 128), (419 / 256)⟩ : Rectangle).Covered :=
  globalBox5644 globalRepelling2581

theorem globalCoverNode11278 : (⟨(121 / 128), (243 / 256), (419 / 256), (105 / 64)⟩ : Rectangle).Covered :=
  globalBox5645 globalRepelling2582

theorem globalCoverNode11279 : (⟨(121 / 128), (243 / 256), (209 / 128), (105 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (419 / 256) globalCoverNode11277 globalCoverNode11278

theorem globalCoverNode11280 : (⟨(243 / 256), (61 / 64), (209 / 128), (419 / 256)⟩ : Rectangle).Covered :=
  globalBox5646 globalRepelling2583

theorem globalCoverNode11281 : (⟨(243 / 256), (61 / 64), (419 / 256), (105 / 64)⟩ : Rectangle).Covered :=
  globalBox5647 globalRepelling2584

theorem globalCoverNode11282 : (⟨(243 / 256), (61 / 64), (209 / 128), (105 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (419 / 256) globalCoverNode11280 globalCoverNode11281

theorem globalCoverNode11283 : (⟨(121 / 128), (61 / 64), (209 / 128), (105 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (243 / 256) globalCoverNode11279 globalCoverNode11282

theorem globalCoverNode11284 : (⟨(121 / 128), (61 / 64), (13 / 8), (105 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (209 / 128) globalCoverNode11276 globalCoverNode11283

theorem globalCoverNode11285 : (⟨(15 / 16), (61 / 64), (13 / 8), (105 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (121 / 128) globalCoverNode11275 globalCoverNode11284

theorem globalCoverNode11286 : (⟨(15 / 16), (241 / 256), (105 / 64), (421 / 256)⟩ : Rectangle).Covered :=
  globalBox5648 globalRepelling2585

theorem globalCoverNode11287 : (⟨(15 / 16), (241 / 256), (421 / 256), (211 / 128)⟩ : Rectangle).Covered :=
  globalBox5649 globalRepelling2586

theorem globalCoverNode11288 : (⟨(15 / 16), (241 / 256), (105 / 64), (211 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (421 / 256) globalCoverNode11286 globalCoverNode11287

theorem globalCoverNode11289 : (⟨(241 / 256), (121 / 128), (105 / 64), (421 / 256)⟩ : Rectangle).Covered :=
  globalBox5650 globalRepelling2587

theorem globalCoverNode11290 : (⟨(241 / 256), (121 / 128), (421 / 256), (211 / 128)⟩ : Rectangle).Covered :=
  globalBox5651 globalRepelling2588

theorem globalCoverNode11291 : (⟨(241 / 256), (121 / 128), (105 / 64), (211 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (421 / 256) globalCoverNode11289 globalCoverNode11290

theorem globalCoverNode11292 : (⟨(15 / 16), (121 / 128), (105 / 64), (211 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (241 / 256) globalCoverNode11288 globalCoverNode11291

theorem globalCoverNode11293 : (⟨(15 / 16), (121 / 128), (211 / 128), (53 / 32)⟩ : Rectangle).Covered :=
  globalBox5652 globalRepelling2589

theorem globalCoverNode11294 : (⟨(15 / 16), (121 / 128), (105 / 64), (53 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (211 / 128) globalCoverNode11292 globalCoverNode11293

theorem globalCoverNode11295 : (⟨(121 / 128), (61 / 64), (105 / 64), (211 / 128)⟩ : Rectangle).Covered :=
  globalBox5653 globalRepelling2590

theorem globalCoverNode11296 : (⟨(121 / 128), (61 / 64), (211 / 128), (53 / 32)⟩ : Rectangle).Covered :=
  globalBox5654 globalRepelling2591

theorem globalCoverNode11297 : (⟨(121 / 128), (61 / 64), (105 / 64), (53 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (211 / 128) globalCoverNode11295 globalCoverNode11296

theorem globalCoverNode11298 : (⟨(15 / 16), (61 / 64), (105 / 64), (53 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (121 / 128) globalCoverNode11294 globalCoverNode11297

theorem globalCoverNode11299 : (⟨(15 / 16), (61 / 64), (13 / 8), (53 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (105 / 64) globalCoverNode11285 globalCoverNode11298

theorem globalCoverNode11300 : (⟨(61 / 64), (31 / 32), (13 / 8), (105 / 64)⟩ : Rectangle).Covered :=
  globalBox5655 globalRepelling2592

theorem globalCoverNode11301 : (⟨(61 / 64), (31 / 32), (105 / 64), (53 / 32)⟩ : Rectangle).Covered :=
  globalBox5656 globalRepelling2593

theorem globalCoverNode11302 : (⟨(61 / 64), (31 / 32), (13 / 8), (53 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (105 / 64) globalCoverNode11300 globalCoverNode11301

theorem globalCoverNode11303 : (⟨(15 / 16), (31 / 32), (13 / 8), (53 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (61 / 64) globalCoverNode11299 globalCoverNode11302

theorem globalCoverNode11304 : (⟨(15 / 16), (61 / 64), (53 / 32), (107 / 64)⟩ : Rectangle).Covered :=
  globalBox5657 globalRepelling2594

theorem globalCoverNode11305 : (⟨(15 / 16), (61 / 64), (107 / 64), (27 / 16)⟩ : Rectangle).Covered :=
  globalBox5658 globalRepelling2595

theorem globalCoverNode11306 : (⟨(15 / 16), (61 / 64), (53 / 32), (27 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (107 / 64) globalCoverNode11304 globalCoverNode11305

theorem globalCoverNode11307 : (⟨(61 / 64), (31 / 32), (53 / 32), (107 / 64)⟩ : Rectangle).Covered :=
  globalBox5659 globalRepelling2596

theorem globalCoverNode11308 : (⟨(61 / 64), (31 / 32), (107 / 64), (27 / 16)⟩ : Rectangle).Covered :=
  globalBox5660 globalRepelling2597

theorem globalCoverNode11309 : (⟨(61 / 64), (31 / 32), (53 / 32), (27 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (107 / 64) globalCoverNode11307 globalCoverNode11308

theorem globalCoverNode11310 : (⟨(15 / 16), (31 / 32), (53 / 32), (27 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (61 / 64) globalCoverNode11306 globalCoverNode11309

theorem globalCoverNode11311 : (⟨(15 / 16), (31 / 32), (13 / 8), (27 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (53 / 32) globalCoverNode11303 globalCoverNode11310

theorem globalCoverNode11312 : (⟨(31 / 32), 1, (13 / 8), (53 / 32)⟩ : Rectangle).Covered :=
  globalBox5661 globalRepelling2598

theorem globalCoverNode11313 : (⟨(31 / 32), 1, (53 / 32), (27 / 16)⟩ : Rectangle).Covered :=
  globalBox5662 globalRepelling2599

theorem globalCoverNode11314 : (⟨(31 / 32), 1, (13 / 8), (27 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (53 / 32) globalCoverNode11312 globalCoverNode11313

theorem globalCoverNode11315 : (⟨(15 / 16), 1, (13 / 8), (27 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (31 / 32) globalCoverNode11311 globalCoverNode11314

theorem globalCoverNode11316 : (⟨(15 / 16), (31 / 32), (27 / 16), (55 / 32)⟩ : Rectangle).Covered :=
  globalBox5663 globalRepelling2600

theorem globalCoverNode11317 : (⟨(15 / 16), (31 / 32), (55 / 32), (7 / 4)⟩ : Rectangle).Covered :=
  globalBox5664 globalRepelling2601

theorem globalCoverNode11318 : (⟨(15 / 16), (31 / 32), (27 / 16), (7 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (55 / 32) globalCoverNode11316 globalCoverNode11317

theorem globalCoverNode11319 : (⟨(31 / 32), 1, (27 / 16), (55 / 32)⟩ : Rectangle).Covered :=
  globalBox5665 globalRepelling2602

theorem globalCoverNode11320 : (⟨(31 / 32), 1, (55 / 32), (7 / 4)⟩ : Rectangle).Covered :=
  globalBox5666 globalRepelling2603

theorem globalCoverNode11321 : (⟨(31 / 32), 1, (27 / 16), (7 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (55 / 32) globalCoverNode11319 globalCoverNode11320

theorem globalCoverNode11322 : (⟨(15 / 16), 1, (27 / 16), (7 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (31 / 32) globalCoverNode11318 globalCoverNode11321

theorem globalCoverNode11323 : (⟨(15 / 16), 1, (13 / 8), (7 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (27 / 16) globalCoverNode11315 globalCoverNode11322

theorem globalCoverNode11324 : (⟨(7 / 8), 1, (13 / 8), (7 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (15 / 16) globalCoverNode10810 globalCoverNode11323

theorem globalCoverNode11325 : (⟨(7 / 8), 1, (3 / 2), (7 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (13 / 8) globalCoverNode10641 globalCoverNode11324

theorem globalCoverNode11326 : (⟨(3 / 4), 1, (3 / 2), (7 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (7 / 8) globalCoverNode10436 globalCoverNode11325

theorem globalCoverNode11327 : (⟨(3 / 4), (13 / 16), (7 / 4), (15 / 8)⟩ : Rectangle).Covered :=
  globalBox5667 globalEscape2902

theorem globalCoverNode11328 : (⟨(13 / 16), (7 / 8), (7 / 4), (29 / 16)⟩ : Rectangle).Covered :=
  globalBox5668 globalEscape2903

theorem globalCoverNode11329 : (⟨(13 / 16), (7 / 8), (29 / 16), (15 / 8)⟩ : Rectangle).Covered :=
  globalBox5669 globalEscape2904

theorem globalCoverNode11330 : (⟨(13 / 16), (7 / 8), (7 / 4), (15 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (29 / 16) globalCoverNode11328 globalCoverNode11329

theorem globalCoverNode11331 : (⟨(3 / 4), (7 / 8), (7 / 4), (15 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (13 / 16) globalCoverNode11327 globalCoverNode11330

theorem globalCoverNode11332 : (⟨(3 / 4), (7 / 8), (15 / 8), 2⟩ : Rectangle).Covered :=
  globalBox5670

theorem globalCoverNode11333 : (⟨(3 / 4), (7 / 8), (7 / 4), 2⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (15 / 8) globalCoverNode11331 globalCoverNode11332

theorem globalCoverNode11334 : (⟨(7 / 8), (29 / 32), (7 / 4), (29 / 16)⟩ : Rectangle).Covered :=
  globalBox5671 globalEscape2905

theorem globalCoverNode11335 : (⟨(29 / 32), (15 / 16), (7 / 4), (29 / 16)⟩ : Rectangle).Covered :=
  globalBox5672 globalEscape2906

theorem globalCoverNode11336 : (⟨(7 / 8), (15 / 16), (7 / 4), (29 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (29 / 32) globalCoverNode11334 globalCoverNode11335

theorem globalCoverNode11337 : (⟨(7 / 8), (15 / 16), (29 / 16), (15 / 8)⟩ : Rectangle).Covered :=
  globalBox5673

theorem globalCoverNode11338 : (⟨(7 / 8), (15 / 16), (7 / 4), (15 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (29 / 16) globalCoverNode11336 globalCoverNode11337

theorem globalCoverNode11339 : (⟨(15 / 16), 1, (7 / 4), (29 / 16)⟩ : Rectangle).Covered :=
  globalBox5674 globalRepelling2604

theorem globalCoverNode11340 : (⟨(15 / 16), 1, (29 / 16), (15 / 8)⟩ : Rectangle).Covered :=
  globalBox5675

theorem globalCoverNode11341 : (⟨(15 / 16), 1, (7 / 4), (15 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (29 / 16) globalCoverNode11339 globalCoverNode11340

theorem globalCoverNode11342 : (⟨(7 / 8), 1, (7 / 4), (15 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (15 / 16) globalCoverNode11338 globalCoverNode11341

theorem globalCoverNode11343 : (⟨(7 / 8), 1, (15 / 8), 2⟩ : Rectangle).Covered :=
  globalBox5676

theorem globalCoverNode11344 : (⟨(7 / 8), 1, (7 / 4), 2⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (15 / 8) globalCoverNode11342 globalCoverNode11343

theorem globalCoverNode11345 : (⟨(3 / 4), 1, (7 / 4), 2⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (7 / 8) globalCoverNode11333 globalCoverNode11344

theorem globalCoverNode11346 : (⟨(3 / 4), 1, (3 / 2), 2⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7 / 4) globalCoverNode11326 globalCoverNode11345

theorem globalCoverNode11347 : (⟨(1 / 2), 1, (3 / 2), 2⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (3 / 4) globalCoverNode10401 globalCoverNode11346

theorem globalCoverNode11348 : (⟨(1 / 2), 1, 1, 2⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 2) globalCoverNode10384 globalCoverNode11347

theorem globalCoverNode11349 : (⟨0, 1, 1, 2⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1 / 2) globalCoverNode09269 globalCoverNode11348

theorem globalCoverNode11368 : (⟨1, (5 / 4), 1, (5 / 4)⟩ : Rectangle).Covered :=
  globalBox5686 globalRepelling2606

theorem globalCoverNode11369 : (⟨1, (17 / 16), (5 / 4), (21 / 16)⟩ : Rectangle).Covered :=
  globalBox5687 globalEscape2915

theorem globalCoverNode11370 : (⟨1, (17 / 16), (21 / 16), (11 / 8)⟩ : Rectangle).Covered :=
  globalBox5688 globalEscape2916

theorem globalCoverNode11371 : (⟨1, (17 / 16), (5 / 4), (11 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (21 / 16) globalCoverNode11369 globalCoverNode11370

theorem globalCoverNode11372 : (⟨(17 / 16), (9 / 8), (5 / 4), (11 / 8)⟩ : Rectangle).Covered :=
  globalBox5689 globalEscape2917

theorem globalCoverNode11373 : (⟨1, (9 / 8), (5 / 4), (11 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (17 / 16) globalCoverNode11371 globalCoverNode11372

theorem globalCoverNode11374 : (⟨1, (17 / 16), (11 / 8), (23 / 16)⟩ : Rectangle).Covered :=
  globalBox5690 globalEscape2918

theorem globalCoverNode11375 : (⟨1, (33 / 32), (23 / 16), (3 / 2)⟩ : Rectangle).Covered :=
  globalBox5691 globalEscape2919

theorem globalCoverNode11376 : (⟨(33 / 32), (17 / 16), (23 / 16), (3 / 2)⟩ : Rectangle).Covered :=
  globalBox5692 globalEscape2920

theorem globalCoverNode11377 : (⟨1, (17 / 16), (23 / 16), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (33 / 32) globalCoverNode11375 globalCoverNode11376

theorem globalCoverNode11378 : (⟨1, (17 / 16), (11 / 8), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (23 / 16) globalCoverNode11374 globalCoverNode11377

theorem globalCoverNode11379 : (⟨(17 / 16), (9 / 8), (11 / 8), (23 / 16)⟩ : Rectangle).Covered :=
  globalBox5693 globalEscape2921

theorem globalCoverNode11380 : (⟨(17 / 16), (9 / 8), (23 / 16), (3 / 2)⟩ : Rectangle).Covered :=
  globalBox5694 globalEscape2922

theorem globalCoverNode11381 : (⟨(17 / 16), (9 / 8), (11 / 8), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (23 / 16) globalCoverNode11379 globalCoverNode11380

theorem globalCoverNode11382 : (⟨1, (9 / 8), (11 / 8), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (17 / 16) globalCoverNode11378 globalCoverNode11381

theorem globalCoverNode11383 : (⟨1, (9 / 8), (5 / 4), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (11 / 8) globalCoverNode11373 globalCoverNode11382

theorem globalCoverNode11384 : (⟨(9 / 8), (5 / 4), (5 / 4), (11 / 8)⟩ : Rectangle).Covered :=
  globalBox5695 globalEscape2923

theorem globalCoverNode11385 : (⟨(9 / 8), (5 / 4), (11 / 8), (3 / 2)⟩ : Rectangle).Covered :=
  globalBox5696 globalEscape2924

theorem globalCoverNode11386 : (⟨(9 / 8), (5 / 4), (5 / 4), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (11 / 8) globalCoverNode11384 globalCoverNode11385

theorem globalCoverNode11387 : (⟨1, (5 / 4), (5 / 4), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (9 / 8) globalCoverNode11383 globalCoverNode11386

theorem globalCoverNode11388 : (⟨1, (5 / 4), 1, (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (5 / 4) globalCoverNode11368 globalCoverNode11387

theorem globalCoverNode11389 : (⟨(5 / 4), (3 / 2), 1, (5 / 4)⟩ : Rectangle).Covered :=
  globalBox5697 globalEscape2925

theorem globalCoverNode11390 : (⟨(5 / 4), (3 / 2), (5 / 4), (3 / 2)⟩ : Rectangle).Covered :=
  globalBox5698 globalEscape2926

theorem globalCoverNode11391 : (⟨(5 / 4), (3 / 2), 1, (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (5 / 4) globalCoverNode11389 globalCoverNode11390

theorem globalCoverNode11392 : (⟨1, (3 / 2), 1, (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (5 / 4) globalCoverNode11388 globalCoverNode11391

theorem globalCoverNode11393 : (⟨1, (33 / 32), (3 / 2), (49 / 32)⟩ : Rectangle).Covered :=
  globalBox5699 globalEscape2927

theorem globalCoverNode11394 : (⟨1, (33 / 32), (49 / 32), (25 / 16)⟩ : Rectangle).Covered :=
  globalBox5700 globalEscape2928

theorem globalCoverNode11395 : (⟨1, (33 / 32), (3 / 2), (25 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (49 / 32) globalCoverNode11393 globalCoverNode11394

theorem globalCoverNode11396 : (⟨(33 / 32), (17 / 16), (3 / 2), (25 / 16)⟩ : Rectangle).Covered :=
  globalBox5701 globalEscape2929

theorem globalCoverNode11397 : (⟨1, (17 / 16), (3 / 2), (25 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (33 / 32) globalCoverNode11395 globalCoverNode11396

theorem globalCoverNode11398 : (⟨1, (17 / 16), (25 / 16), (13 / 8)⟩ : Rectangle).Covered :=
  globalBox5702 globalRepelling2607

theorem globalCoverNode11399 : (⟨1, (17 / 16), (3 / 2), (13 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (25 / 16) globalCoverNode11397 globalCoverNode11398

theorem globalCoverNode11400 : (⟨(17 / 16), (9 / 8), (3 / 2), (25 / 16)⟩ : Rectangle).Covered :=
  globalBox5703 globalEscape2930

theorem globalCoverNode11401 : (⟨(17 / 16), (9 / 8), (25 / 16), (13 / 8)⟩ : Rectangle).Covered :=
  globalBox5704 globalEscape2931

theorem globalCoverNode11402 : (⟨(17 / 16), (9 / 8), (3 / 2), (13 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (25 / 16) globalCoverNode11400 globalCoverNode11401

theorem globalCoverNode11403 : (⟨1, (9 / 8), (3 / 2), (13 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (17 / 16) globalCoverNode11399 globalCoverNode11402

theorem globalCoverNode11404 : (⟨1, (17 / 16), (13 / 8), (27 / 16)⟩ : Rectangle).Covered :=
  globalBox5705 globalRepelling2608

theorem globalCoverNode11405 : (⟨1, (17 / 16), (27 / 16), (7 / 4)⟩ : Rectangle).Covered :=
  globalBox5706 globalRepelling2609

theorem globalCoverNode11406 : (⟨1, (17 / 16), (13 / 8), (7 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (27 / 16) globalCoverNode11404 globalCoverNode11405

theorem globalCoverNode11407 : (⟨(17 / 16), (9 / 8), (13 / 8), (27 / 16)⟩ : Rectangle).Covered :=
  globalBox5707 globalRepelling2610

theorem globalCoverNode11408 : (⟨(17 / 16), (9 / 8), (27 / 16), (7 / 4)⟩ : Rectangle).Covered :=
  globalBox5708 globalRepelling2611

theorem globalCoverNode11409 : (⟨(17 / 16), (9 / 8), (13 / 8), (7 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (27 / 16) globalCoverNode11407 globalCoverNode11408

theorem globalCoverNode11410 : (⟨1, (9 / 8), (13 / 8), (7 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (17 / 16) globalCoverNode11406 globalCoverNode11409

theorem globalCoverNode11411 : (⟨1, (9 / 8), (3 / 2), (7 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (13 / 8) globalCoverNode11403 globalCoverNode11410

theorem globalCoverNode11412 : (⟨(9 / 8), (19 / 16), (3 / 2), (25 / 16)⟩ : Rectangle).Covered :=
  globalBox5709 globalEscape2932

theorem globalCoverNode11413 : (⟨(9 / 8), (19 / 16), (25 / 16), (13 / 8)⟩ : Rectangle).Covered :=
  globalBox5710 globalEscape2933

theorem globalCoverNode11414 : (⟨(9 / 8), (19 / 16), (3 / 2), (13 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (25 / 16) globalCoverNode11412 globalCoverNode11413

theorem globalCoverNode11415 : (⟨(19 / 16), (5 / 4), (3 / 2), (13 / 8)⟩ : Rectangle).Covered :=
  globalBox5711 globalEscape2934

theorem globalCoverNode11416 : (⟨(9 / 8), (5 / 4), (3 / 2), (13 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (19 / 16) globalCoverNode11414 globalCoverNode11415

theorem globalCoverNode11417 : (⟨(9 / 8), (19 / 16), (13 / 8), (27 / 16)⟩ : Rectangle).Covered :=
  globalBox5712 globalEscape2935

theorem globalCoverNode11418 : (⟨(9 / 8), (19 / 16), (27 / 16), (7 / 4)⟩ : Rectangle).Covered :=
  globalBox5713

end Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalParameterCover
