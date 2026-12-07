import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_first_quadrant_high.RegionCoverGlue010

namespace Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalParameterCover

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalCoverNode09353 : (⟨(1 / 2), (5 / 8), (5 / 4), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (11 / 8) globalCoverNode09341 globalCoverNode09352

theorem globalCoverNode09354 : (⟨(5 / 8), (11 / 16), (5 / 4), (21 / 16)⟩ : Rectangle).Covered :=
  globalBox4680 globalRepelling2182

theorem globalCoverNode09355 : (⟨(5 / 8), (11 / 16), (21 / 16), (11 / 8)⟩ : Rectangle).Covered :=
  globalBox4681 globalRepelling2183

theorem globalCoverNode09356 : (⟨(5 / 8), (11 / 16), (5 / 4), (11 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (21 / 16) globalCoverNode09354 globalCoverNode09355

theorem globalCoverNode09357 : (⟨(11 / 16), (3 / 4), (5 / 4), (21 / 16)⟩ : Rectangle).Covered :=
  globalBox4682 globalRepelling2184

theorem globalCoverNode09358 : (⟨(11 / 16), (3 / 4), (21 / 16), (11 / 8)⟩ : Rectangle).Covered :=
  globalBox4683 globalRepelling2185

theorem globalCoverNode09359 : (⟨(11 / 16), (3 / 4), (5 / 4), (11 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (21 / 16) globalCoverNode09357 globalCoverNode09358

theorem globalCoverNode09360 : (⟨(5 / 8), (3 / 4), (5 / 4), (11 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (11 / 16) globalCoverNode09356 globalCoverNode09359

theorem globalCoverNode09361 : (⟨(5 / 8), (3 / 4), (11 / 8), (3 / 2)⟩ : Rectangle).Covered :=
  globalBox4684 globalRepelling2186

theorem globalCoverNode09362 : (⟨(5 / 8), (3 / 4), (5 / 4), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (11 / 8) globalCoverNode09360 globalCoverNode09361

theorem globalCoverNode09363 : (⟨(1 / 2), (3 / 4), (5 / 4), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (5 / 8) globalCoverNode09353 globalCoverNode09362

theorem globalCoverNode09364 : (⟨(1 / 2), (3 / 4), 1, (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (5 / 4) globalCoverNode09314 globalCoverNode09363

theorem globalCoverNode09365 : (⟨(3 / 4), (7 / 8), 1, (9 / 8)⟩ : Rectangle).Covered :=
  globalBox4685 globalRepelling2187

theorem globalCoverNode09366 : (⟨(3 / 4), (7 / 8), (9 / 8), (5 / 4)⟩ : Rectangle).Covered :=
  globalBox4686 globalRepelling2188

theorem globalCoverNode09367 : (⟨(3 / 4), (7 / 8), 1, (5 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (9 / 8) globalCoverNode09365 globalCoverNode09366

theorem globalCoverNode09368 : (⟨(7 / 8), 1, 1, (9 / 8)⟩ : Rectangle).Covered :=
  globalBox4687 globalRepelling2189

theorem globalCoverNode09369 : (⟨(7 / 8), 1, (9 / 8), (5 / 4)⟩ : Rectangle).Covered :=
  globalBox4688 globalRepelling2190

theorem globalCoverNode09370 : (⟨(7 / 8), 1, 1, (5 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (9 / 8) globalCoverNode09368 globalCoverNode09369

theorem globalCoverNode09371 : (⟨(3 / 4), 1, 1, (5 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (7 / 8) globalCoverNode09367 globalCoverNode09370

theorem globalCoverNode09372 : (⟨(3 / 4), (13 / 16), (5 / 4), (21 / 16)⟩ : Rectangle).Covered :=
  globalBox4689 globalRepelling2191

theorem globalCoverNode09373 : (⟨(3 / 4), (13 / 16), (21 / 16), (11 / 8)⟩ : Rectangle).Covered :=
  globalBox4690 globalRepelling2192

theorem globalCoverNode09374 : (⟨(3 / 4), (13 / 16), (5 / 4), (11 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (21 / 16) globalCoverNode09372 globalCoverNode09373

theorem globalCoverNode09375 : (⟨(13 / 16), (7 / 8), (5 / 4), (21 / 16)⟩ : Rectangle).Covered :=
  globalBox4691 globalRepelling2193

theorem globalCoverNode09376 : (⟨(13 / 16), (7 / 8), (21 / 16), (11 / 8)⟩ : Rectangle).Covered :=
  globalBox4692 globalRepelling2194

theorem globalCoverNode09377 : (⟨(13 / 16), (7 / 8), (5 / 4), (11 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (21 / 16) globalCoverNode09375 globalCoverNode09376

theorem globalCoverNode09378 : (⟨(3 / 4), (7 / 8), (5 / 4), (11 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (13 / 16) globalCoverNode09374 globalCoverNode09377

theorem globalCoverNode09379 : (⟨(3 / 4), (13 / 16), (11 / 8), (23 / 16)⟩ : Rectangle).Covered :=
  globalBox4693 globalRepelling2195

theorem globalCoverNode09380 : (⟨(3 / 4), (13 / 16), (23 / 16), (3 / 2)⟩ : Rectangle).Covered :=
  globalBox4694 globalRepelling2196

theorem globalCoverNode09381 : (⟨(3 / 4), (13 / 16), (11 / 8), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (23 / 16) globalCoverNode09379 globalCoverNode09380

theorem globalCoverNode09382 : (⟨(13 / 16), (27 / 32), (11 / 8), (45 / 32)⟩ : Rectangle).Covered :=
  globalBox4695 globalRepelling2197

theorem globalCoverNode09383 : (⟨(13 / 16), (27 / 32), (45 / 32), (23 / 16)⟩ : Rectangle).Covered :=
  globalBox4696 globalRepelling2198

theorem globalCoverNode09384 : (⟨(13 / 16), (27 / 32), (11 / 8), (23 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (45 / 32) globalCoverNode09382 globalCoverNode09383

theorem globalCoverNode09385 : (⟨(27 / 32), (7 / 8), (11 / 8), (45 / 32)⟩ : Rectangle).Covered :=
  globalBox4697 globalRepelling2199

theorem globalCoverNode09386 : (⟨(27 / 32), (7 / 8), (45 / 32), (23 / 16)⟩ : Rectangle).Covered :=
  globalBox4698 globalRepelling2200

theorem globalCoverNode09387 : (⟨(27 / 32), (7 / 8), (11 / 8), (23 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (45 / 32) globalCoverNode09385 globalCoverNode09386

theorem globalCoverNode09388 : (⟨(13 / 16), (7 / 8), (11 / 8), (23 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (27 / 32) globalCoverNode09384 globalCoverNode09387

theorem globalCoverNode09389 : (⟨(13 / 16), (27 / 32), (23 / 16), (47 / 32)⟩ : Rectangle).Covered :=
  globalBox4699 globalRepelling2201

theorem globalCoverNode09390 : (⟨(13 / 16), (27 / 32), (47 / 32), (3 / 2)⟩ : Rectangle).Covered :=
  globalBox4700 globalRepelling2202

theorem globalCoverNode09391 : (⟨(13 / 16), (27 / 32), (23 / 16), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (47 / 32) globalCoverNode09389 globalCoverNode09390

theorem globalCoverNode09392 : (⟨(27 / 32), (7 / 8), (23 / 16), (47 / 32)⟩ : Rectangle).Covered :=
  globalBox4701 globalRepelling2203

theorem globalCoverNode09393 : (⟨(27 / 32), (7 / 8), (47 / 32), (3 / 2)⟩ : Rectangle).Covered :=
  globalBox4702 globalRepelling2204

theorem globalCoverNode09394 : (⟨(27 / 32), (7 / 8), (23 / 16), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (47 / 32) globalCoverNode09392 globalCoverNode09393

theorem globalCoverNode09395 : (⟨(13 / 16), (7 / 8), (23 / 16), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (27 / 32) globalCoverNode09391 globalCoverNode09394

theorem globalCoverNode09396 : (⟨(13 / 16), (7 / 8), (11 / 8), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (23 / 16) globalCoverNode09388 globalCoverNode09395

theorem globalCoverNode09397 : (⟨(3 / 4), (7 / 8), (11 / 8), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (13 / 16) globalCoverNode09381 globalCoverNode09396

theorem globalCoverNode09398 : (⟨(3 / 4), (7 / 8), (5 / 4), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (11 / 8) globalCoverNode09378 globalCoverNode09397

theorem globalCoverNode09399 : (⟨(7 / 8), (15 / 16), (5 / 4), (21 / 16)⟩ : Rectangle).Covered :=
  globalBox4703 globalRepelling2205

theorem globalCoverNode09400 : (⟨(7 / 8), (15 / 16), (21 / 16), (11 / 8)⟩ : Rectangle).Covered :=
  globalBox4704 globalRepelling2206

theorem globalCoverNode09401 : (⟨(7 / 8), (15 / 16), (5 / 4), (11 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (21 / 16) globalCoverNode09399 globalCoverNode09400

theorem globalCoverNode09402 : (⟨(15 / 16), 1, (5 / 4), (21 / 16)⟩ : Rectangle).Covered :=
  globalBox4705 globalRepelling2207

theorem globalCoverNode09403 : (⟨(15 / 16), 1, (21 / 16), (11 / 8)⟩ : Rectangle).Covered :=
  globalBox4706 globalRepelling2208

theorem globalCoverNode09404 : (⟨(15 / 16), 1, (5 / 4), (11 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (21 / 16) globalCoverNode09402 globalCoverNode09403

theorem globalCoverNode09405 : (⟨(7 / 8), 1, (5 / 4), (11 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (15 / 16) globalCoverNode09401 globalCoverNode09404

theorem globalCoverNode09406 : (⟨(7 / 8), (29 / 32), (11 / 8), (45 / 32)⟩ : Rectangle).Covered :=
  globalBox4707 globalRepelling2209

theorem globalCoverNode09407 : (⟨(7 / 8), (57 / 64), (45 / 32), (91 / 64)⟩ : Rectangle).Covered :=
  globalBox4708 globalRepelling2210

theorem globalCoverNode09408 : (⟨(7 / 8), (57 / 64), (91 / 64), (23 / 16)⟩ : Rectangle).Covered :=
  globalBox4709 globalRepelling2211

theorem globalCoverNode09409 : (⟨(7 / 8), (57 / 64), (45 / 32), (23 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (91 / 64) globalCoverNode09407 globalCoverNode09408

theorem globalCoverNode09410 : (⟨(57 / 64), (29 / 32), (45 / 32), (91 / 64)⟩ : Rectangle).Covered :=
  globalBox4710 globalRepelling2212

theorem globalCoverNode09411 : (⟨(57 / 64), (29 / 32), (91 / 64), (23 / 16)⟩ : Rectangle).Covered :=
  globalBox4711 globalRepelling2213

theorem globalCoverNode09412 : (⟨(57 / 64), (29 / 32), (45 / 32), (23 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (91 / 64) globalCoverNode09410 globalCoverNode09411

theorem globalCoverNode09413 : (⟨(7 / 8), (29 / 32), (45 / 32), (23 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (57 / 64) globalCoverNode09409 globalCoverNode09412

theorem globalCoverNode09414 : (⟨(7 / 8), (29 / 32), (11 / 8), (23 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (45 / 32) globalCoverNode09406 globalCoverNode09413

theorem globalCoverNode09415 : (⟨(29 / 32), (15 / 16), (11 / 8), (45 / 32)⟩ : Rectangle).Covered :=
  globalBox4712 globalRepelling2214

theorem globalCoverNode09416 : (⟨(29 / 32), (59 / 64), (45 / 32), (91 / 64)⟩ : Rectangle).Covered :=
  globalBox4713 globalEscape2352

theorem globalCoverNode09417 : (⟨(29 / 32), (117 / 128), (91 / 64), (23 / 16)⟩ : Rectangle).Covered :=
  globalBox4714 globalEscape2353

theorem globalCoverNode09418 : (⟨(117 / 128), (59 / 64), (91 / 64), (23 / 16)⟩ : Rectangle).Covered :=
  globalBox4715 globalEscape2354

theorem globalCoverNode09419 : (⟨(29 / 32), (59 / 64), (91 / 64), (23 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (117 / 128) globalCoverNode09417 globalCoverNode09418

theorem globalCoverNode09420 : (⟨(29 / 32), (59 / 64), (45 / 32), (23 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (91 / 64) globalCoverNode09416 globalCoverNode09419

theorem globalCoverNode09421 : (⟨(59 / 64), (15 / 16), (45 / 32), (91 / 64)⟩ : Rectangle).Covered :=
  globalBox4716 globalEscape2355

theorem globalCoverNode09422 : (⟨(59 / 64), (15 / 16), (91 / 64), (23 / 16)⟩ : Rectangle).Covered :=
  globalBox4717 globalEscape2356

theorem globalCoverNode09423 : (⟨(59 / 64), (15 / 16), (45 / 32), (23 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (91 / 64) globalCoverNode09421 globalCoverNode09422

theorem globalCoverNode09424 : (⟨(29 / 32), (15 / 16), (45 / 32), (23 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (59 / 64) globalCoverNode09420 globalCoverNode09423

theorem globalCoverNode09425 : (⟨(29 / 32), (15 / 16), (11 / 8), (23 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (45 / 32) globalCoverNode09415 globalCoverNode09424

theorem globalCoverNode09426 : (⟨(7 / 8), (15 / 16), (11 / 8), (23 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (29 / 32) globalCoverNode09414 globalCoverNode09425

theorem globalCoverNode09427 : (⟨(7 / 8), (57 / 64), (23 / 16), (93 / 64)⟩ : Rectangle).Covered :=
  globalBox4718 globalRepelling2215

theorem globalCoverNode09428 : (⟨(7 / 8), (113 / 128), (93 / 64), (187 / 128)⟩ : Rectangle).Covered :=
  globalBox4719 globalRepelling2216

theorem globalCoverNode09429 : (⟨(7 / 8), (113 / 128), (187 / 128), (47 / 32)⟩ : Rectangle).Covered :=
  globalBox4720 globalRepelling2217

theorem globalCoverNode09430 : (⟨(7 / 8), (113 / 128), (93 / 64), (47 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (187 / 128) globalCoverNode09428 globalCoverNode09429

theorem globalCoverNode09431 : (⟨(113 / 128), (57 / 64), (93 / 64), (187 / 128)⟩ : Rectangle).Covered :=
  globalBox4721 globalRepelling2218

theorem globalCoverNode09432 : (⟨(113 / 128), (57 / 64), (187 / 128), (47 / 32)⟩ : Rectangle).Covered :=
  globalBox4722 globalRepelling2219

theorem globalCoverNode09433 : (⟨(113 / 128), (57 / 64), (93 / 64), (47 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (187 / 128) globalCoverNode09431 globalCoverNode09432

theorem globalCoverNode09434 : (⟨(7 / 8), (57 / 64), (93 / 64), (47 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (113 / 128) globalCoverNode09430 globalCoverNode09433

theorem globalCoverNode09435 : (⟨(7 / 8), (57 / 64), (23 / 16), (47 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (93 / 64) globalCoverNode09427 globalCoverNode09434

theorem globalCoverNode09436 : (⟨(57 / 64), (115 / 128), (23 / 16), (185 / 128)⟩ : Rectangle).Covered :=
  globalBox4723 globalRepelling2220

theorem globalCoverNode09437 : (⟨(57 / 64), (115 / 128), (185 / 128), (93 / 64)⟩ : Rectangle).Covered :=
  globalBox4724 globalRepelling2221

theorem globalCoverNode09438 : (⟨(57 / 64), (115 / 128), (23 / 16), (93 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (185 / 128) globalCoverNode09436 globalCoverNode09437

theorem globalCoverNode09439 : (⟨(115 / 128), (29 / 32), (23 / 16), (185 / 128)⟩ : Rectangle).Covered :=
  globalBox4725 globalEscape2357

theorem globalCoverNode09440 : (⟨(115 / 128), (29 / 32), (185 / 128), (93 / 64)⟩ : Rectangle).Covered :=
  globalBox4726 globalEscape2358

theorem globalCoverNode09441 : (⟨(115 / 128), (29 / 32), (23 / 16), (93 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (185 / 128) globalCoverNode09439 globalCoverNode09440

theorem globalCoverNode09442 : (⟨(57 / 64), (29 / 32), (23 / 16), (93 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (115 / 128) globalCoverNode09438 globalCoverNode09441

theorem globalCoverNode09443 : (⟨(57 / 64), (229 / 256), (93 / 64), (187 / 128)⟩ : Rectangle).Covered :=
  globalBox4727 globalEscape2359

theorem globalCoverNode09444 : (⟨(229 / 256), (115 / 128), (93 / 64), (187 / 128)⟩ : Rectangle).Covered :=
  globalBox4728 globalEscape2360

theorem globalCoverNode09445 : (⟨(57 / 64), (115 / 128), (93 / 64), (187 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (229 / 256) globalCoverNode09443 globalCoverNode09444

theorem globalCoverNode09446 : (⟨(57 / 64), (229 / 256), (187 / 128), (375 / 256)⟩ : Rectangle).Covered :=
  globalBox4729 globalEscape2361

theorem globalCoverNode09447 : (⟨(57 / 64), (229 / 256), (375 / 256), (47 / 32)⟩ : Rectangle).Covered :=
  globalBox4730 globalEscape2362

theorem globalCoverNode09448 : (⟨(57 / 64), (229 / 256), (187 / 128), (47 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (375 / 256) globalCoverNode09446 globalCoverNode09447

theorem globalCoverNode09449 : (⟨(229 / 256), (115 / 128), (187 / 128), (375 / 256)⟩ : Rectangle).Covered :=
  globalBox4731 globalEscape2363

theorem globalCoverNode09450 : (⟨(229 / 256), (115 / 128), (375 / 256), (47 / 32)⟩ : Rectangle).Covered :=
  globalBox4732 globalEscape2364

theorem globalCoverNode09451 : (⟨(229 / 256), (115 / 128), (187 / 128), (47 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (375 / 256) globalCoverNode09449 globalCoverNode09450

theorem globalCoverNode09452 : (⟨(57 / 64), (115 / 128), (187 / 128), (47 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (229 / 256) globalCoverNode09448 globalCoverNode09451

theorem globalCoverNode09453 : (⟨(57 / 64), (115 / 128), (93 / 64), (47 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (187 / 128) globalCoverNode09445 globalCoverNode09452

theorem globalCoverNode09454 : (⟨(115 / 128), (231 / 256), (93 / 64), (187 / 128)⟩ : Rectangle).Covered :=
  globalBox4733 globalEscape2365

theorem globalCoverNode09455 : (⟨(231 / 256), (29 / 32), (93 / 64), (187 / 128)⟩ : Rectangle).Covered :=
  globalBox4734 globalEscape2366

theorem globalCoverNode09456 : (⟨(115 / 128), (29 / 32), (93 / 64), (187 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (231 / 256) globalCoverNode09454 globalCoverNode09455

theorem globalCoverNode09457 : (⟨(115 / 128), (231 / 256), (187 / 128), (375 / 256)⟩ : Rectangle).Covered :=
  globalBox4735 globalEscape2367

theorem globalCoverNode09458 : (⟨(115 / 128), (231 / 256), (375 / 256), (47 / 32)⟩ : Rectangle).Covered :=
  globalBox4736 globalEscape2368

theorem globalCoverNode09459 : (⟨(115 / 128), (231 / 256), (187 / 128), (47 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (375 / 256) globalCoverNode09457 globalCoverNode09458

theorem globalCoverNode09460 : (⟨(231 / 256), (29 / 32), (187 / 128), (375 / 256)⟩ : Rectangle).Covered :=
  globalBox4737 globalEscape2369

theorem globalCoverNode09461 : (⟨(231 / 256), (29 / 32), (375 / 256), (47 / 32)⟩ : Rectangle).Covered :=
  globalBox4738 globalEscape2370

theorem globalCoverNode09462 : (⟨(231 / 256), (29 / 32), (187 / 128), (47 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (375 / 256) globalCoverNode09460 globalCoverNode09461

theorem globalCoverNode09463 : (⟨(115 / 128), (29 / 32), (187 / 128), (47 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (231 / 256) globalCoverNode09459 globalCoverNode09462

theorem globalCoverNode09464 : (⟨(115 / 128), (29 / 32), (93 / 64), (47 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (187 / 128) globalCoverNode09456 globalCoverNode09463

theorem globalCoverNode09465 : (⟨(57 / 64), (29 / 32), (93 / 64), (47 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (115 / 128) globalCoverNode09453 globalCoverNode09464

theorem globalCoverNode09466 : (⟨(57 / 64), (29 / 32), (23 / 16), (47 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (93 / 64) globalCoverNode09442 globalCoverNode09465

theorem globalCoverNode09467 : (⟨(7 / 8), (29 / 32), (23 / 16), (47 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (57 / 64) globalCoverNode09435 globalCoverNode09466

theorem globalCoverNode09468 : (⟨(7 / 8), (113 / 128), (47 / 32), (189 / 128)⟩ : Rectangle).Covered :=
  globalBox4739 globalRepelling2222

theorem globalCoverNode09469 : (⟨(7 / 8), (113 / 128), (189 / 128), (95 / 64)⟩ : Rectangle).Covered :=
  globalBox4740 globalRepelling2223

theorem globalCoverNode09470 : (⟨(7 / 8), (113 / 128), (47 / 32), (95 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (189 / 128) globalCoverNode09468 globalCoverNode09469

theorem globalCoverNode09471 : (⟨(113 / 128), (57 / 64), (47 / 32), (189 / 128)⟩ : Rectangle).Covered :=
  globalBox4741 globalRepelling2224

theorem globalCoverNode09472 : (⟨(113 / 128), (57 / 64), (189 / 128), (95 / 64)⟩ : Rectangle).Covered :=
  globalBox4742 globalRepelling2225

theorem globalCoverNode09473 : (⟨(113 / 128), (57 / 64), (47 / 32), (95 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (189 / 128) globalCoverNode09471 globalCoverNode09472

theorem globalCoverNode09474 : (⟨(7 / 8), (57 / 64), (47 / 32), (95 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (113 / 128) globalCoverNode09470 globalCoverNode09473

theorem globalCoverNode09475 : (⟨(7 / 8), (113 / 128), (95 / 64), (191 / 128)⟩ : Rectangle).Covered :=
  globalBox4743 globalRepelling2226

theorem globalCoverNode09476 : (⟨(7 / 8), (113 / 128), (191 / 128), (3 / 2)⟩ : Rectangle).Covered :=
  globalBox4744 globalRepelling2227

theorem globalCoverNode09477 : (⟨(7 / 8), (113 / 128), (95 / 64), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (191 / 128) globalCoverNode09475 globalCoverNode09476

theorem globalCoverNode09478 : (⟨(113 / 128), (57 / 64), (95 / 64), (191 / 128)⟩ : Rectangle).Covered :=
  globalBox4745 globalRepelling2228

theorem globalCoverNode09479 : (⟨(113 / 128), (57 / 64), (191 / 128), (3 / 2)⟩ : Rectangle).Covered :=
  globalBox4746 globalRepelling2229

theorem globalCoverNode09480 : (⟨(113 / 128), (57 / 64), (95 / 64), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (191 / 128) globalCoverNode09478 globalCoverNode09479

end Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalParameterCover
