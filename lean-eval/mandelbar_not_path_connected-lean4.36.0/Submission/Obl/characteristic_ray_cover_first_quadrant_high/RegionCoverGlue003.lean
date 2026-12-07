import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_first_quadrant_high.RegionCoverGlue002

namespace Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalParameterCover

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalCoverNode08329 : (⟨(14843 / 32768), (3711 / 8192), (9423 / 8192), (37693 / 32768)⟩ : Rectangle).Covered :=
  globalBox4175 globalEscape2054

theorem globalCoverNode08330 : (⟨(14843 / 32768), (3711 / 8192), (37693 / 32768), (18847 / 16384)⟩ : Rectangle).Covered :=
  globalBox4176 globalEscape2055

theorem globalCoverNode08331 : (⟨(14843 / 32768), (3711 / 8192), (9423 / 8192), (18847 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (37693 / 32768) globalCoverNode08329 globalCoverNode08330

theorem globalCoverNode08332 : (⟨(7421 / 16384), (3711 / 8192), (9423 / 8192), (18847 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (14843 / 32768) globalCoverNode08328 globalCoverNode08331

theorem globalCoverNode08333 : (⟨(7421 / 16384), (29685 / 65536), (18847 / 16384), (37695 / 32768)⟩ : Rectangle).Covered :=
  globalBox4177 globalEscape2056

theorem globalCoverNode08334 : (⟨(29685 / 65536), (14843 / 32768), (18847 / 16384), (37695 / 32768)⟩ : Rectangle).Covered :=
  globalBox4178 globalEscape2057

theorem globalCoverNode08335 : (⟨(7421 / 16384), (14843 / 32768), (18847 / 16384), (37695 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (29685 / 65536) globalCoverNode08333 globalCoverNode08334

theorem globalCoverNode08336 : (⟨(7421 / 16384), (29685 / 65536), (37695 / 32768), (589 / 512)⟩ : Rectangle).Covered :=
  globalBox4179 globalEscape2058

theorem globalCoverNode08337 : (⟨(29685 / 65536), (14843 / 32768), (37695 / 32768), (589 / 512)⟩ : Rectangle).Covered :=
  globalBox4180 globalEscape2059

theorem globalCoverNode08338 : (⟨(7421 / 16384), (14843 / 32768), (37695 / 32768), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (29685 / 65536) globalCoverNode08336 globalCoverNode08337

theorem globalCoverNode08339 : (⟨(7421 / 16384), (14843 / 32768), (18847 / 16384), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (37695 / 32768) globalCoverNode08335 globalCoverNode08338

theorem globalCoverNode08340 : (⟨(14843 / 32768), (3711 / 8192), (18847 / 16384), (37695 / 32768)⟩ : Rectangle).Covered :=
  globalBox4181 globalEscape2060

theorem globalCoverNode08341 : (⟨(14843 / 32768), (29687 / 65536), (37695 / 32768), (589 / 512)⟩ : Rectangle).Covered :=
  globalBox4182 globalEscape2061

theorem globalCoverNode08342 : (⟨(29687 / 65536), (3711 / 8192), (37695 / 32768), (589 / 512)⟩ : Rectangle).Covered :=
  globalBox4183 globalEscape2062

theorem globalCoverNode08343 : (⟨(14843 / 32768), (3711 / 8192), (37695 / 32768), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (29687 / 65536) globalCoverNode08341 globalCoverNode08342

theorem globalCoverNode08344 : (⟨(14843 / 32768), (3711 / 8192), (18847 / 16384), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (37695 / 32768) globalCoverNode08340 globalCoverNode08343

theorem globalCoverNode08345 : (⟨(7421 / 16384), (3711 / 8192), (18847 / 16384), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (14843 / 32768) globalCoverNode08339 globalCoverNode08344

theorem globalCoverNode08346 : (⟨(7421 / 16384), (3711 / 8192), (9423 / 8192), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (18847 / 16384) globalCoverNode08332 globalCoverNode08345

theorem globalCoverNode08347 : (⟨(1855 / 4096), (3711 / 8192), (9423 / 8192), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (7421 / 16384) globalCoverNode08325 globalCoverNode08346

theorem globalCoverNode08348 : (⟨(1855 / 4096), (3711 / 8192), (4711 / 4096), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (9423 / 8192) globalCoverNode08280 globalCoverNode08347

theorem globalCoverNode08349 : (⟨(3711 / 8192), (14845 / 32768), (4711 / 4096), (37689 / 32768)⟩ : Rectangle).Covered :=
  globalBox4184 globalEscape2063

theorem globalCoverNode08350 : (⟨(3711 / 8192), (14845 / 32768), (37689 / 32768), (18845 / 16384)⟩ : Rectangle).Covered :=
  globalBox4185 globalEscape2064

theorem globalCoverNode08351 : (⟨(3711 / 8192), (14845 / 32768), (4711 / 4096), (18845 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (37689 / 32768) globalCoverNode08349 globalCoverNode08350

theorem globalCoverNode08352 : (⟨(14845 / 32768), (7423 / 16384), (4711 / 4096), (18845 / 16384)⟩ : Rectangle).Covered :=
  globalBox4186 globalEscape2065

theorem globalCoverNode08353 : (⟨(3711 / 8192), (7423 / 16384), (4711 / 4096), (18845 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (14845 / 32768) globalCoverNode08351 globalCoverNode08352

theorem globalCoverNode08354 : (⟨(3711 / 8192), (14845 / 32768), (18845 / 16384), (37691 / 32768)⟩ : Rectangle).Covered :=
  globalBox4187 globalEscape2066

theorem globalCoverNode08355 : (⟨(3711 / 8192), (14845 / 32768), (37691 / 32768), (9423 / 8192)⟩ : Rectangle).Covered :=
  globalBox4188 globalEscape2067

theorem globalCoverNode08356 : (⟨(3711 / 8192), (14845 / 32768), (18845 / 16384), (9423 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (37691 / 32768) globalCoverNode08354 globalCoverNode08355

theorem globalCoverNode08357 : (⟨(14845 / 32768), (7423 / 16384), (18845 / 16384), (37691 / 32768)⟩ : Rectangle).Covered :=
  globalBox4189 globalEscape2068

theorem globalCoverNode08358 : (⟨(14845 / 32768), (7423 / 16384), (37691 / 32768), (9423 / 8192)⟩ : Rectangle).Covered :=
  globalBox4190 globalEscape2069

theorem globalCoverNode08359 : (⟨(14845 / 32768), (7423 / 16384), (18845 / 16384), (9423 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (37691 / 32768) globalCoverNode08357 globalCoverNode08358

theorem globalCoverNode08360 : (⟨(3711 / 8192), (7423 / 16384), (18845 / 16384), (9423 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (14845 / 32768) globalCoverNode08356 globalCoverNode08359

theorem globalCoverNode08361 : (⟨(3711 / 8192), (7423 / 16384), (4711 / 4096), (9423 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (18845 / 16384) globalCoverNode08353 globalCoverNode08360

theorem globalCoverNode08362 : (⟨(7423 / 16384), (14847 / 32768), (4711 / 4096), (18845 / 16384)⟩ : Rectangle).Covered :=
  globalBox4191 globalEscape2070

theorem globalCoverNode08363 : (⟨(14847 / 32768), (29 / 64), (4711 / 4096), (18845 / 16384)⟩ : Rectangle).Covered :=
  globalBox4192 globalEscape2071

theorem globalCoverNode08364 : (⟨(7423 / 16384), (29 / 64), (4711 / 4096), (18845 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (14847 / 32768) globalCoverNode08362 globalCoverNode08363

theorem globalCoverNode08365 : (⟨(7423 / 16384), (14847 / 32768), (18845 / 16384), (37691 / 32768)⟩ : Rectangle).Covered :=
  globalBox4193 globalEscape2072

theorem globalCoverNode08366 : (⟨(7423 / 16384), (14847 / 32768), (37691 / 32768), (9423 / 8192)⟩ : Rectangle).Covered :=
  globalBox4194 globalEscape2073

theorem globalCoverNode08367 : (⟨(7423 / 16384), (14847 / 32768), (18845 / 16384), (9423 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (37691 / 32768) globalCoverNode08365 globalCoverNode08366

theorem globalCoverNode08368 : (⟨(14847 / 32768), (29 / 64), (18845 / 16384), (37691 / 32768)⟩ : Rectangle).Covered :=
  globalBox4195 globalEscape2074

theorem globalCoverNode08369 : (⟨(14847 / 32768), (29 / 64), (37691 / 32768), (9423 / 8192)⟩ : Rectangle).Covered :=
  globalBox4196 globalEscape2075

theorem globalCoverNode08370 : (⟨(14847 / 32768), (29 / 64), (18845 / 16384), (9423 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (37691 / 32768) globalCoverNode08368 globalCoverNode08369

theorem globalCoverNode08371 : (⟨(7423 / 16384), (29 / 64), (18845 / 16384), (9423 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (14847 / 32768) globalCoverNode08367 globalCoverNode08370

theorem globalCoverNode08372 : (⟨(7423 / 16384), (29 / 64), (4711 / 4096), (9423 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (18845 / 16384) globalCoverNode08364 globalCoverNode08371

theorem globalCoverNode08373 : (⟨(3711 / 8192), (29 / 64), (4711 / 4096), (9423 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (7423 / 16384) globalCoverNode08361 globalCoverNode08372

theorem globalCoverNode08374 : (⟨(3711 / 8192), (14845 / 32768), (9423 / 8192), (37693 / 32768)⟩ : Rectangle).Covered :=
  globalBox4197 globalEscape2076

theorem globalCoverNode08375 : (⟨(3711 / 8192), (14845 / 32768), (37693 / 32768), (18847 / 16384)⟩ : Rectangle).Covered :=
  globalBox4198 globalEscape2077

theorem globalCoverNode08376 : (⟨(3711 / 8192), (14845 / 32768), (9423 / 8192), (18847 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (37693 / 32768) globalCoverNode08374 globalCoverNode08375

theorem globalCoverNode08377 : (⟨(14845 / 32768), (7423 / 16384), (9423 / 8192), (37693 / 32768)⟩ : Rectangle).Covered :=
  globalBox4199 globalEscape2078

theorem globalCoverNode08378 : (⟨(14845 / 32768), (7423 / 16384), (37693 / 32768), (18847 / 16384)⟩ : Rectangle).Covered :=
  globalBox4200 globalEscape2079

theorem globalCoverNode08379 : (⟨(14845 / 32768), (7423 / 16384), (9423 / 8192), (18847 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (37693 / 32768) globalCoverNode08377 globalCoverNode08378

theorem globalCoverNode08380 : (⟨(3711 / 8192), (7423 / 16384), (9423 / 8192), (18847 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (14845 / 32768) globalCoverNode08376 globalCoverNode08379

theorem globalCoverNode08381 : (⟨(3711 / 8192), (14845 / 32768), (18847 / 16384), (37695 / 32768)⟩ : Rectangle).Covered :=
  globalBox4201 globalEscape2080

theorem globalCoverNode08382 : (⟨(3711 / 8192), (14845 / 32768), (37695 / 32768), (589 / 512)⟩ : Rectangle).Covered :=
  globalBox4202 globalEscape2081

theorem globalCoverNode08383 : (⟨(3711 / 8192), (14845 / 32768), (18847 / 16384), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (37695 / 32768) globalCoverNode08381 globalCoverNode08382

theorem globalCoverNode08384 : (⟨(14845 / 32768), (7423 / 16384), (18847 / 16384), (37695 / 32768)⟩ : Rectangle).Covered :=
  globalBox4203 globalEscape2082

theorem globalCoverNode08385 : (⟨(14845 / 32768), (7423 / 16384), (37695 / 32768), (589 / 512)⟩ : Rectangle).Covered :=
  globalBox4204 globalEscape2083

theorem globalCoverNode08386 : (⟨(14845 / 32768), (7423 / 16384), (18847 / 16384), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (37695 / 32768) globalCoverNode08384 globalCoverNode08385

theorem globalCoverNode08387 : (⟨(3711 / 8192), (7423 / 16384), (18847 / 16384), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (14845 / 32768) globalCoverNode08383 globalCoverNode08386

theorem globalCoverNode08388 : (⟨(3711 / 8192), (7423 / 16384), (9423 / 8192), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (18847 / 16384) globalCoverNode08380 globalCoverNode08387

theorem globalCoverNode08389 : (⟨(7423 / 16384), (14847 / 32768), (9423 / 8192), (37693 / 32768)⟩ : Rectangle).Covered :=
  globalBox4205 globalEscape2084

theorem globalCoverNode08390 : (⟨(7423 / 16384), (14847 / 32768), (37693 / 32768), (18847 / 16384)⟩ : Rectangle).Covered :=
  globalBox4206 globalEscape2085

theorem globalCoverNode08391 : (⟨(7423 / 16384), (14847 / 32768), (9423 / 8192), (18847 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (37693 / 32768) globalCoverNode08389 globalCoverNode08390

theorem globalCoverNode08392 : (⟨(14847 / 32768), (29 / 64), (9423 / 8192), (37693 / 32768)⟩ : Rectangle).Covered :=
  globalBox4207 globalEscape2086

theorem globalCoverNode08393 : (⟨(14847 / 32768), (29 / 64), (37693 / 32768), (18847 / 16384)⟩ : Rectangle).Covered :=
  globalBox4208 globalEscape2087

theorem globalCoverNode08394 : (⟨(14847 / 32768), (29 / 64), (9423 / 8192), (18847 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (37693 / 32768) globalCoverNode08392 globalCoverNode08393

theorem globalCoverNode08395 : (⟨(7423 / 16384), (29 / 64), (9423 / 8192), (18847 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (14847 / 32768) globalCoverNode08391 globalCoverNode08394

theorem globalCoverNode08396 : (⟨(7423 / 16384), (14847 / 32768), (18847 / 16384), (37695 / 32768)⟩ : Rectangle).Covered :=
  globalBox4209 globalEscape2088

theorem globalCoverNode08397 : (⟨(7423 / 16384), (14847 / 32768), (37695 / 32768), (589 / 512)⟩ : Rectangle).Covered :=
  globalBox4210 globalEscape2089

theorem globalCoverNode08398 : (⟨(7423 / 16384), (14847 / 32768), (18847 / 16384), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (37695 / 32768) globalCoverNode08396 globalCoverNode08397

theorem globalCoverNode08399 : (⟨(14847 / 32768), (29 / 64), (18847 / 16384), (37695 / 32768)⟩ : Rectangle).Covered :=
  globalBox4211 globalEscape2090

theorem globalCoverNode08400 : (⟨(14847 / 32768), (29 / 64), (37695 / 32768), (589 / 512)⟩ : Rectangle).Covered :=
  globalBox4212 globalEscape2091

theorem globalCoverNode08401 : (⟨(14847 / 32768), (29 / 64), (18847 / 16384), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (37695 / 32768) globalCoverNode08399 globalCoverNode08400

theorem globalCoverNode08402 : (⟨(7423 / 16384), (29 / 64), (18847 / 16384), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (14847 / 32768) globalCoverNode08398 globalCoverNode08401

theorem globalCoverNode08403 : (⟨(7423 / 16384), (29 / 64), (9423 / 8192), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (18847 / 16384) globalCoverNode08395 globalCoverNode08402

theorem globalCoverNode08404 : (⟨(3711 / 8192), (29 / 64), (9423 / 8192), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (7423 / 16384) globalCoverNode08388 globalCoverNode08403

theorem globalCoverNode08405 : (⟨(3711 / 8192), (29 / 64), (4711 / 4096), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (9423 / 8192) globalCoverNode08373 globalCoverNode08404

theorem globalCoverNode08406 : (⟨(1855 / 4096), (29 / 64), (4711 / 4096), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (3711 / 8192) globalCoverNode08348 globalCoverNode08405

theorem globalCoverNode08407 : (⟨(1855 / 4096), (29 / 64), (2355 / 2048), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (4711 / 4096) globalCoverNode08249 globalCoverNode08406

theorem globalCoverNode08408 : (⟨(927 / 2048), (29 / 64), (2355 / 2048), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1855 / 4096) globalCoverNode08230 globalCoverNode08407

theorem globalCoverNode08409 : (⟨(927 / 2048), (29 / 64), (1177 / 1024), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (2355 / 2048) globalCoverNode08167 globalCoverNode08408

theorem globalCoverNode08410 : (⟨(463 / 1024), (29 / 64), (1177 / 1024), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (927 / 2048) globalCoverNode08154 globalCoverNode08409

theorem globalCoverNode08411 : (⟨(463 / 1024), (29 / 64), (147 / 128), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1177 / 1024) globalCoverNode08139 globalCoverNode08410

theorem globalCoverNode08412 : (⟨(231 / 512), (29 / 64), (147 / 128), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (463 / 1024) globalCoverNode08132 globalCoverNode08411

theorem globalCoverNode08413 : (⟨(231 / 512), (463 / 1024), (589 / 512), (1179 / 1024)⟩ : Rectangle).Covered :=
  globalBox4213 globalRepelling1994

theorem globalCoverNode08414 : (⟨(231 / 512), (463 / 1024), (1179 / 1024), (295 / 256)⟩ : Rectangle).Covered :=
  globalBox4214 globalRepelling1995

theorem globalCoverNode08415 : (⟨(231 / 512), (463 / 1024), (589 / 512), (295 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1179 / 1024) globalCoverNode08413 globalCoverNode08414

theorem globalCoverNode08416 : (⟨(463 / 1024), (1853 / 4096), (589 / 512), (4713 / 4096)⟩ : Rectangle).Covered :=
  globalBox4215 globalRepelling1996

theorem globalCoverNode08417 : (⟨(463 / 1024), (1853 / 4096), (4713 / 4096), (2357 / 2048)⟩ : Rectangle).Covered :=
  globalBox4216 globalRepelling1997

theorem globalCoverNode08418 : (⟨(463 / 1024), (1853 / 4096), (589 / 512), (2357 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (4713 / 4096) globalCoverNode08416 globalCoverNode08417

theorem globalCoverNode08419 : (⟨(1853 / 4096), (927 / 2048), (589 / 512), (4713 / 4096)⟩ : Rectangle).Covered :=
  globalBox4217 globalRepelling1998

theorem globalCoverNode08420 : (⟨(1853 / 4096), (927 / 2048), (4713 / 4096), (2357 / 2048)⟩ : Rectangle).Covered :=
  globalBox4218 globalRepelling1999

theorem globalCoverNode08421 : (⟨(1853 / 4096), (927 / 2048), (589 / 512), (2357 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (4713 / 4096) globalCoverNode08419 globalCoverNode08420

theorem globalCoverNode08422 : (⟨(463 / 1024), (927 / 2048), (589 / 512), (2357 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1853 / 4096) globalCoverNode08418 globalCoverNode08421

theorem globalCoverNode08423 : (⟨(463 / 1024), (927 / 2048), (2357 / 2048), (1179 / 1024)⟩ : Rectangle).Covered :=
  globalBox4219 globalRepelling2000

theorem globalCoverNode08424 : (⟨(463 / 1024), (927 / 2048), (589 / 512), (1179 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (2357 / 2048) globalCoverNode08422 globalCoverNode08423

theorem globalCoverNode08425 : (⟨(927 / 2048), (3709 / 8192), (589 / 512), (9425 / 8192)⟩ : Rectangle).Covered :=
  globalBox4220 globalRepelling2001

theorem globalCoverNode08426 : (⟨(927 / 2048), (3709 / 8192), (9425 / 8192), (4713 / 4096)⟩ : Rectangle).Covered :=
  globalBox4221 globalRepelling2002

theorem globalCoverNode08427 : (⟨(927 / 2048), (3709 / 8192), (589 / 512), (4713 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (9425 / 8192) globalCoverNode08425 globalCoverNode08426

theorem globalCoverNode08428 : (⟨(3709 / 8192), (7419 / 16384), (589 / 512), (18849 / 16384)⟩ : Rectangle).Covered :=
  globalBox4222 globalRepelling2003

theorem globalCoverNode08429 : (⟨(3709 / 8192), (7419 / 16384), (18849 / 16384), (9425 / 8192)⟩ : Rectangle).Covered :=
  globalBox4223 globalRepelling2004

theorem globalCoverNode08430 : (⟨(3709 / 8192), (7419 / 16384), (589 / 512), (9425 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (18849 / 16384) globalCoverNode08428 globalCoverNode08429

theorem globalCoverNode08431 : (⟨(7419 / 16384), (14839 / 32768), (589 / 512), (37697 / 32768)⟩ : Rectangle).Covered :=
  globalBox4224 globalRepelling2005

theorem globalCoverNode08432 : (⟨(7419 / 16384), (14839 / 32768), (37697 / 32768), (18849 / 16384)⟩ : Rectangle).Covered :=
  globalBox4225 globalRepelling2006

theorem globalCoverNode08433 : (⟨(7419 / 16384), (14839 / 32768), (589 / 512), (18849 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (37697 / 32768) globalCoverNode08431 globalCoverNode08432

theorem globalCoverNode08434 : (⟨(14839 / 32768), (29679 / 65536), (589 / 512), (75393 / 65536)⟩ : Rectangle).Covered :=
  globalBox4226 globalRepelling2007

theorem globalCoverNode08435 : (⟨(14839 / 32768), (29679 / 65536), (75393 / 65536), (37697 / 32768)⟩ : Rectangle).Covered :=
  globalBox4227 globalRepelling2008

theorem globalCoverNode08436 : (⟨(14839 / 32768), (29679 / 65536), (589 / 512), (37697 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (75393 / 65536) globalCoverNode08434 globalCoverNode08435

theorem globalCoverNode08437 : (⟨(29679 / 65536), (1855 / 4096), (589 / 512), (75393 / 65536)⟩ : Rectangle).Covered :=
  globalBox4228 globalRepelling2009

theorem globalCoverNode08438 : (⟨(29679 / 65536), (1855 / 4096), (75393 / 65536), (37697 / 32768)⟩ : Rectangle).Covered :=
  globalBox4229 globalRepelling2010

theorem globalCoverNode08439 : (⟨(29679 / 65536), (1855 / 4096), (589 / 512), (37697 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (75393 / 65536) globalCoverNode08437 globalCoverNode08438

theorem globalCoverNode08440 : (⟨(14839 / 32768), (1855 / 4096), (589 / 512), (37697 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (29679 / 65536) globalCoverNode08436 globalCoverNode08439

theorem globalCoverNode08441 : (⟨(14839 / 32768), (29679 / 65536), (37697 / 32768), (75395 / 65536)⟩ : Rectangle).Covered :=
  globalBox4230 globalRepelling2011

theorem globalCoverNode08442 : (⟨(14839 / 32768), (29679 / 65536), (75395 / 65536), (18849 / 16384)⟩ : Rectangle).Covered :=
  globalBox4231 globalRepelling2012

theorem globalCoverNode08443 : (⟨(14839 / 32768), (29679 / 65536), (37697 / 32768), (18849 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (75395 / 65536) globalCoverNode08441 globalCoverNode08442

theorem globalCoverNode08444 : (⟨(29679 / 65536), (1855 / 4096), (37697 / 32768), (75395 / 65536)⟩ : Rectangle).Covered :=
  globalBox4232 globalRepelling2013

theorem globalCoverNode08445 : (⟨(29679 / 65536), (1855 / 4096), (75395 / 65536), (18849 / 16384)⟩ : Rectangle).Covered :=
  globalBox4233 globalRepelling2014

theorem globalCoverNode08446 : (⟨(29679 / 65536), (1855 / 4096), (37697 / 32768), (18849 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (75395 / 65536) globalCoverNode08444 globalCoverNode08445

theorem globalCoverNode08447 : (⟨(14839 / 32768), (1855 / 4096), (37697 / 32768), (18849 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (29679 / 65536) globalCoverNode08443 globalCoverNode08446

theorem globalCoverNode08448 : (⟨(14839 / 32768), (1855 / 4096), (589 / 512), (18849 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (37697 / 32768) globalCoverNode08440 globalCoverNode08447

theorem globalCoverNode08449 : (⟨(7419 / 16384), (1855 / 4096), (589 / 512), (18849 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (14839 / 32768) globalCoverNode08433 globalCoverNode08448

theorem globalCoverNode08450 : (⟨(7419 / 16384), (14839 / 32768), (18849 / 16384), (37699 / 32768)⟩ : Rectangle).Covered :=
  globalBox4234 globalRepelling2015

theorem globalCoverNode08451 : (⟨(7419 / 16384), (14839 / 32768), (37699 / 32768), (9425 / 8192)⟩ : Rectangle).Covered :=
  globalBox4235 globalRepelling2016

theorem globalCoverNode08452 : (⟨(7419 / 16384), (14839 / 32768), (18849 / 16384), (9425 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (37699 / 32768) globalCoverNode08450 globalCoverNode08451

theorem globalCoverNode08453 : (⟨(14839 / 32768), (1855 / 4096), (18849 / 16384), (37699 / 32768)⟩ : Rectangle).Covered :=
  globalBox4236 globalRepelling2017

theorem globalCoverNode08454 : (⟨(14839 / 32768), (1855 / 4096), (37699 / 32768), (9425 / 8192)⟩ : Rectangle).Covered :=
  globalBox4237 globalRepelling2018

theorem globalCoverNode08455 : (⟨(14839 / 32768), (1855 / 4096), (18849 / 16384), (9425 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (37699 / 32768) globalCoverNode08453 globalCoverNode08454

theorem globalCoverNode08456 : (⟨(7419 / 16384), (1855 / 4096), (18849 / 16384), (9425 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (14839 / 32768) globalCoverNode08452 globalCoverNode08455

end Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalParameterCover
