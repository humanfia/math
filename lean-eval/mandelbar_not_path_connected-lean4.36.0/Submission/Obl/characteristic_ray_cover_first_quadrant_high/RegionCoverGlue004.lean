import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_first_quadrant_high.RegionCoverGlue003

namespace Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalParameterCover

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalCoverNode08457 : (⟨(7419 / 16384), (1855 / 4096), (589 / 512), (9425 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (18849 / 16384) globalCoverNode08449 globalCoverNode08456

theorem globalCoverNode08458 : (⟨(3709 / 8192), (1855 / 4096), (589 / 512), (9425 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (7419 / 16384) globalCoverNode08430 globalCoverNode08457

theorem globalCoverNode08459 : (⟨(3709 / 8192), (7419 / 16384), (9425 / 8192), (18851 / 16384)⟩ : Rectangle).Covered :=
  globalBox4238 globalRepelling2019

theorem globalCoverNode08460 : (⟨(3709 / 8192), (7419 / 16384), (18851 / 16384), (4713 / 4096)⟩ : Rectangle).Covered :=
  globalBox4239 globalRepelling2020

theorem globalCoverNode08461 : (⟨(3709 / 8192), (7419 / 16384), (9425 / 8192), (4713 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (18851 / 16384) globalCoverNode08459 globalCoverNode08460

theorem globalCoverNode08462 : (⟨(7419 / 16384), (1855 / 4096), (9425 / 8192), (18851 / 16384)⟩ : Rectangle).Covered :=
  globalBox4240 globalRepelling2021

theorem globalCoverNode08463 : (⟨(7419 / 16384), (1855 / 4096), (18851 / 16384), (4713 / 4096)⟩ : Rectangle).Covered :=
  globalBox4241 globalRepelling2022

theorem globalCoverNode08464 : (⟨(7419 / 16384), (1855 / 4096), (9425 / 8192), (4713 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (18851 / 16384) globalCoverNode08462 globalCoverNode08463

theorem globalCoverNode08465 : (⟨(3709 / 8192), (1855 / 4096), (9425 / 8192), (4713 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (7419 / 16384) globalCoverNode08461 globalCoverNode08464

theorem globalCoverNode08466 : (⟨(3709 / 8192), (1855 / 4096), (589 / 512), (4713 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (9425 / 8192) globalCoverNode08458 globalCoverNode08465

theorem globalCoverNode08467 : (⟨(927 / 2048), (1855 / 4096), (589 / 512), (4713 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (3709 / 8192) globalCoverNode08427 globalCoverNode08466

theorem globalCoverNode08468 : (⟨(927 / 2048), (3709 / 8192), (4713 / 4096), (9427 / 8192)⟩ : Rectangle).Covered :=
  globalBox4242 globalRepelling2023

theorem globalCoverNode08469 : (⟨(927 / 2048), (3709 / 8192), (9427 / 8192), (2357 / 2048)⟩ : Rectangle).Covered :=
  globalBox4243 globalRepelling2024

theorem globalCoverNode08470 : (⟨(927 / 2048), (3709 / 8192), (4713 / 4096), (2357 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (9427 / 8192) globalCoverNode08468 globalCoverNode08469

theorem globalCoverNode08471 : (⟨(3709 / 8192), (1855 / 4096), (4713 / 4096), (9427 / 8192)⟩ : Rectangle).Covered :=
  globalBox4244 globalRepelling2025

theorem globalCoverNode08472 : (⟨(3709 / 8192), (1855 / 4096), (9427 / 8192), (2357 / 2048)⟩ : Rectangle).Covered :=
  globalBox4245 globalRepelling2026

theorem globalCoverNode08473 : (⟨(3709 / 8192), (1855 / 4096), (4713 / 4096), (2357 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (9427 / 8192) globalCoverNode08471 globalCoverNode08472

theorem globalCoverNode08474 : (⟨(927 / 2048), (1855 / 4096), (4713 / 4096), (2357 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (3709 / 8192) globalCoverNode08470 globalCoverNode08473

theorem globalCoverNode08475 : (⟨(927 / 2048), (1855 / 4096), (589 / 512), (2357 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (4713 / 4096) globalCoverNode08467 globalCoverNode08474

theorem globalCoverNode08476 : (⟨(1855 / 4096), (59361 / 131072), (589 / 512), (75393 / 65536)⟩ : Rectangle).Covered :=
  globalBox4246 globalEscape2092

theorem globalCoverNode08477 : (⟨(59361 / 131072), (29681 / 65536), (589 / 512), (75393 / 65536)⟩ : Rectangle).Covered :=
  globalBox4247 globalEscape2093

theorem globalCoverNode08478 : (⟨(1855 / 4096), (29681 / 65536), (589 / 512), (75393 / 65536)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (59361 / 131072) globalCoverNode08476 globalCoverNode08477

theorem globalCoverNode08479 : (⟨(1855 / 4096), (59361 / 131072), (75393 / 65536), (37697 / 32768)⟩ : Rectangle).Covered :=
  globalBox4248 globalNotCommon05

theorem globalCoverNode08480 : (⟨(59361 / 131072), (29681 / 65536), (75393 / 65536), (37697 / 32768)⟩ : Rectangle).Covered :=
  globalBox4249 globalNotCommon05

theorem globalCoverNode08481 : (⟨(1855 / 4096), (29681 / 65536), (75393 / 65536), (37697 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (59361 / 131072) globalCoverNode08479 globalCoverNode08480

theorem globalCoverNode08482 : (⟨(1855 / 4096), (29681 / 65536), (589 / 512), (37697 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (75393 / 65536) globalCoverNode08478 globalCoverNode08481

theorem globalCoverNode08483 : (⟨(29681 / 65536), (14841 / 32768), (589 / 512), (37697 / 32768)⟩ : Rectangle).Covered :=
  globalBox4250 globalNotCommon05

theorem globalCoverNode08484 : (⟨(1855 / 4096), (14841 / 32768), (589 / 512), (37697 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (29681 / 65536) globalCoverNode08482 globalCoverNode08483

theorem globalCoverNode08485 : (⟨(1855 / 4096), (14841 / 32768), (37697 / 32768), (18849 / 16384)⟩ : Rectangle).Covered :=
  globalBox4251 globalNotCommon05

theorem globalCoverNode08486 : (⟨(1855 / 4096), (14841 / 32768), (589 / 512), (18849 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (37697 / 32768) globalCoverNode08484 globalCoverNode08485

theorem globalCoverNode08487 : (⟨(14841 / 32768), (7421 / 16384), (589 / 512), (18849 / 16384)⟩ : Rectangle).Covered :=
  globalBox4252 globalNotCommon05

theorem globalCoverNode08488 : (⟨(1855 / 4096), (7421 / 16384), (589 / 512), (18849 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (14841 / 32768) globalCoverNode08486 globalCoverNode08487

theorem globalCoverNode08489 : (⟨(1855 / 4096), (7421 / 16384), (18849 / 16384), (9425 / 8192)⟩ : Rectangle).Covered :=
  globalBox4253 globalNotCommon05

theorem globalCoverNode08490 : (⟨(1855 / 4096), (7421 / 16384), (589 / 512), (9425 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (18849 / 16384) globalCoverNode08488 globalCoverNode08489

theorem globalCoverNode08491 : (⟨(7421 / 16384), (3711 / 8192), (589 / 512), (9425 / 8192)⟩ : Rectangle).Covered :=
  globalBox4254 globalNotCommon05

theorem globalCoverNode08492 : (⟨(1855 / 4096), (3711 / 8192), (589 / 512), (9425 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (7421 / 16384) globalCoverNode08490 globalCoverNode08491

theorem globalCoverNode08493 : (⟨(1855 / 4096), (3711 / 8192), (9425 / 8192), (4713 / 4096)⟩ : Rectangle).Covered :=
  globalBox4255 globalNotCommon05

theorem globalCoverNode08494 : (⟨(1855 / 4096), (3711 / 8192), (589 / 512), (4713 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (9425 / 8192) globalCoverNode08492 globalCoverNode08493

theorem globalCoverNode08495 : (⟨(3711 / 8192), (29 / 64), (589 / 512), (4713 / 4096)⟩ : Rectangle).Covered :=
  globalBox4256 globalNotCommon05

theorem globalCoverNode08496 : (⟨(1855 / 4096), (29 / 64), (589 / 512), (4713 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (3711 / 8192) globalCoverNode08494 globalCoverNode08495

theorem globalCoverNode08497 : (⟨(1855 / 4096), (29 / 64), (4713 / 4096), (2357 / 2048)⟩ : Rectangle).Covered :=
  globalBox4257 globalNotCommon05

theorem globalCoverNode08498 : (⟨(1855 / 4096), (29 / 64), (589 / 512), (2357 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (4713 / 4096) globalCoverNode08496 globalCoverNode08497

theorem globalCoverNode08499 : (⟨(927 / 2048), (29 / 64), (589 / 512), (2357 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1855 / 4096) globalCoverNode08475 globalCoverNode08498

theorem globalCoverNode08500 : (⟨(927 / 2048), (29 / 64), (2357 / 2048), (1179 / 1024)⟩ : Rectangle).Covered :=
  globalBox4258 globalNotCommon05

theorem globalCoverNode08501 : (⟨(927 / 2048), (29 / 64), (589 / 512), (1179 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (2357 / 2048) globalCoverNode08499 globalCoverNode08500

theorem globalCoverNode08502 : (⟨(463 / 1024), (29 / 64), (589 / 512), (1179 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (927 / 2048) globalCoverNode08424 globalCoverNode08501

theorem globalCoverNode08503 : (⟨(463 / 1024), (29 / 64), (1179 / 1024), (295 / 256)⟩ : Rectangle).Covered :=
  globalBox4259 globalRepelling2027

theorem globalCoverNode08504 : (⟨(463 / 1024), (29 / 64), (589 / 512), (295 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1179 / 1024) globalCoverNode08502 globalCoverNode08503

theorem globalCoverNode08505 : (⟨(231 / 512), (29 / 64), (589 / 512), (295 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (463 / 1024) globalCoverNode08415 globalCoverNode08504

theorem globalCoverNode08506 : (⟨(231 / 512), (29 / 64), (147 / 128), (295 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (589 / 512) globalCoverNode08412 globalCoverNode08505

theorem globalCoverNode08507 : (⟨(115 / 256), (29 / 64), (147 / 128), (295 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (231 / 512) globalCoverNode08117 globalCoverNode08506

theorem globalCoverNode08508 : (⟨(115 / 256), (231 / 512), (295 / 256), (591 / 512)⟩ : Rectangle).Covered :=
  globalBox4260 globalRepelling2028

theorem globalCoverNode08509 : (⟨(115 / 256), (231 / 512), (591 / 512), (37 / 32)⟩ : Rectangle).Covered :=
  globalBox4261 globalRepelling2029

theorem globalCoverNode08510 : (⟨(115 / 256), (231 / 512), (295 / 256), (37 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (591 / 512) globalCoverNode08508 globalCoverNode08509

theorem globalCoverNode08511 : (⟨(231 / 512), (29 / 64), (295 / 256), (591 / 512)⟩ : Rectangle).Covered :=
  globalBox4262 globalRepelling2030

theorem globalCoverNode08512 : (⟨(231 / 512), (29 / 64), (591 / 512), (37 / 32)⟩ : Rectangle).Covered :=
  globalBox4263 globalRepelling2031

theorem globalCoverNode08513 : (⟨(231 / 512), (29 / 64), (295 / 256), (37 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (591 / 512) globalCoverNode08511 globalCoverNode08512

theorem globalCoverNode08514 : (⟨(115 / 256), (29 / 64), (295 / 256), (37 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (231 / 512) globalCoverNode08510 globalCoverNode08513

theorem globalCoverNode08515 : (⟨(115 / 256), (29 / 64), (147 / 128), (37 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (295 / 256) globalCoverNode08507 globalCoverNode08514

theorem globalCoverNode08516 : (⟨(57 / 128), (29 / 64), (147 / 128), (37 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (115 / 256) globalCoverNode08108 globalCoverNode08515

theorem globalCoverNode08517 : (⟨(57 / 128), (29 / 64), (73 / 64), (37 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (147 / 128) globalCoverNode08105 globalCoverNode08516

theorem globalCoverNode08518 : (⟨(7 / 16), (29 / 64), (73 / 64), (37 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (57 / 128) globalCoverNode08074 globalCoverNode08517

theorem globalCoverNode08519 : (⟨(7 / 16), (29 / 64), (9 / 8), (37 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (73 / 64) globalCoverNode08065 globalCoverNode08518

theorem globalCoverNode08520 : (⟨(29 / 64), (59 / 128), (9 / 8), (145 / 128)⟩ : Rectangle).Covered :=
  globalBox4264 globalRepelling2032

theorem globalCoverNode08521 : (⟨(29 / 64), (59 / 128), (145 / 128), (73 / 64)⟩ : Rectangle).Covered :=
  globalBox4265 globalRepelling2033

theorem globalCoverNode08522 : (⟨(29 / 64), (59 / 128), (9 / 8), (73 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (145 / 128) globalCoverNode08520 globalCoverNode08521

theorem globalCoverNode08523 : (⟨(59 / 128), (15 / 32), (9 / 8), (145 / 128)⟩ : Rectangle).Covered :=
  globalBox4266 globalRepelling2034

theorem globalCoverNode08524 : (⟨(59 / 128), (15 / 32), (145 / 128), (73 / 64)⟩ : Rectangle).Covered :=
  globalBox4267 globalRepelling2035

theorem globalCoverNode08525 : (⟨(59 / 128), (15 / 32), (9 / 8), (73 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (145 / 128) globalCoverNode08523 globalCoverNode08524

theorem globalCoverNode08526 : (⟨(29 / 64), (15 / 32), (9 / 8), (73 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (59 / 128) globalCoverNode08522 globalCoverNode08525

theorem globalCoverNode08527 : (⟨(29 / 64), (117 / 256), (73 / 64), (293 / 256)⟩ : Rectangle).Covered :=
  globalBox4268 globalRepelling2036

theorem globalCoverNode08528 : (⟨(29 / 64), (233 / 512), (293 / 256), (587 / 512)⟩ : Rectangle).Covered :=
  globalBox4269 globalRepelling2037

theorem globalCoverNode08529 : (⟨(29 / 64), (465 / 1024), (587 / 512), (1175 / 1024)⟩ : Rectangle).Covered :=
  globalBox4270 globalRepelling2038

theorem globalCoverNode08530 : (⟨(29 / 64), (465 / 1024), (1175 / 1024), (147 / 128)⟩ : Rectangle).Covered :=
  globalBox4271 globalRepelling2039

theorem globalCoverNode08531 : (⟨(29 / 64), (465 / 1024), (587 / 512), (147 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1175 / 1024) globalCoverNode08529 globalCoverNode08530

theorem globalCoverNode08532 : (⟨(465 / 1024), (233 / 512), (587 / 512), (1175 / 1024)⟩ : Rectangle).Covered :=
  globalBox4272 globalRepelling2040

theorem globalCoverNode08533 : (⟨(465 / 1024), (233 / 512), (1175 / 1024), (147 / 128)⟩ : Rectangle).Covered :=
  globalBox4273 globalRepelling2041

theorem globalCoverNode08534 : (⟨(465 / 1024), (233 / 512), (587 / 512), (147 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1175 / 1024) globalCoverNode08532 globalCoverNode08533

theorem globalCoverNode08535 : (⟨(29 / 64), (233 / 512), (587 / 512), (147 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (465 / 1024) globalCoverNode08531 globalCoverNode08534

theorem globalCoverNode08536 : (⟨(29 / 64), (233 / 512), (293 / 256), (147 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (587 / 512) globalCoverNode08528 globalCoverNode08535

theorem globalCoverNode08537 : (⟨(233 / 512), (117 / 256), (293 / 256), (587 / 512)⟩ : Rectangle).Covered :=
  globalBox4274 globalRepelling2042

theorem globalCoverNode08538 : (⟨(233 / 512), (117 / 256), (587 / 512), (147 / 128)⟩ : Rectangle).Covered :=
  globalBox4275 globalRepelling2043

theorem globalCoverNode08539 : (⟨(233 / 512), (117 / 256), (293 / 256), (147 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (587 / 512) globalCoverNode08537 globalCoverNode08538

theorem globalCoverNode08540 : (⟨(29 / 64), (117 / 256), (293 / 256), (147 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (233 / 512) globalCoverNode08536 globalCoverNode08539

theorem globalCoverNode08541 : (⟨(29 / 64), (117 / 256), (73 / 64), (147 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (293 / 256) globalCoverNode08527 globalCoverNode08540

theorem globalCoverNode08542 : (⟨(117 / 256), (59 / 128), (73 / 64), (293 / 256)⟩ : Rectangle).Covered :=
  globalBox4276 globalRepelling2044

theorem globalCoverNode08543 : (⟨(117 / 256), (59 / 128), (293 / 256), (147 / 128)⟩ : Rectangle).Covered :=
  globalBox4277 globalRepelling2045

theorem globalCoverNode08544 : (⟨(117 / 256), (59 / 128), (73 / 64), (147 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (293 / 256) globalCoverNode08542 globalCoverNode08543

theorem globalCoverNode08545 : (⟨(29 / 64), (59 / 128), (73 / 64), (147 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (117 / 256) globalCoverNode08541 globalCoverNode08544

theorem globalCoverNode08546 : (⟨(29 / 64), (929 / 2048), (147 / 128), (2353 / 2048)⟩ : Rectangle).Covered :=
  globalBox4278 globalRepelling2046

theorem globalCoverNode08547 : (⟨(29 / 64), (929 / 2048), (2353 / 2048), (1177 / 1024)⟩ : Rectangle).Covered :=
  globalBox4279 globalRepelling2047

theorem globalCoverNode08548 : (⟨(29 / 64), (929 / 2048), (147 / 128), (1177 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (2353 / 2048) globalCoverNode08546 globalCoverNode08547

theorem globalCoverNode08549 : (⟨(929 / 2048), (465 / 1024), (147 / 128), (2353 / 2048)⟩ : Rectangle).Covered :=
  globalBox4280 globalRepelling2048

theorem globalCoverNode08550 : (⟨(929 / 2048), (465 / 1024), (2353 / 2048), (1177 / 1024)⟩ : Rectangle).Covered :=
  globalBox4281 globalRepelling2049

theorem globalCoverNode08551 : (⟨(929 / 2048), (465 / 1024), (147 / 128), (1177 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (2353 / 2048) globalCoverNode08549 globalCoverNode08550

theorem globalCoverNode08552 : (⟨(29 / 64), (465 / 1024), (147 / 128), (1177 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (929 / 2048) globalCoverNode08548 globalCoverNode08551

theorem globalCoverNode08553 : (⟨(29 / 64), (1857 / 4096), (1177 / 1024), (4709 / 4096)⟩ : Rectangle).Covered :=
  globalBox4282 globalRepelling2050

theorem globalCoverNode08554 : (⟨(29 / 64), (1857 / 4096), (4709 / 4096), (2355 / 2048)⟩ : Rectangle).Covered :=
  globalBox4283 globalRepelling2051

theorem globalCoverNode08555 : (⟨(29 / 64), (1857 / 4096), (1177 / 1024), (2355 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (4709 / 4096) globalCoverNode08553 globalCoverNode08554

theorem globalCoverNode08556 : (⟨(1857 / 4096), (929 / 2048), (1177 / 1024), (4709 / 4096)⟩ : Rectangle).Covered :=
  globalBox4284 globalRepelling2052

theorem globalCoverNode08557 : (⟨(1857 / 4096), (929 / 2048), (4709 / 4096), (2355 / 2048)⟩ : Rectangle).Covered :=
  globalBox4285 globalRepelling2053

theorem globalCoverNode08558 : (⟨(1857 / 4096), (929 / 2048), (1177 / 1024), (2355 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (4709 / 4096) globalCoverNode08556 globalCoverNode08557

theorem globalCoverNode08559 : (⟨(29 / 64), (929 / 2048), (1177 / 1024), (2355 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1857 / 4096) globalCoverNode08555 globalCoverNode08558

theorem globalCoverNode08560 : (⟨(29 / 64), (929 / 2048), (2355 / 2048), (589 / 512)⟩ : Rectangle).Covered :=
  globalBox4286 globalNotCommon05

theorem globalCoverNode08561 : (⟨(29 / 64), (929 / 2048), (1177 / 1024), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (2355 / 2048) globalCoverNode08559 globalCoverNode08560

theorem globalCoverNode08562 : (⟨(929 / 2048), (1859 / 4096), (1177 / 1024), (4709 / 4096)⟩ : Rectangle).Covered :=
  globalBox4287 globalRepelling2054

theorem globalCoverNode08563 : (⟨(929 / 2048), (1859 / 4096), (4709 / 4096), (2355 / 2048)⟩ : Rectangle).Covered :=
  globalBox4288 globalRepelling2055

theorem globalCoverNode08564 : (⟨(929 / 2048), (1859 / 4096), (1177 / 1024), (2355 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (4709 / 4096) globalCoverNode08562 globalCoverNode08563

theorem globalCoverNode08565 : (⟨(1859 / 4096), (465 / 1024), (1177 / 1024), (4709 / 4096)⟩ : Rectangle).Covered :=
  globalBox4289 globalRepelling2056

theorem globalCoverNode08566 : (⟨(1859 / 4096), (465 / 1024), (4709 / 4096), (2355 / 2048)⟩ : Rectangle).Covered :=
  globalBox4290 globalRepelling2057

theorem globalCoverNode08567 : (⟨(1859 / 4096), (465 / 1024), (1177 / 1024), (2355 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (4709 / 4096) globalCoverNode08565 globalCoverNode08566

theorem globalCoverNode08568 : (⟨(929 / 2048), (465 / 1024), (1177 / 1024), (2355 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1859 / 4096) globalCoverNode08564 globalCoverNode08567

theorem globalCoverNode08569 : (⟨(929 / 2048), (3717 / 8192), (2355 / 2048), (9421 / 8192)⟩ : Rectangle).Covered :=
  globalBox4291 globalEscape2094

theorem globalCoverNode08570 : (⟨(929 / 2048), (3717 / 8192), (9421 / 8192), (4711 / 4096)⟩ : Rectangle).Covered :=
  globalBox4292 globalNotCommon05

theorem globalCoverNode08571 : (⟨(929 / 2048), (3717 / 8192), (2355 / 2048), (4711 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (9421 / 8192) globalCoverNode08569 globalCoverNode08570

theorem globalCoverNode08572 : (⟨(3717 / 8192), (1859 / 4096), (2355 / 2048), (9421 / 8192)⟩ : Rectangle).Covered :=
  globalBox4293 globalEscape2095

theorem globalCoverNode08573 : (⟨(3717 / 8192), (1859 / 4096), (9421 / 8192), (4711 / 4096)⟩ : Rectangle).Covered :=
  globalBox4294 globalEscape2096

theorem globalCoverNode08574 : (⟨(3717 / 8192), (1859 / 4096), (2355 / 2048), (4711 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (9421 / 8192) globalCoverNode08572 globalCoverNode08573

theorem globalCoverNode08575 : (⟨(929 / 2048), (1859 / 4096), (2355 / 2048), (4711 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (3717 / 8192) globalCoverNode08571 globalCoverNode08574

theorem globalCoverNode08576 : (⟨(929 / 2048), (3717 / 8192), (4711 / 4096), (589 / 512)⟩ : Rectangle).Covered :=
  globalBox4295 globalNotCommon05

theorem globalCoverNode08577 : (⟨(3717 / 8192), (1859 / 4096), (4711 / 4096), (9423 / 8192)⟩ : Rectangle).Covered :=
  globalBox4296 globalEscape2097

theorem globalCoverNode08578 : (⟨(3717 / 8192), (1859 / 4096), (9423 / 8192), (589 / 512)⟩ : Rectangle).Covered :=
  globalBox4297 globalNotCommon05

theorem globalCoverNode08579 : (⟨(3717 / 8192), (1859 / 4096), (4711 / 4096), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (9423 / 8192) globalCoverNode08577 globalCoverNode08578

theorem globalCoverNode08580 : (⟨(929 / 2048), (1859 / 4096), (4711 / 4096), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (3717 / 8192) globalCoverNode08576 globalCoverNode08579

theorem globalCoverNode08581 : (⟨(929 / 2048), (1859 / 4096), (2355 / 2048), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (4711 / 4096) globalCoverNode08575 globalCoverNode08580

theorem globalCoverNode08582 : (⟨(1859 / 4096), (3719 / 8192), (2355 / 2048), (9421 / 8192)⟩ : Rectangle).Covered :=
  globalBox4298 globalEscape2098

theorem globalCoverNode08583 : (⟨(1859 / 4096), (3719 / 8192), (9421 / 8192), (4711 / 4096)⟩ : Rectangle).Covered :=
  globalBox4299 globalEscape2099

theorem globalCoverNode08584 : (⟨(1859 / 4096), (3719 / 8192), (2355 / 2048), (4711 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (9421 / 8192) globalCoverNode08582 globalCoverNode08583

end Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalParameterCover
