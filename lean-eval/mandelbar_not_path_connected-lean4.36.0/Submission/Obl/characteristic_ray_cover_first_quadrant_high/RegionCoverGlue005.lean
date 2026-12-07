import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_first_quadrant_high.RegionCoverGlue004

namespace Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalParameterCover

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalCoverNode08585 : (⟨(3719 / 8192), (465 / 1024), (2355 / 2048), (9421 / 8192)⟩ : Rectangle).Covered :=
  globalBox4300 globalEscape2100

theorem globalCoverNode08586 : (⟨(3719 / 8192), (465 / 1024), (9421 / 8192), (4711 / 4096)⟩ : Rectangle).Covered :=
  globalBox4301 globalEscape2101

theorem globalCoverNode08587 : (⟨(3719 / 8192), (465 / 1024), (2355 / 2048), (4711 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (9421 / 8192) globalCoverNode08585 globalCoverNode08586

theorem globalCoverNode08588 : (⟨(1859 / 4096), (465 / 1024), (2355 / 2048), (4711 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (3719 / 8192) globalCoverNode08584 globalCoverNode08587

theorem globalCoverNode08589 : (⟨(1859 / 4096), (3719 / 8192), (4711 / 4096), (9423 / 8192)⟩ : Rectangle).Covered :=
  globalBox4302 globalEscape2102

theorem globalCoverNode08590 : (⟨(1859 / 4096), (3719 / 8192), (9423 / 8192), (589 / 512)⟩ : Rectangle).Covered :=
  globalBox4303 globalEscape2103

theorem globalCoverNode08591 : (⟨(1859 / 4096), (3719 / 8192), (4711 / 4096), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (9423 / 8192) globalCoverNode08589 globalCoverNode08590

theorem globalCoverNode08592 : (⟨(3719 / 8192), (465 / 1024), (4711 / 4096), (9423 / 8192)⟩ : Rectangle).Covered :=
  globalBox4304 globalEscape2104

theorem globalCoverNode08593 : (⟨(3719 / 8192), (465 / 1024), (9423 / 8192), (589 / 512)⟩ : Rectangle).Covered :=
  globalBox4305 globalEscape2105

theorem globalCoverNode08594 : (⟨(3719 / 8192), (465 / 1024), (4711 / 4096), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (9423 / 8192) globalCoverNode08592 globalCoverNode08593

theorem globalCoverNode08595 : (⟨(1859 / 4096), (465 / 1024), (4711 / 4096), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (3719 / 8192) globalCoverNode08591 globalCoverNode08594

theorem globalCoverNode08596 : (⟨(1859 / 4096), (465 / 1024), (2355 / 2048), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (4711 / 4096) globalCoverNode08588 globalCoverNode08595

theorem globalCoverNode08597 : (⟨(929 / 2048), (465 / 1024), (2355 / 2048), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1859 / 4096) globalCoverNode08581 globalCoverNode08596

theorem globalCoverNode08598 : (⟨(929 / 2048), (465 / 1024), (1177 / 1024), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (2355 / 2048) globalCoverNode08568 globalCoverNode08597

theorem globalCoverNode08599 : (⟨(29 / 64), (465 / 1024), (1177 / 1024), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (929 / 2048) globalCoverNode08561 globalCoverNode08598

theorem globalCoverNode08600 : (⟨(29 / 64), (465 / 1024), (147 / 128), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1177 / 1024) globalCoverNode08552 globalCoverNode08599

theorem globalCoverNode08601 : (⟨(465 / 1024), (931 / 2048), (147 / 128), (2353 / 2048)⟩ : Rectangle).Covered :=
  globalBox4306 globalRepelling2058

theorem globalCoverNode08602 : (⟨(465 / 1024), (931 / 2048), (2353 / 2048), (1177 / 1024)⟩ : Rectangle).Covered :=
  globalBox4307 globalRepelling2059

theorem globalCoverNode08603 : (⟨(465 / 1024), (931 / 2048), (147 / 128), (1177 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (2353 / 2048) globalCoverNode08601 globalCoverNode08602

theorem globalCoverNode08604 : (⟨(931 / 2048), (233 / 512), (147 / 128), (2353 / 2048)⟩ : Rectangle).Covered :=
  globalBox4308 globalRepelling2060

theorem globalCoverNode08605 : (⟨(931 / 2048), (233 / 512), (2353 / 2048), (1177 / 1024)⟩ : Rectangle).Covered :=
  globalBox4309 globalRepelling2061

theorem globalCoverNode08606 : (⟨(931 / 2048), (233 / 512), (147 / 128), (1177 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (2353 / 2048) globalCoverNode08604 globalCoverNode08605

theorem globalCoverNode08607 : (⟨(465 / 1024), (233 / 512), (147 / 128), (1177 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (931 / 2048) globalCoverNode08603 globalCoverNode08606

theorem globalCoverNode08608 : (⟨(465 / 1024), (1861 / 4096), (1177 / 1024), (4709 / 4096)⟩ : Rectangle).Covered :=
  globalBox4310 globalRepelling2062

theorem globalCoverNode08609 : (⟨(465 / 1024), (1861 / 4096), (4709 / 4096), (2355 / 2048)⟩ : Rectangle).Covered :=
  globalBox4311 globalRepelling2063

theorem globalCoverNode08610 : (⟨(465 / 1024), (1861 / 4096), (1177 / 1024), (2355 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (4709 / 4096) globalCoverNode08608 globalCoverNode08609

theorem globalCoverNode08611 : (⟨(1861 / 4096), (931 / 2048), (1177 / 1024), (4709 / 4096)⟩ : Rectangle).Covered :=
  globalBox4312 globalEscape2106

theorem globalCoverNode08612 : (⟨(1861 / 4096), (931 / 2048), (4709 / 4096), (2355 / 2048)⟩ : Rectangle).Covered :=
  globalBox4313 globalEscape2107

theorem globalCoverNode08613 : (⟨(1861 / 4096), (931 / 2048), (1177 / 1024), (2355 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (4709 / 4096) globalCoverNode08611 globalCoverNode08612

theorem globalCoverNode08614 : (⟨(465 / 1024), (931 / 2048), (1177 / 1024), (2355 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1861 / 4096) globalCoverNode08610 globalCoverNode08613

theorem globalCoverNode08615 : (⟨(465 / 1024), (3721 / 8192), (2355 / 2048), (4711 / 4096)⟩ : Rectangle).Covered :=
  globalBox4314 globalEscape2108

theorem globalCoverNode08616 : (⟨(3721 / 8192), (1861 / 4096), (2355 / 2048), (4711 / 4096)⟩ : Rectangle).Covered :=
  globalBox4315 globalEscape2109

theorem globalCoverNode08617 : (⟨(465 / 1024), (1861 / 4096), (2355 / 2048), (4711 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (3721 / 8192) globalCoverNode08615 globalCoverNode08616

theorem globalCoverNode08618 : (⟨(465 / 1024), (3721 / 8192), (4711 / 4096), (9423 / 8192)⟩ : Rectangle).Covered :=
  globalBox4316 globalEscape2110

theorem globalCoverNode08619 : (⟨(465 / 1024), (3721 / 8192), (9423 / 8192), (589 / 512)⟩ : Rectangle).Covered :=
  globalBox4317 globalEscape2111

theorem globalCoverNode08620 : (⟨(465 / 1024), (3721 / 8192), (4711 / 4096), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (9423 / 8192) globalCoverNode08618 globalCoverNode08619

theorem globalCoverNode08621 : (⟨(3721 / 8192), (1861 / 4096), (4711 / 4096), (9423 / 8192)⟩ : Rectangle).Covered :=
  globalBox4318 globalEscape2112

theorem globalCoverNode08622 : (⟨(3721 / 8192), (1861 / 4096), (9423 / 8192), (589 / 512)⟩ : Rectangle).Covered :=
  globalBox4319 globalEscape2113

theorem globalCoverNode08623 : (⟨(3721 / 8192), (1861 / 4096), (4711 / 4096), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (9423 / 8192) globalCoverNode08621 globalCoverNode08622

theorem globalCoverNode08624 : (⟨(465 / 1024), (1861 / 4096), (4711 / 4096), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (3721 / 8192) globalCoverNode08620 globalCoverNode08623

theorem globalCoverNode08625 : (⟨(465 / 1024), (1861 / 4096), (2355 / 2048), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (4711 / 4096) globalCoverNode08617 globalCoverNode08624

theorem globalCoverNode08626 : (⟨(1861 / 4096), (3723 / 8192), (2355 / 2048), (4711 / 4096)⟩ : Rectangle).Covered :=
  globalBox4320 globalEscape2114

theorem globalCoverNode08627 : (⟨(3723 / 8192), (931 / 2048), (2355 / 2048), (4711 / 4096)⟩ : Rectangle).Covered :=
  globalBox4321 globalEscape2115

theorem globalCoverNode08628 : (⟨(1861 / 4096), (931 / 2048), (2355 / 2048), (4711 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (3723 / 8192) globalCoverNode08626 globalCoverNode08627

theorem globalCoverNode08629 : (⟨(1861 / 4096), (3723 / 8192), (4711 / 4096), (589 / 512)⟩ : Rectangle).Covered :=
  globalBox4322 globalEscape2116

theorem globalCoverNode08630 : (⟨(3723 / 8192), (931 / 2048), (4711 / 4096), (589 / 512)⟩ : Rectangle).Covered :=
  globalBox4323 globalEscape2117

theorem globalCoverNode08631 : (⟨(1861 / 4096), (931 / 2048), (4711 / 4096), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (3723 / 8192) globalCoverNode08629 globalCoverNode08630

theorem globalCoverNode08632 : (⟨(1861 / 4096), (931 / 2048), (2355 / 2048), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (4711 / 4096) globalCoverNode08628 globalCoverNode08631

theorem globalCoverNode08633 : (⟨(465 / 1024), (931 / 2048), (2355 / 2048), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1861 / 4096) globalCoverNode08625 globalCoverNode08632

theorem globalCoverNode08634 : (⟨(465 / 1024), (931 / 2048), (1177 / 1024), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (2355 / 2048) globalCoverNode08614 globalCoverNode08633

theorem globalCoverNode08635 : (⟨(931 / 2048), (1863 / 4096), (1177 / 1024), (4709 / 4096)⟩ : Rectangle).Covered :=
  globalBox4324 globalEscape2118

theorem globalCoverNode08636 : (⟨(931 / 2048), (1863 / 4096), (4709 / 4096), (2355 / 2048)⟩ : Rectangle).Covered :=
  globalBox4325 globalEscape2119

theorem globalCoverNode08637 : (⟨(931 / 2048), (1863 / 4096), (1177 / 1024), (2355 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (4709 / 4096) globalCoverNode08635 globalCoverNode08636

theorem globalCoverNode08638 : (⟨(1863 / 4096), (233 / 512), (1177 / 1024), (4709 / 4096)⟩ : Rectangle).Covered :=
  globalBox4326 globalEscape2120

theorem globalCoverNode08639 : (⟨(1863 / 4096), (233 / 512), (4709 / 4096), (2355 / 2048)⟩ : Rectangle).Covered :=
  globalBox4327 globalEscape2121

theorem globalCoverNode08640 : (⟨(1863 / 4096), (233 / 512), (1177 / 1024), (2355 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (4709 / 4096) globalCoverNode08638 globalCoverNode08639

theorem globalCoverNode08641 : (⟨(931 / 2048), (233 / 512), (1177 / 1024), (2355 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1863 / 4096) globalCoverNode08637 globalCoverNode08640

theorem globalCoverNode08642 : (⟨(931 / 2048), (1863 / 4096), (2355 / 2048), (4711 / 4096)⟩ : Rectangle).Covered :=
  globalBox4328 globalEscape2122

theorem globalCoverNode08643 : (⟨(931 / 2048), (3725 / 8192), (4711 / 4096), (589 / 512)⟩ : Rectangle).Covered :=
  globalBox4329 globalEscape2123

theorem globalCoverNode08644 : (⟨(3725 / 8192), (1863 / 4096), (4711 / 4096), (589 / 512)⟩ : Rectangle).Covered :=
  globalBox4330 globalEscape2124

theorem globalCoverNode08645 : (⟨(931 / 2048), (1863 / 4096), (4711 / 4096), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (3725 / 8192) globalCoverNode08643 globalCoverNode08644

theorem globalCoverNode08646 : (⟨(931 / 2048), (1863 / 4096), (2355 / 2048), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (4711 / 4096) globalCoverNode08642 globalCoverNode08645

theorem globalCoverNode08647 : (⟨(1863 / 4096), (233 / 512), (2355 / 2048), (4711 / 4096)⟩ : Rectangle).Covered :=
  globalBox4331 globalEscape2125

theorem globalCoverNode08648 : (⟨(1863 / 4096), (233 / 512), (4711 / 4096), (589 / 512)⟩ : Rectangle).Covered :=
  globalBox4332 globalEscape2126

theorem globalCoverNode08649 : (⟨(1863 / 4096), (233 / 512), (2355 / 2048), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (4711 / 4096) globalCoverNode08647 globalCoverNode08648

theorem globalCoverNode08650 : (⟨(931 / 2048), (233 / 512), (2355 / 2048), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1863 / 4096) globalCoverNode08646 globalCoverNode08649

theorem globalCoverNode08651 : (⟨(931 / 2048), (233 / 512), (1177 / 1024), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (2355 / 2048) globalCoverNode08641 globalCoverNode08650

theorem globalCoverNode08652 : (⟨(465 / 1024), (233 / 512), (1177 / 1024), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (931 / 2048) globalCoverNode08634 globalCoverNode08651

theorem globalCoverNode08653 : (⟨(465 / 1024), (233 / 512), (147 / 128), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1177 / 1024) globalCoverNode08607 globalCoverNode08652

theorem globalCoverNode08654 : (⟨(29 / 64), (233 / 512), (147 / 128), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (465 / 1024) globalCoverNode08600 globalCoverNode08653

theorem globalCoverNode08655 : (⟨(29 / 64), (929 / 2048), (589 / 512), (2357 / 2048)⟩ : Rectangle).Covered :=
  globalBox4333 globalNotCommon05

theorem globalCoverNode08656 : (⟨(29 / 64), (1857 / 4096), (2357 / 2048), (1179 / 1024)⟩ : Rectangle).Covered :=
  globalBox4334 globalNotCommon05

theorem globalCoverNode08657 : (⟨(1857 / 4096), (929 / 2048), (2357 / 2048), (4715 / 4096)⟩ : Rectangle).Covered :=
  globalBox4335 globalNotCommon05

theorem globalCoverNode08658 : (⟨(1857 / 4096), (929 / 2048), (4715 / 4096), (1179 / 1024)⟩ : Rectangle).Covered :=
  globalBox4336 globalRepelling2064

theorem globalCoverNode08659 : (⟨(1857 / 4096), (929 / 2048), (2357 / 2048), (1179 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (4715 / 4096) globalCoverNode08657 globalCoverNode08658

theorem globalCoverNode08660 : (⟨(29 / 64), (929 / 2048), (2357 / 2048), (1179 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1857 / 4096) globalCoverNode08656 globalCoverNode08659

theorem globalCoverNode08661 : (⟨(29 / 64), (929 / 2048), (589 / 512), (1179 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (2357 / 2048) globalCoverNode08655 globalCoverNode08660

theorem globalCoverNode08662 : (⟨(929 / 2048), (1859 / 4096), (589 / 512), (2357 / 2048)⟩ : Rectangle).Covered :=
  globalBox4337 globalNotCommon05

theorem globalCoverNode08663 : (⟨(1859 / 4096), (3719 / 8192), (589 / 512), (9425 / 8192)⟩ : Rectangle).Covered :=
  globalBox4338 globalEscape2127

theorem globalCoverNode08664 : (⟨(1859 / 4096), (3719 / 8192), (9425 / 8192), (4713 / 4096)⟩ : Rectangle).Covered :=
  globalBox4339 globalEscape2128

theorem globalCoverNode08665 : (⟨(1859 / 4096), (3719 / 8192), (589 / 512), (4713 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (9425 / 8192) globalCoverNode08663 globalCoverNode08664

theorem globalCoverNode08666 : (⟨(3719 / 8192), (465 / 1024), (589 / 512), (9425 / 8192)⟩ : Rectangle).Covered :=
  globalBox4340 globalEscape2129

theorem globalCoverNode08667 : (⟨(3719 / 8192), (465 / 1024), (9425 / 8192), (4713 / 4096)⟩ : Rectangle).Covered :=
  globalBox4341 globalEscape2130

theorem globalCoverNode08668 : (⟨(3719 / 8192), (465 / 1024), (589 / 512), (4713 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (9425 / 8192) globalCoverNode08666 globalCoverNode08667

theorem globalCoverNode08669 : (⟨(1859 / 4096), (465 / 1024), (589 / 512), (4713 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (3719 / 8192) globalCoverNode08665 globalCoverNode08668

theorem globalCoverNode08670 : (⟨(1859 / 4096), (3719 / 8192), (4713 / 4096), (9427 / 8192)⟩ : Rectangle).Covered :=
  globalBox4342 globalEscape2131

theorem globalCoverNode08671 : (⟨(1859 / 4096), (3719 / 8192), (9427 / 8192), (2357 / 2048)⟩ : Rectangle).Covered :=
  globalBox4343 globalEscape2132

theorem globalCoverNode08672 : (⟨(1859 / 4096), (3719 / 8192), (4713 / 4096), (2357 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (9427 / 8192) globalCoverNode08670 globalCoverNode08671

theorem globalCoverNode08673 : (⟨(3719 / 8192), (465 / 1024), (4713 / 4096), (9427 / 8192)⟩ : Rectangle).Covered :=
  globalBox4344 globalEscape2133

theorem globalCoverNode08674 : (⟨(3719 / 8192), (465 / 1024), (9427 / 8192), (2357 / 2048)⟩ : Rectangle).Covered :=
  globalBox4345 globalEscape2134

theorem globalCoverNode08675 : (⟨(3719 / 8192), (465 / 1024), (4713 / 4096), (2357 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (9427 / 8192) globalCoverNode08673 globalCoverNode08674

theorem globalCoverNode08676 : (⟨(1859 / 4096), (465 / 1024), (4713 / 4096), (2357 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (3719 / 8192) globalCoverNode08672 globalCoverNode08675

theorem globalCoverNode08677 : (⟨(1859 / 4096), (465 / 1024), (589 / 512), (2357 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (4713 / 4096) globalCoverNode08669 globalCoverNode08676

theorem globalCoverNode08678 : (⟨(929 / 2048), (465 / 1024), (589 / 512), (2357 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1859 / 4096) globalCoverNode08662 globalCoverNode08677

theorem globalCoverNode08679 : (⟨(929 / 2048), (1859 / 4096), (2357 / 2048), (4715 / 4096)⟩ : Rectangle).Covered :=
  globalBox4346 globalRepelling2065

theorem globalCoverNode08680 : (⟨(929 / 2048), (1859 / 4096), (4715 / 4096), (1179 / 1024)⟩ : Rectangle).Covered :=
  globalBox4347 globalRepelling2066

theorem globalCoverNode08681 : (⟨(929 / 2048), (1859 / 4096), (2357 / 2048), (1179 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (4715 / 4096) globalCoverNode08679 globalCoverNode08680

theorem globalCoverNode08682 : (⟨(1859 / 4096), (465 / 1024), (2357 / 2048), (4715 / 4096)⟩ : Rectangle).Covered :=
  globalBox4348 globalRepelling2067

theorem globalCoverNode08683 : (⟨(1859 / 4096), (465 / 1024), (4715 / 4096), (1179 / 1024)⟩ : Rectangle).Covered :=
  globalBox4349 globalRepelling2068

theorem globalCoverNode08684 : (⟨(1859 / 4096), (465 / 1024), (2357 / 2048), (1179 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (4715 / 4096) globalCoverNode08682 globalCoverNode08683

theorem globalCoverNode08685 : (⟨(929 / 2048), (465 / 1024), (2357 / 2048), (1179 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1859 / 4096) globalCoverNode08681 globalCoverNode08684

theorem globalCoverNode08686 : (⟨(929 / 2048), (465 / 1024), (589 / 512), (1179 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (2357 / 2048) globalCoverNode08678 globalCoverNode08685

theorem globalCoverNode08687 : (⟨(29 / 64), (465 / 1024), (589 / 512), (1179 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (929 / 2048) globalCoverNode08661 globalCoverNode08686

theorem globalCoverNode08688 : (⟨(29 / 64), (929 / 2048), (1179 / 1024), (2359 / 2048)⟩ : Rectangle).Covered :=
  globalBox4350 globalRepelling2069

theorem globalCoverNode08689 : (⟨(29 / 64), (929 / 2048), (2359 / 2048), (295 / 256)⟩ : Rectangle).Covered :=
  globalBox4351 globalRepelling2070

theorem globalCoverNode08690 : (⟨(29 / 64), (929 / 2048), (1179 / 1024), (295 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (2359 / 2048) globalCoverNode08688 globalCoverNode08689

theorem globalCoverNode08691 : (⟨(929 / 2048), (465 / 1024), (1179 / 1024), (2359 / 2048)⟩ : Rectangle).Covered :=
  globalBox4352 globalRepelling2071

theorem globalCoverNode08692 : (⟨(929 / 2048), (465 / 1024), (2359 / 2048), (295 / 256)⟩ : Rectangle).Covered :=
  globalBox4353 globalRepelling2072

theorem globalCoverNode08693 : (⟨(929 / 2048), (465 / 1024), (1179 / 1024), (295 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (2359 / 2048) globalCoverNode08691 globalCoverNode08692

theorem globalCoverNode08694 : (⟨(29 / 64), (465 / 1024), (1179 / 1024), (295 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (929 / 2048) globalCoverNode08690 globalCoverNode08693

theorem globalCoverNode08695 : (⟨(29 / 64), (465 / 1024), (589 / 512), (295 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1179 / 1024) globalCoverNode08687 globalCoverNode08694

theorem globalCoverNode08696 : (⟨(465 / 1024), (3721 / 8192), (589 / 512), (9425 / 8192)⟩ : Rectangle).Covered :=
  globalBox4354 globalEscape2135

theorem globalCoverNode08697 : (⟨(465 / 1024), (3721 / 8192), (9425 / 8192), (4713 / 4096)⟩ : Rectangle).Covered :=
  globalBox4355 globalEscape2136

theorem globalCoverNode08698 : (⟨(465 / 1024), (3721 / 8192), (589 / 512), (4713 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (9425 / 8192) globalCoverNode08696 globalCoverNode08697

theorem globalCoverNode08699 : (⟨(3721 / 8192), (1861 / 4096), (589 / 512), (9425 / 8192)⟩ : Rectangle).Covered :=
  globalBox4356 globalEscape2137

theorem globalCoverNode08700 : (⟨(3721 / 8192), (1861 / 4096), (9425 / 8192), (4713 / 4096)⟩ : Rectangle).Covered :=
  globalBox4357 globalEscape2138

theorem globalCoverNode08701 : (⟨(3721 / 8192), (1861 / 4096), (589 / 512), (4713 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (9425 / 8192) globalCoverNode08699 globalCoverNode08700

theorem globalCoverNode08702 : (⟨(465 / 1024), (1861 / 4096), (589 / 512), (4713 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (3721 / 8192) globalCoverNode08698 globalCoverNode08701

theorem globalCoverNode08703 : (⟨(465 / 1024), (3721 / 8192), (4713 / 4096), (9427 / 8192)⟩ : Rectangle).Covered :=
  globalBox4358 globalEscape2139

theorem globalCoverNode08704 : (⟨(465 / 1024), (3721 / 8192), (9427 / 8192), (2357 / 2048)⟩ : Rectangle).Covered :=
  globalBox4359 globalEscape2140

theorem globalCoverNode08705 : (⟨(465 / 1024), (3721 / 8192), (4713 / 4096), (2357 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (9427 / 8192) globalCoverNode08703 globalCoverNode08704

theorem globalCoverNode08706 : (⟨(3721 / 8192), (1861 / 4096), (4713 / 4096), (9427 / 8192)⟩ : Rectangle).Covered :=
  globalBox4360 globalEscape2141

theorem globalCoverNode08707 : (⟨(3721 / 8192), (1861 / 4096), (9427 / 8192), (2357 / 2048)⟩ : Rectangle).Covered :=
  globalBox4361 globalEscape2142

theorem globalCoverNode08708 : (⟨(3721 / 8192), (1861 / 4096), (4713 / 4096), (2357 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (9427 / 8192) globalCoverNode08706 globalCoverNode08707

theorem globalCoverNode08709 : (⟨(465 / 1024), (1861 / 4096), (4713 / 4096), (2357 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (3721 / 8192) globalCoverNode08705 globalCoverNode08708

theorem globalCoverNode08710 : (⟨(465 / 1024), (1861 / 4096), (589 / 512), (2357 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (4713 / 4096) globalCoverNode08702 globalCoverNode08709

theorem globalCoverNode08711 : (⟨(1861 / 4096), (3723 / 8192), (589 / 512), (9425 / 8192)⟩ : Rectangle).Covered :=
  globalBox4362 globalEscape2143

theorem globalCoverNode08712 : (⟨(1861 / 4096), (3723 / 8192), (9425 / 8192), (4713 / 4096)⟩ : Rectangle).Covered :=
  globalBox4363 globalEscape2144

end Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalParameterCover
