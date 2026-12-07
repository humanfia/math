import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_first_quadrant_high.RegionCoverGlue020

namespace Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalParameterCover

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalCoverNode10633 : (⟨(61 / 64), (31 / 32), (51 / 32), (13 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (103 / 64) globalCoverNode10631 globalCoverNode10632

theorem globalCoverNode10634 : (⟨(15 / 16), (31 / 32), (51 / 32), (13 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (61 / 64) globalCoverNode10630 globalCoverNode10633

theorem globalCoverNode10635 : (⟨(15 / 16), (31 / 32), (25 / 16), (13 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (51 / 32) globalCoverNode10615 globalCoverNode10634

theorem globalCoverNode10636 : (⟨(31 / 32), 1, (25 / 16), (51 / 32)⟩ : Rectangle).Covered :=
  globalBox5323 globalRepelling2480

theorem globalCoverNode10637 : (⟨(31 / 32), 1, (51 / 32), (13 / 8)⟩ : Rectangle).Covered :=
  globalBox5324 globalRepelling2481

theorem globalCoverNode10638 : (⟨(31 / 32), 1, (25 / 16), (13 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (51 / 32) globalCoverNode10636 globalCoverNode10637

theorem globalCoverNode10639 : (⟨(15 / 16), 1, (25 / 16), (13 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (31 / 32) globalCoverNode10635 globalCoverNode10638

theorem globalCoverNode10640 : (⟨(15 / 16), 1, (3 / 2), (13 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (25 / 16) globalCoverNode10614 globalCoverNode10639

theorem globalCoverNode10641 : (⟨(7 / 8), 1, (3 / 2), (13 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (15 / 16) globalCoverNode10607 globalCoverNode10640

theorem globalCoverNode10642 : (⟨(7 / 8), (57 / 64), (13 / 8), (105 / 64)⟩ : Rectangle).Covered :=
  globalBox5325 globalEscape2689

theorem globalCoverNode10643 : (⟨(7 / 8), (57 / 64), (105 / 64), (53 / 32)⟩ : Rectangle).Covered :=
  globalBox5326 globalEscape2690

theorem globalCoverNode10644 : (⟨(7 / 8), (57 / 64), (13 / 8), (53 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (105 / 64) globalCoverNode10642 globalCoverNode10643

theorem globalCoverNode10645 : (⟨(57 / 64), (29 / 32), (13 / 8), (105 / 64)⟩ : Rectangle).Covered :=
  globalBox5327 globalRepelling2482

theorem globalCoverNode10646 : (⟨(57 / 64), (115 / 128), (105 / 64), (53 / 32)⟩ : Rectangle).Covered :=
  globalBox5328 globalEscape2691

theorem globalCoverNode10647 : (⟨(115 / 128), (29 / 32), (105 / 64), (53 / 32)⟩ : Rectangle).Covered :=
  globalBox5329 globalEscape2692

theorem globalCoverNode10648 : (⟨(57 / 64), (29 / 32), (105 / 64), (53 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (115 / 128) globalCoverNode10646 globalCoverNode10647

theorem globalCoverNode10649 : (⟨(57 / 64), (29 / 32), (13 / 8), (53 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (105 / 64) globalCoverNode10645 globalCoverNode10648

theorem globalCoverNode10650 : (⟨(7 / 8), (29 / 32), (13 / 8), (53 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (57 / 64) globalCoverNode10644 globalCoverNode10649

theorem globalCoverNode10651 : (⟨(7 / 8), (57 / 64), (53 / 32), (27 / 16)⟩ : Rectangle).Covered :=
  globalBox5330 globalEscape2693

theorem globalCoverNode10652 : (⟨(57 / 64), (29 / 32), (53 / 32), (107 / 64)⟩ : Rectangle).Covered :=
  globalBox5331 globalEscape2694

theorem globalCoverNode10653 : (⟨(57 / 64), (29 / 32), (107 / 64), (27 / 16)⟩ : Rectangle).Covered :=
  globalBox5332 globalEscape2695

theorem globalCoverNode10654 : (⟨(57 / 64), (29 / 32), (53 / 32), (27 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (107 / 64) globalCoverNode10652 globalCoverNode10653

theorem globalCoverNode10655 : (⟨(7 / 8), (29 / 32), (53 / 32), (27 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (57 / 64) globalCoverNode10651 globalCoverNode10654

theorem globalCoverNode10656 : (⟨(7 / 8), (29 / 32), (13 / 8), (27 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (53 / 32) globalCoverNode10650 globalCoverNode10655

theorem globalCoverNode10657 : (⟨(29 / 32), (117 / 128), (13 / 8), (209 / 128)⟩ : Rectangle).Covered :=
  globalBox5333 globalEscape2696

theorem globalCoverNode10658 : (⟨(29 / 32), (117 / 128), (209 / 128), (105 / 64)⟩ : Rectangle).Covered :=
  globalBox5334 globalEscape2697

theorem globalCoverNode10659 : (⟨(29 / 32), (117 / 128), (13 / 8), (105 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (209 / 128) globalCoverNode10657 globalCoverNode10658

theorem globalCoverNode10660 : (⟨(117 / 128), (59 / 64), (13 / 8), (209 / 128)⟩ : Rectangle).Covered :=
  globalBox5335 globalRepelling2483

theorem globalCoverNode10661 : (⟨(117 / 128), (59 / 64), (209 / 128), (105 / 64)⟩ : Rectangle).Covered :=
  globalBox5336 globalEscape2698

theorem globalCoverNode10662 : (⟨(117 / 128), (59 / 64), (13 / 8), (105 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (209 / 128) globalCoverNode10660 globalCoverNode10661

theorem globalCoverNode10663 : (⟨(29 / 32), (59 / 64), (13 / 8), (105 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (117 / 128) globalCoverNode10659 globalCoverNode10662

theorem globalCoverNode10664 : (⟨(29 / 32), (117 / 128), (105 / 64), (211 / 128)⟩ : Rectangle).Covered :=
  globalBox5337 globalEscape2699

theorem globalCoverNode10665 : (⟨(29 / 32), (117 / 128), (211 / 128), (53 / 32)⟩ : Rectangle).Covered :=
  globalBox5338 globalEscape2700

theorem globalCoverNode10666 : (⟨(29 / 32), (117 / 128), (105 / 64), (53 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (211 / 128) globalCoverNode10664 globalCoverNode10665

theorem globalCoverNode10667 : (⟨(117 / 128), (59 / 64), (105 / 64), (211 / 128)⟩ : Rectangle).Covered :=
  globalBox5339 globalEscape2701

theorem globalCoverNode10668 : (⟨(117 / 128), (59 / 64), (211 / 128), (53 / 32)⟩ : Rectangle).Covered :=
  globalBox5340 globalEscape2702

theorem globalCoverNode10669 : (⟨(117 / 128), (59 / 64), (105 / 64), (53 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (211 / 128) globalCoverNode10667 globalCoverNode10668

theorem globalCoverNode10670 : (⟨(29 / 32), (59 / 64), (105 / 64), (53 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (117 / 128) globalCoverNode10666 globalCoverNode10669

theorem globalCoverNode10671 : (⟨(29 / 32), (59 / 64), (13 / 8), (53 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (105 / 64) globalCoverNode10663 globalCoverNode10670

theorem globalCoverNode10672 : (⟨(59 / 64), (237 / 256), (13 / 8), (417 / 256)⟩ : Rectangle).Covered :=
  globalBox5341 globalEscape2703

theorem globalCoverNode10673 : (⟨(59 / 64), (237 / 256), (417 / 256), (209 / 128)⟩ : Rectangle).Covered :=
  globalBox5342 globalEscape2704

theorem globalCoverNode10674 : (⟨(59 / 64), (237 / 256), (13 / 8), (209 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (417 / 256) globalCoverNode10672 globalCoverNode10673

theorem globalCoverNode10675 : (⟨(237 / 256), (119 / 128), (13 / 8), (417 / 256)⟩ : Rectangle).Covered :=
  globalBox5343 globalRepelling2484

theorem globalCoverNode10676 : (⟨(237 / 256), (475 / 512), (417 / 256), (209 / 128)⟩ : Rectangle).Covered :=
  globalBox5344 globalEscape2705

theorem globalCoverNode10677 : (⟨(475 / 512), (119 / 128), (417 / 256), (209 / 128)⟩ : Rectangle).Covered :=
  globalBox5345 globalEscape2706

theorem globalCoverNode10678 : (⟨(237 / 256), (119 / 128), (417 / 256), (209 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (475 / 512) globalCoverNode10676 globalCoverNode10677

theorem globalCoverNode10679 : (⟨(237 / 256), (119 / 128), (13 / 8), (209 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (417 / 256) globalCoverNode10675 globalCoverNode10678

theorem globalCoverNode10680 : (⟨(59 / 64), (119 / 128), (13 / 8), (209 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (237 / 256) globalCoverNode10674 globalCoverNode10679

theorem globalCoverNode10681 : (⟨(59 / 64), (237 / 256), (209 / 128), (105 / 64)⟩ : Rectangle).Covered :=
  globalBox5346 globalEscape2707

theorem globalCoverNode10682 : (⟨(237 / 256), (119 / 128), (209 / 128), (419 / 256)⟩ : Rectangle).Covered :=
  globalBox5347 globalEscape2708

theorem globalCoverNode10683 : (⟨(237 / 256), (119 / 128), (419 / 256), (105 / 64)⟩ : Rectangle).Covered :=
  globalBox5348 globalEscape2709

theorem globalCoverNode10684 : (⟨(237 / 256), (119 / 128), (209 / 128), (105 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (419 / 256) globalCoverNode10682 globalCoverNode10683

theorem globalCoverNode10685 : (⟨(59 / 64), (119 / 128), (209 / 128), (105 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (237 / 256) globalCoverNode10681 globalCoverNode10684

theorem globalCoverNode10686 : (⟨(59 / 64), (119 / 128), (13 / 8), (105 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (209 / 128) globalCoverNode10680 globalCoverNode10685

theorem globalCoverNode10687 : (⟨(119 / 128), (239 / 256), (13 / 8), (417 / 256)⟩ : Rectangle).Covered :=
  globalBox5349 globalRepelling2485

theorem globalCoverNode10688 : (⟨(119 / 128), (477 / 512), (417 / 256), (835 / 512)⟩ : Rectangle).Covered :=
  globalBox5350 globalEscape2710

theorem globalCoverNode10689 : (⟨(119 / 128), (477 / 512), (835 / 512), (209 / 128)⟩ : Rectangle).Covered :=
  globalBox5351 globalEscape2711

theorem globalCoverNode10690 : (⟨(119 / 128), (477 / 512), (417 / 256), (209 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (835 / 512) globalCoverNode10688 globalCoverNode10689

theorem globalCoverNode10691 : (⟨(477 / 512), (239 / 256), (417 / 256), (835 / 512)⟩ : Rectangle).Covered :=
  globalBox5352 globalEscape2712

theorem globalCoverNode10692 : (⟨(477 / 512), (239 / 256), (835 / 512), (209 / 128)⟩ : Rectangle).Covered :=
  globalBox5353 globalEscape2713

theorem globalCoverNode10693 : (⟨(477 / 512), (239 / 256), (417 / 256), (209 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (835 / 512) globalCoverNode10691 globalCoverNode10692

theorem globalCoverNode10694 : (⟨(119 / 128), (239 / 256), (417 / 256), (209 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (477 / 512) globalCoverNode10690 globalCoverNode10693

theorem globalCoverNode10695 : (⟨(119 / 128), (239 / 256), (13 / 8), (209 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (417 / 256) globalCoverNode10687 globalCoverNode10694

theorem globalCoverNode10696 : (⟨(239 / 256), (479 / 512), (13 / 8), (833 / 512)⟩ : Rectangle).Covered :=
  globalBox5354 globalRepelling2486

theorem globalCoverNode10697 : (⟨(239 / 256), (479 / 512), (833 / 512), (417 / 256)⟩ : Rectangle).Covered :=
  globalBox5355 globalRepelling2487

theorem globalCoverNode10698 : (⟨(239 / 256), (479 / 512), (13 / 8), (417 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (833 / 512) globalCoverNode10696 globalCoverNode10697

theorem globalCoverNode10699 : (⟨(479 / 512), (15 / 16), (13 / 8), (833 / 512)⟩ : Rectangle).Covered :=
  globalBox5356 globalRepelling2488

theorem globalCoverNode10700 : (⟨(479 / 512), (15 / 16), (833 / 512), (417 / 256)⟩ : Rectangle).Covered :=
  globalBox5357 globalRepelling2489

theorem globalCoverNode10701 : (⟨(479 / 512), (15 / 16), (13 / 8), (417 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (833 / 512) globalCoverNode10699 globalCoverNode10700

theorem globalCoverNode10702 : (⟨(239 / 256), (15 / 16), (13 / 8), (417 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (479 / 512) globalCoverNode10698 globalCoverNode10701

theorem globalCoverNode10703 : (⟨(239 / 256), (957 / 1024), (417 / 256), (835 / 512)⟩ : Rectangle).Covered :=
  globalBox5358 globalEscape2714

theorem globalCoverNode10704 : (⟨(957 / 1024), (479 / 512), (417 / 256), (835 / 512)⟩ : Rectangle).Covered :=
  globalBox5359 globalEscape2715

theorem globalCoverNode10705 : (⟨(239 / 256), (479 / 512), (417 / 256), (835 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (957 / 1024) globalCoverNode10703 globalCoverNode10704

theorem globalCoverNode10706 : (⟨(239 / 256), (479 / 512), (835 / 512), (209 / 128)⟩ : Rectangle).Covered :=
  globalBox5360 globalEscape2716

theorem globalCoverNode10707 : (⟨(239 / 256), (479 / 512), (417 / 256), (209 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (835 / 512) globalCoverNode10705 globalCoverNode10706

theorem globalCoverNode10708 : (⟨(479 / 512), (959 / 1024), (417 / 256), (1669 / 1024)⟩ : Rectangle).Covered :=
  globalBox5361 globalEscape2717

theorem globalCoverNode10709 : (⟨(479 / 512), (959 / 1024), (1669 / 1024), (835 / 512)⟩ : Rectangle).Covered :=
  globalBox5362 globalEscape2718

theorem globalCoverNode10710 : (⟨(479 / 512), (959 / 1024), (417 / 256), (835 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1669 / 1024) globalCoverNode10708 globalCoverNode10709

theorem globalCoverNode10711 : (⟨(959 / 1024), (15 / 16), (417 / 256), (1669 / 1024)⟩ : Rectangle).Covered :=
  globalBox5363 globalRepelling2490

theorem globalCoverNode10712 : (⟨(959 / 1024), (15 / 16), (1669 / 1024), (835 / 512)⟩ : Rectangle).Covered :=
  globalBox5364 globalEscape2719

theorem globalCoverNode10713 : (⟨(959 / 1024), (15 / 16), (417 / 256), (835 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1669 / 1024) globalCoverNode10711 globalCoverNode10712

theorem globalCoverNode10714 : (⟨(479 / 512), (15 / 16), (417 / 256), (835 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (959 / 1024) globalCoverNode10710 globalCoverNode10713

theorem globalCoverNode10715 : (⟨(479 / 512), (959 / 1024), (835 / 512), (209 / 128)⟩ : Rectangle).Covered :=
  globalBox5365 globalEscape2720

theorem globalCoverNode10716 : (⟨(959 / 1024), (15 / 16), (835 / 512), (1671 / 1024)⟩ : Rectangle).Covered :=
  globalBox5366 globalEscape2721

theorem globalCoverNode10717 : (⟨(959 / 1024), (15 / 16), (1671 / 1024), (209 / 128)⟩ : Rectangle).Covered :=
  globalBox5367 globalEscape2722

theorem globalCoverNode10718 : (⟨(959 / 1024), (15 / 16), (835 / 512), (209 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1671 / 1024) globalCoverNode10716 globalCoverNode10717

theorem globalCoverNode10719 : (⟨(479 / 512), (15 / 16), (835 / 512), (209 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (959 / 1024) globalCoverNode10715 globalCoverNode10718

theorem globalCoverNode10720 : (⟨(479 / 512), (15 / 16), (417 / 256), (209 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (835 / 512) globalCoverNode10714 globalCoverNode10719

theorem globalCoverNode10721 : (⟨(239 / 256), (15 / 16), (417 / 256), (209 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (479 / 512) globalCoverNode10707 globalCoverNode10720

theorem globalCoverNode10722 : (⟨(239 / 256), (15 / 16), (13 / 8), (209 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (417 / 256) globalCoverNode10702 globalCoverNode10721

theorem globalCoverNode10723 : (⟨(119 / 128), (15 / 16), (13 / 8), (209 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (239 / 256) globalCoverNode10695 globalCoverNode10722

theorem globalCoverNode10724 : (⟨(119 / 128), (477 / 512), (209 / 128), (419 / 256)⟩ : Rectangle).Covered :=
  globalBox5368 globalEscape2723

theorem globalCoverNode10725 : (⟨(477 / 512), (239 / 256), (209 / 128), (837 / 512)⟩ : Rectangle).Covered :=
  globalBox5369 globalEscape2724

theorem globalCoverNode10726 : (⟨(477 / 512), (239 / 256), (837 / 512), (419 / 256)⟩ : Rectangle).Covered :=
  globalBox5370 globalEscape2725

theorem globalCoverNode10727 : (⟨(477 / 512), (239 / 256), (209 / 128), (419 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (837 / 512) globalCoverNode10725 globalCoverNode10726

theorem globalCoverNode10728 : (⟨(119 / 128), (239 / 256), (209 / 128), (419 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (477 / 512) globalCoverNode10724 globalCoverNode10727

theorem globalCoverNode10729 : (⟨(119 / 128), (477 / 512), (419 / 256), (105 / 64)⟩ : Rectangle).Covered :=
  globalBox5371 globalEscape2726

theorem globalCoverNode10730 : (⟨(477 / 512), (239 / 256), (419 / 256), (105 / 64)⟩ : Rectangle).Covered :=
  globalBox5372 globalEscape2727

theorem globalCoverNode10731 : (⟨(119 / 128), (239 / 256), (419 / 256), (105 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (477 / 512) globalCoverNode10729 globalCoverNode10730

theorem globalCoverNode10732 : (⟨(119 / 128), (239 / 256), (209 / 128), (105 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (419 / 256) globalCoverNode10728 globalCoverNode10731

theorem globalCoverNode10733 : (⟨(239 / 256), (479 / 512), (209 / 128), (837 / 512)⟩ : Rectangle).Covered :=
  globalBox5373 globalEscape2728

theorem globalCoverNode10734 : (⟨(239 / 256), (479 / 512), (837 / 512), (419 / 256)⟩ : Rectangle).Covered :=
  globalBox5374 globalEscape2729

theorem globalCoverNode10735 : (⟨(239 / 256), (479 / 512), (209 / 128), (419 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (837 / 512) globalCoverNode10733 globalCoverNode10734

theorem globalCoverNode10736 : (⟨(479 / 512), (15 / 16), (209 / 128), (837 / 512)⟩ : Rectangle).Covered :=
  globalBox5375 globalEscape2730

theorem globalCoverNode10737 : (⟨(479 / 512), (15 / 16), (837 / 512), (419 / 256)⟩ : Rectangle).Covered :=
  globalBox5376 globalEscape2731

theorem globalCoverNode10738 : (⟨(479 / 512), (15 / 16), (209 / 128), (419 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (837 / 512) globalCoverNode10736 globalCoverNode10737

theorem globalCoverNode10739 : (⟨(239 / 256), (15 / 16), (209 / 128), (419 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (479 / 512) globalCoverNode10735 globalCoverNode10738

theorem globalCoverNode10740 : (⟨(239 / 256), (479 / 512), (419 / 256), (839 / 512)⟩ : Rectangle).Covered :=
  globalBox5377 globalEscape2732

theorem globalCoverNode10741 : (⟨(239 / 256), (479 / 512), (839 / 512), (105 / 64)⟩ : Rectangle).Covered :=
  globalBox5378 globalEscape2733

theorem globalCoverNode10742 : (⟨(239 / 256), (479 / 512), (419 / 256), (105 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (839 / 512) globalCoverNode10740 globalCoverNode10741

theorem globalCoverNode10743 : (⟨(479 / 512), (15 / 16), (419 / 256), (839 / 512)⟩ : Rectangle).Covered :=
  globalBox5379 globalEscape2734

theorem globalCoverNode10744 : (⟨(479 / 512), (15 / 16), (839 / 512), (105 / 64)⟩ : Rectangle).Covered :=
  globalBox5380 globalEscape2735

theorem globalCoverNode10745 : (⟨(479 / 512), (15 / 16), (419 / 256), (105 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (839 / 512) globalCoverNode10743 globalCoverNode10744

theorem globalCoverNode10746 : (⟨(239 / 256), (15 / 16), (419 / 256), (105 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (479 / 512) globalCoverNode10742 globalCoverNode10745

theorem globalCoverNode10747 : (⟨(239 / 256), (15 / 16), (209 / 128), (105 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (419 / 256) globalCoverNode10739 globalCoverNode10746

theorem globalCoverNode10748 : (⟨(119 / 128), (15 / 16), (209 / 128), (105 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (239 / 256) globalCoverNode10732 globalCoverNode10747

theorem globalCoverNode10749 : (⟨(119 / 128), (15 / 16), (13 / 8), (105 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (209 / 128) globalCoverNode10723 globalCoverNode10748

theorem globalCoverNode10750 : (⟨(59 / 64), (15 / 16), (13 / 8), (105 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (119 / 128) globalCoverNode10686 globalCoverNode10749

theorem globalCoverNode10751 : (⟨(59 / 64), (237 / 256), (105 / 64), (211 / 128)⟩ : Rectangle).Covered :=
  globalBox5381 globalEscape2736

theorem globalCoverNode10752 : (⟨(237 / 256), (119 / 128), (105 / 64), (421 / 256)⟩ : Rectangle).Covered :=
  globalBox5382 globalEscape2737

theorem globalCoverNode10753 : (⟨(237 / 256), (119 / 128), (421 / 256), (211 / 128)⟩ : Rectangle).Covered :=
  globalBox5383 globalEscape2738

theorem globalCoverNode10754 : (⟨(237 / 256), (119 / 128), (105 / 64), (211 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (421 / 256) globalCoverNode10752 globalCoverNode10753

theorem globalCoverNode10755 : (⟨(59 / 64), (119 / 128), (105 / 64), (211 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (237 / 256) globalCoverNode10751 globalCoverNode10754

theorem globalCoverNode10756 : (⟨(59 / 64), (119 / 128), (211 / 128), (53 / 32)⟩ : Rectangle).Covered :=
  globalBox5384 globalEscape2739

theorem globalCoverNode10757 : (⟨(59 / 64), (119 / 128), (105 / 64), (53 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (211 / 128) globalCoverNode10755 globalCoverNode10756

theorem globalCoverNode10758 : (⟨(119 / 128), (239 / 256), (105 / 64), (421 / 256)⟩ : Rectangle).Covered :=
  globalBox5385 globalEscape2740

theorem globalCoverNode10759 : (⟨(119 / 128), (239 / 256), (421 / 256), (211 / 128)⟩ : Rectangle).Covered :=
  globalBox5386 globalEscape2741

theorem globalCoverNode10760 : (⟨(119 / 128), (239 / 256), (105 / 64), (211 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (421 / 256) globalCoverNode10758 globalCoverNode10759

end Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalParameterCover
