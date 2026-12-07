import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalBoxBatch022
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalCoverGlue019
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalCoverGlue020
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalCoverGlue021
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalEscapeBatch011
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalRepellingBatch0160
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalRepellingBatch0161
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalRepellingBatch0162
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalRepellingBatch0163
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalRepellingBatch0164
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalRepellingBatch0165
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalRepellingBatch0166
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalRepellingBatch0167
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalRepellingBatch0168

open Submission.Obl.attachment_periodic_access_height

namespace Submission.Obl.characteristic_ray_cover_lower_half.GlobalParameterCover

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalCoverNode05632 : (⟨(123 / 128), (31 / 32), (-107 / 64), (-213 / 128)⟩ : Rectangle).Covered :=
  globalBox2821 globalRepelling1281

theorem globalCoverNode05633 : (⟨(123 / 128), (31 / 32), (-213 / 128), (-53 / 32)⟩ : Rectangle).Covered :=
  globalBox2822 globalRepelling1282

theorem globalCoverNode05634 : (⟨(123 / 128), (31 / 32), (-107 / 64), (-53 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-213 / 128) globalCoverNode05632 globalCoverNode05633

theorem globalCoverNode05635 : (⟨(61 / 64), (31 / 32), (-107 / 64), (-53 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (123 / 128) globalCoverNode05631 globalCoverNode05634

theorem globalCoverNode05636 : (⟨(61 / 64), (31 / 32), (-27 / 16), (-53 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-107 / 64) globalCoverNode05628 globalCoverNode05635

theorem globalCoverNode05637 : (⟨(15 / 16), (31 / 32), (-27 / 16), (-53 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (61 / 64) globalCoverNode05333 globalCoverNode05636

theorem globalCoverNode05638 : (⟨(15 / 16), (61 / 64), (-53 / 32), (-105 / 64)⟩ : Rectangle).Covered :=
  globalBox2823 globalRepelling1283

theorem globalCoverNode05639 : (⟨(15 / 16), (61 / 64), (-105 / 64), (-13 / 8)⟩ : Rectangle).Covered :=
  globalBox2824 globalRepelling1284

theorem globalCoverNode05640 : (⟨(15 / 16), (61 / 64), (-53 / 32), (-13 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-105 / 64) globalCoverNode05638 globalCoverNode05639

theorem globalCoverNode05641 : (⟨(61 / 64), (31 / 32), (-53 / 32), (-105 / 64)⟩ : Rectangle).Covered :=
  globalBox2825 globalRepelling1285

theorem globalCoverNode05642 : (⟨(61 / 64), (31 / 32), (-105 / 64), (-13 / 8)⟩ : Rectangle).Covered :=
  globalBox2826 globalRepelling1286

theorem globalCoverNode05643 : (⟨(61 / 64), (31 / 32), (-53 / 32), (-13 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-105 / 64) globalCoverNode05641 globalCoverNode05642

theorem globalCoverNode05644 : (⟨(15 / 16), (31 / 32), (-53 / 32), (-13 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (61 / 64) globalCoverNode05640 globalCoverNode05643

theorem globalCoverNode05645 : (⟨(15 / 16), (31 / 32), (-27 / 16), (-13 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-53 / 32) globalCoverNode05637 globalCoverNode05644

theorem globalCoverNode05646 : (⟨(31 / 32), (497 / 512), (-27 / 16), (-863 / 512)⟩ : Rectangle).Covered :=
  globalBox2827 globalRepelling1287

theorem globalCoverNode05647 : (⟨(31 / 32), (497 / 512), (-863 / 512), (-431 / 256)⟩ : Rectangle).Covered :=
  globalBox2828 globalRepelling1288

theorem globalCoverNode05648 : (⟨(31 / 32), (497 / 512), (-27 / 16), (-431 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-863 / 512) globalCoverNode05646 globalCoverNode05647

theorem globalCoverNode05649 : (⟨(497 / 512), (249 / 256), (-27 / 16), (-863 / 512)⟩ : Rectangle).Covered :=
  globalBox2829 globalRepelling1289

theorem globalCoverNode05650 : (⟨(497 / 512), (249 / 256), (-863 / 512), (-431 / 256)⟩ : Rectangle).Covered :=
  globalBox2830 globalRepelling1290

theorem globalCoverNode05651 : (⟨(497 / 512), (249 / 256), (-27 / 16), (-431 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-863 / 512) globalCoverNode05649 globalCoverNode05650

theorem globalCoverNode05652 : (⟨(31 / 32), (249 / 256), (-27 / 16), (-431 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (497 / 512) globalCoverNode05648 globalCoverNode05651

theorem globalCoverNode05653 : (⟨(31 / 32), (249 / 256), (-431 / 256), (-215 / 128)⟩ : Rectangle).Covered :=
  globalBox2831 globalRepelling1291

theorem globalCoverNode05654 : (⟨(31 / 32), (249 / 256), (-27 / 16), (-215 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-431 / 256) globalCoverNode05652 globalCoverNode05653

theorem globalCoverNode05655 : (⟨(249 / 256), (125 / 128), (-27 / 16), (-431 / 256)⟩ : Rectangle).Covered :=
  globalBox2832 globalRepelling1292

theorem globalCoverNode05656 : (⟨(249 / 256), (125 / 128), (-431 / 256), (-215 / 128)⟩ : Rectangle).Covered :=
  globalBox2833 globalRepelling1293

theorem globalCoverNode05657 : (⟨(249 / 256), (125 / 128), (-27 / 16), (-215 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-431 / 256) globalCoverNode05655 globalCoverNode05656

theorem globalCoverNode05658 : (⟨(31 / 32), (125 / 128), (-27 / 16), (-215 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (249 / 256) globalCoverNode05654 globalCoverNode05657

theorem globalCoverNode05659 : (⟨(31 / 32), (125 / 128), (-215 / 128), (-107 / 64)⟩ : Rectangle).Covered :=
  globalBox2834 globalRepelling1294

theorem globalCoverNode05660 : (⟨(31 / 32), (125 / 128), (-27 / 16), (-107 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-215 / 128) globalCoverNode05658 globalCoverNode05659

theorem globalCoverNode05661 : (⟨(125 / 128), (63 / 64), (-27 / 16), (-215 / 128)⟩ : Rectangle).Covered :=
  globalBox2835 globalRepelling1295

theorem globalCoverNode05662 : (⟨(125 / 128), (63 / 64), (-215 / 128), (-107 / 64)⟩ : Rectangle).Covered :=
  globalBox2836 globalRepelling1296

theorem globalCoverNode05663 : (⟨(125 / 128), (63 / 64), (-27 / 16), (-107 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-215 / 128) globalCoverNode05661 globalCoverNode05662

theorem globalCoverNode05664 : (⟨(31 / 32), (63 / 64), (-27 / 16), (-107 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (125 / 128) globalCoverNode05660 globalCoverNode05663

theorem globalCoverNode05665 : (⟨(31 / 32), (63 / 64), (-107 / 64), (-53 / 32)⟩ : Rectangle).Covered :=
  globalBox2837 globalRepelling1297

theorem globalCoverNode05666 : (⟨(31 / 32), (63 / 64), (-27 / 16), (-53 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-107 / 64) globalCoverNode05664 globalCoverNode05665

theorem globalCoverNode05667 : (⟨(63 / 64), 1, (-27 / 16), (-107 / 64)⟩ : Rectangle).Covered :=
  globalBox2838 globalRepelling1298

theorem globalCoverNode05668 : (⟨(63 / 64), 1, (-107 / 64), (-53 / 32)⟩ : Rectangle).Covered :=
  globalBox2839 globalRepelling1299

theorem globalCoverNode05669 : (⟨(63 / 64), 1, (-27 / 16), (-53 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-107 / 64) globalCoverNode05667 globalCoverNode05668

theorem globalCoverNode05670 : (⟨(31 / 32), 1, (-27 / 16), (-53 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (63 / 64) globalCoverNode05666 globalCoverNode05669

theorem globalCoverNode05671 : (⟨(31 / 32), 1, (-53 / 32), (-13 / 8)⟩ : Rectangle).Covered :=
  globalBox2840 globalRepelling1300

theorem globalCoverNode05672 : (⟨(31 / 32), 1, (-27 / 16), (-13 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-53 / 32) globalCoverNode05670 globalCoverNode05671

theorem globalCoverNode05673 : (⟨(15 / 16), 1, (-27 / 16), (-13 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (31 / 32) globalCoverNode05645 globalCoverNode05672

theorem globalCoverNode05674 : (⟨(15 / 16), 1, (-7 / 4), (-13 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-27 / 16) globalCoverNode05324 globalCoverNode05673

theorem globalCoverNode05675 : (⟨(7 / 8), 1, (-7 / 4), (-13 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (15 / 16) globalCoverNode04981 globalCoverNode05674

theorem globalCoverNode05676 : (⟨(7 / 8), (15 / 16), (-13 / 8), (-25 / 16)⟩ : Rectangle).Covered :=
  globalBox2841 globalRepelling1301

theorem globalCoverNode05677 : (⟨(7 / 8), (15 / 16), (-25 / 16), (-3 / 2)⟩ : Rectangle).Covered :=
  globalBox2842 globalRepelling1302

theorem globalCoverNode05678 : (⟨(7 / 8), (15 / 16), (-13 / 8), (-3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-25 / 16) globalCoverNode05676 globalCoverNode05677

theorem globalCoverNode05679 : (⟨(15 / 16), 1, (-13 / 8), (-25 / 16)⟩ : Rectangle).Covered :=
  globalBox2843 globalRepelling1303

theorem globalCoverNode05680 : (⟨(15 / 16), 1, (-25 / 16), (-3 / 2)⟩ : Rectangle).Covered :=
  globalBox2844 globalRepelling1304

theorem globalCoverNode05681 : (⟨(15 / 16), 1, (-13 / 8), (-3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-25 / 16) globalCoverNode05679 globalCoverNode05680

theorem globalCoverNode05682 : (⟨(7 / 8), 1, (-13 / 8), (-3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (15 / 16) globalCoverNode05678 globalCoverNode05681

theorem globalCoverNode05683 : (⟨(7 / 8), 1, (-7 / 4), (-3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-13 / 8) globalCoverNode05675 globalCoverNode05682

theorem globalCoverNode05684 : (⟨(3 / 4), 1, (-7 / 4), (-3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (7 / 8) globalCoverNode04952 globalCoverNode05683

theorem globalCoverNode05685 : (⟨(3 / 4), 1, -2, (-3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-7 / 4) globalCoverNode04949 globalCoverNode05684

theorem globalCoverNode05686 : (⟨(1 / 2), 1, -2, (-3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (3 / 4) globalCoverNode04928 globalCoverNode05685

theorem globalCoverNode05687 : (⟨(1 / 2), (3 / 4), (-3 / 2), (-5 / 4)⟩ : Rectangle).Covered :=
  globalBox2845 globalRepelling1305

theorem globalCoverNode05688 : (⟨(1 / 2), (3 / 4), (-5 / 4), -1⟩ : Rectangle).Covered :=
  globalBox2846 globalRepelling1306

theorem globalCoverNode05689 : (⟨(1 / 2), (3 / 4), (-3 / 2), -1⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-5 / 4) globalCoverNode05687 globalCoverNode05688

theorem globalCoverNode05690 : (⟨(3 / 4), (7 / 8), (-3 / 2), (-11 / 8)⟩ : Rectangle).Covered :=
  globalBox2847 globalRepelling1307

theorem globalCoverNode05691 : (⟨(3 / 4), (7 / 8), (-11 / 8), (-5 / 4)⟩ : Rectangle).Covered :=
  globalBox2848 globalRepelling1308

theorem globalCoverNode05692 : (⟨(3 / 4), (7 / 8), (-3 / 2), (-5 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-11 / 8) globalCoverNode05690 globalCoverNode05691

theorem globalCoverNode05693 : (⟨(7 / 8), 1, (-3 / 2), (-11 / 8)⟩ : Rectangle).Covered :=
  globalBox2849 globalRepelling1309

theorem globalCoverNode05694 : (⟨(7 / 8), 1, (-11 / 8), (-5 / 4)⟩ : Rectangle).Covered :=
  globalBox2850 globalRepelling1310

theorem globalCoverNode05695 : (⟨(7 / 8), 1, (-3 / 2), (-5 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-11 / 8) globalCoverNode05693 globalCoverNode05694

theorem globalCoverNode05696 : (⟨(3 / 4), 1, (-3 / 2), (-5 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (7 / 8) globalCoverNode05692 globalCoverNode05695

theorem globalCoverNode05697 : (⟨(3 / 4), 1, (-5 / 4), -1⟩ : Rectangle).Covered :=
  globalBox2851 globalRepelling1311

theorem globalCoverNode05698 : (⟨(3 / 4), 1, (-3 / 2), -1⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-5 / 4) globalCoverNode05696 globalCoverNode05697

theorem globalCoverNode05699 : (⟨(1 / 2), 1, (-3 / 2), -1⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (3 / 4) globalCoverNode05689 globalCoverNode05698

theorem globalCoverNode05700 : (⟨(1 / 2), 1, -2, -1⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-3 / 2) globalCoverNode05686 globalCoverNode05699

theorem globalCoverNode05701 : (⟨0, 1, -2, -1⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1 / 2) globalCoverNode04925 globalCoverNode05700

theorem globalCoverNode05702 : (⟨0, (1 / 4), -1, (-3 / 4)⟩ : Rectangle).Covered :=
  globalBox2852 globalRepelling1312

theorem globalCoverNode05703 : (⟨0, (1 / 4), (-3 / 4), (-1 / 2)⟩ : Rectangle).Covered :=
  globalBox2853 globalRepelling1313

theorem globalCoverNode05704 : (⟨0, (1 / 4), -1, (-1 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-3 / 4) globalCoverNode05702 globalCoverNode05703

theorem globalCoverNode05705 : (⟨(1 / 4), (1 / 2), -1, (-3 / 4)⟩ : Rectangle).Covered :=
  globalBox2854 globalRepelling1314

theorem globalCoverNode05706 : (⟨(1 / 4), (1 / 2), (-3 / 4), (-1 / 2)⟩ : Rectangle).Covered :=
  globalBox2855 globalRepelling1315

theorem globalCoverNode05707 : (⟨(1 / 4), (1 / 2), -1, (-1 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-3 / 4) globalCoverNode05705 globalCoverNode05706

theorem globalCoverNode05708 : (⟨0, (1 / 2), -1, (-1 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1 / 4) globalCoverNode05704 globalCoverNode05707

theorem globalCoverNode05709 : (⟨0, (1 / 4), (-1 / 2), (-1 / 4)⟩ : Rectangle).Covered :=
  globalBox2856 globalRepelling1316

theorem globalCoverNode05710 : (⟨0, (1 / 4), (-1 / 4), 0⟩ : Rectangle).Covered :=
  globalBox2857 globalRepelling1317

theorem globalCoverNode05711 : (⟨0, (1 / 4), (-1 / 2), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 4) globalCoverNode05709 globalCoverNode05710

theorem globalCoverNode05712 : (⟨(1 / 4), (1 / 2), (-1 / 2), (-1 / 4)⟩ : Rectangle).Covered :=
  globalBox2858 globalRepelling1318

theorem globalCoverNode05713 : (⟨(1 / 4), (1 / 2), (-1 / 4), 0⟩ : Rectangle).Covered :=
  globalBox2859 globalRepelling1319

theorem globalCoverNode05714 : (⟨(1 / 4), (1 / 2), (-1 / 2), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 4) globalCoverNode05712 globalCoverNode05713

theorem globalCoverNode05715 : (⟨0, (1 / 2), (-1 / 2), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1 / 4) globalCoverNode05711 globalCoverNode05714

theorem globalCoverNode05716 : (⟨0, (1 / 2), -1, 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 2) globalCoverNode05708 globalCoverNode05715

theorem globalCoverNode05717 : (⟨(1 / 2), (3 / 4), -1, (-3 / 4)⟩ : Rectangle).Covered :=
  globalBox2860 globalRepelling1320

theorem globalCoverNode05718 : (⟨(1 / 2), (3 / 4), (-3 / 4), (-1 / 2)⟩ : Rectangle).Covered :=
  globalBox2861 globalRepelling1321

theorem globalCoverNode05719 : (⟨(1 / 2), (3 / 4), -1, (-1 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-3 / 4) globalCoverNode05717 globalCoverNode05718

theorem globalCoverNode05720 : (⟨(3 / 4), 1, -1, (-3 / 4)⟩ : Rectangle).Covered :=
  globalBox2862 globalRepelling1322

theorem globalCoverNode05721 : (⟨(3 / 4), 1, (-3 / 4), (-1 / 2)⟩ : Rectangle).Covered :=
  globalBox2863 globalRepelling1323

theorem globalCoverNode05722 : (⟨(3 / 4), 1, -1, (-1 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-3 / 4) globalCoverNode05720 globalCoverNode05721

theorem globalCoverNode05723 : (⟨(1 / 2), 1, -1, (-1 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (3 / 4) globalCoverNode05719 globalCoverNode05722

theorem globalCoverNode05724 : (⟨(1 / 2), (3 / 4), (-1 / 2), (-1 / 4)⟩ : Rectangle).Covered :=
  globalBox2864 globalRepelling1324

theorem globalCoverNode05725 : (⟨(1 / 2), (3 / 4), (-1 / 4), 0⟩ : Rectangle).Covered :=
  globalBox2865 globalRepelling1325

theorem globalCoverNode05726 : (⟨(1 / 2), (3 / 4), (-1 / 2), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 4) globalCoverNode05724 globalCoverNode05725

theorem globalCoverNode05727 : (⟨(3 / 4), 1, (-1 / 2), (-1 / 4)⟩ : Rectangle).Covered :=
  globalBox2866 globalRepelling1326

theorem globalCoverNode05728 : (⟨(3 / 4), 1, (-1 / 4), 0⟩ : Rectangle).Covered :=
  globalBox2867 globalRepelling1327

theorem globalCoverNode05729 : (⟨(3 / 4), 1, (-1 / 2), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 4) globalCoverNode05727 globalCoverNode05728

theorem globalCoverNode05730 : (⟨(1 / 2), 1, (-1 / 2), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (3 / 4) globalCoverNode05726 globalCoverNode05729

theorem globalCoverNode05731 : (⟨(1 / 2), 1, -1, 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 2) globalCoverNode05723 globalCoverNode05730

theorem globalCoverNode05732 : (⟨0, 1, -1, 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1 / 2) globalCoverNode05716 globalCoverNode05731

theorem globalCoverNode05733 : (⟨0, 1, -2, 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1) globalCoverNode05701 globalCoverNode05732

theorem globalCoverNode05734 : (⟨1, (5 / 4), -2, (-7 / 4)⟩ : Rectangle).Covered :=
  globalBox2868

theorem globalCoverNode05735 : (⟨1, (65 / 64), (-7 / 4), (-111 / 64)⟩ : Rectangle).Covered :=
  globalBox2869

theorem globalCoverNode05736 : (⟨1, (513 / 512), (-111 / 64), (-887 / 512)⟩ : Rectangle).Covered :=
  globalBox2870

theorem globalCoverNode05737 : (⟨1, (1025 / 1024), (-887 / 512), (-1773 / 1024)⟩ : Rectangle).Covered :=
  globalBox2871 globalRepelling1328

theorem globalCoverNode05738 : (⟨1, (1025 / 1024), (-1773 / 1024), (-443 / 256)⟩ : Rectangle).Covered :=
  globalBox2872 globalRepelling1329

theorem globalCoverNode05739 : (⟨1, (1025 / 1024), (-887 / 512), (-443 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1773 / 1024) globalCoverNode05737 globalCoverNode05738

theorem globalCoverNode05740 : (⟨(1025 / 1024), (513 / 512), (-887 / 512), (-1773 / 1024)⟩ : Rectangle).Covered :=
  globalBox2873 globalRepelling1330

theorem globalCoverNode05741 : (⟨(1025 / 1024), (513 / 512), (-1773 / 1024), (-443 / 256)⟩ : Rectangle).Covered :=
  globalBox2874 globalRepelling1331

theorem globalCoverNode05742 : (⟨(1025 / 1024), (513 / 512), (-887 / 512), (-443 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1773 / 1024) globalCoverNode05740 globalCoverNode05741

theorem globalCoverNode05743 : (⟨1, (513 / 512), (-887 / 512), (-443 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1025 / 1024) globalCoverNode05739 globalCoverNode05742

theorem globalCoverNode05744 : (⟨1, (513 / 512), (-111 / 64), (-443 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-887 / 512) globalCoverNode05736 globalCoverNode05743

theorem globalCoverNode05745 : (⟨(513 / 512), (257 / 256), (-111 / 64), (-887 / 512)⟩ : Rectangle).Covered :=
  globalBox2875

theorem globalCoverNode05746 : (⟨(513 / 512), (1027 / 1024), (-887 / 512), (-1773 / 1024)⟩ : Rectangle).Covered :=
  globalBox2876

theorem globalCoverNode05747 : (⟨(513 / 512), (1027 / 1024), (-1773 / 1024), (-443 / 256)⟩ : Rectangle).Covered :=
  globalBox2877 globalEscape1445

theorem globalCoverNode05748 : (⟨(513 / 512), (1027 / 1024), (-887 / 512), (-443 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1773 / 1024) globalCoverNode05746 globalCoverNode05747

theorem globalCoverNode05749 : (⟨(1027 / 1024), (257 / 256), (-887 / 512), (-443 / 256)⟩ : Rectangle).Covered :=
  globalBox2878

theorem globalCoverNode05750 : (⟨(513 / 512), (257 / 256), (-887 / 512), (-443 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1027 / 1024) globalCoverNode05748 globalCoverNode05749

theorem globalCoverNode05751 : (⟨(513 / 512), (257 / 256), (-111 / 64), (-443 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-887 / 512) globalCoverNode05745 globalCoverNode05750

theorem globalCoverNode05752 : (⟨1, (257 / 256), (-111 / 64), (-443 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (513 / 512) globalCoverNode05744 globalCoverNode05751

theorem globalCoverNode05753 : (⟨1, (2049 / 2048), (-443 / 256), (-3543 / 2048)⟩ : Rectangle).Covered :=
  globalBox2879 globalRepelling1332

theorem globalCoverNode05754 : (⟨1, (2049 / 2048), (-3543 / 2048), (-1771 / 1024)⟩ : Rectangle).Covered :=
  globalBox2880 globalEscape1446

theorem globalCoverNode05755 : (⟨1, (2049 / 2048), (-443 / 256), (-1771 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-3543 / 2048) globalCoverNode05753 globalCoverNode05754

theorem globalCoverNode05756 : (⟨(2049 / 2048), (1025 / 1024), (-443 / 256), (-1771 / 1024)⟩ : Rectangle).Covered :=
  globalBox2881 globalEscape1447

theorem globalCoverNode05757 : (⟨1, (1025 / 1024), (-443 / 256), (-1771 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (2049 / 2048) globalCoverNode05755 globalCoverNode05756

theorem globalCoverNode05758 : (⟨1, (2049 / 2048), (-1771 / 1024), (-885 / 512)⟩ : Rectangle).Covered :=
  globalBox2882 globalEscape1448

theorem globalCoverNode05759 : (⟨(2049 / 2048), (1025 / 1024), (-1771 / 1024), (-885 / 512)⟩ : Rectangle).Covered :=
  globalBox2883 globalEscape1449

theorem globalCoverNode05760 : (⟨1, (1025 / 1024), (-1771 / 1024), (-885 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (2049 / 2048) globalCoverNode05758 globalCoverNode05759

theorem globalCoverNode05761 : (⟨1, (1025 / 1024), (-443 / 256), (-885 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1771 / 1024) globalCoverNode05757 globalCoverNode05760

theorem globalCoverNode05762 : (⟨(1025 / 1024), (513 / 512), (-443 / 256), (-1771 / 1024)⟩ : Rectangle).Covered :=
  globalBox2884 globalEscape1450

theorem globalCoverNode05763 : (⟨(1025 / 1024), (513 / 512), (-1771 / 1024), (-885 / 512)⟩ : Rectangle).Covered :=
  globalBox2885 globalEscape1451

theorem globalCoverNode05764 : (⟨(1025 / 1024), (513 / 512), (-443 / 256), (-885 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1771 / 1024) globalCoverNode05762 globalCoverNode05763

theorem globalCoverNode05765 : (⟨1, (513 / 512), (-443 / 256), (-885 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1025 / 1024) globalCoverNode05761 globalCoverNode05764

theorem globalCoverNode05766 : (⟨1, (1025 / 1024), (-885 / 512), (-1769 / 1024)⟩ : Rectangle).Covered :=
  globalBox2886 globalEscape1452

theorem globalCoverNode05767 : (⟨1, (1025 / 1024), (-1769 / 1024), (-221 / 128)⟩ : Rectangle).Covered :=
  globalBox2887 globalEscape1453

theorem globalCoverNode05768 : (⟨1, (1025 / 1024), (-885 / 512), (-221 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1769 / 1024) globalCoverNode05766 globalCoverNode05767

theorem globalCoverNode05769 : (⟨(1025 / 1024), (513 / 512), (-885 / 512), (-1769 / 1024)⟩ : Rectangle).Covered :=
  globalBox2888 globalEscape1454

theorem globalCoverNode05770 : (⟨(1025 / 1024), (513 / 512), (-1769 / 1024), (-221 / 128)⟩ : Rectangle).Covered :=
  globalBox2889 globalEscape1455

theorem globalCoverNode05771 : (⟨(1025 / 1024), (513 / 512), (-885 / 512), (-221 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1769 / 1024) globalCoverNode05769 globalCoverNode05770

theorem globalCoverNode05772 : (⟨1, (513 / 512), (-885 / 512), (-221 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1025 / 1024) globalCoverNode05768 globalCoverNode05771

theorem globalCoverNode05773 : (⟨1, (513 / 512), (-443 / 256), (-221 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-885 / 512) globalCoverNode05765 globalCoverNode05772

theorem globalCoverNode05774 : (⟨(513 / 512), (1027 / 1024), (-443 / 256), (-1771 / 1024)⟩ : Rectangle).Covered :=
  globalBox2890 globalEscape1456

theorem globalCoverNode05775 : (⟨(513 / 512), (1027 / 1024), (-1771 / 1024), (-885 / 512)⟩ : Rectangle).Covered :=
  globalBox2891 globalEscape1457

theorem globalCoverNode05776 : (⟨(513 / 512), (1027 / 1024), (-443 / 256), (-885 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1771 / 1024) globalCoverNode05774 globalCoverNode05775

theorem globalCoverNode05777 : (⟨(1027 / 1024), (257 / 256), (-443 / 256), (-885 / 512)⟩ : Rectangle).Covered :=
  globalBox2892 globalEscape1458

theorem globalCoverNode05778 : (⟨(513 / 512), (257 / 256), (-443 / 256), (-885 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1027 / 1024) globalCoverNode05776 globalCoverNode05777

theorem globalCoverNode05779 : (⟨(513 / 512), (257 / 256), (-885 / 512), (-221 / 128)⟩ : Rectangle).Covered :=
  globalBox2893 globalEscape1459

theorem globalCoverNode05780 : (⟨(513 / 512), (257 / 256), (-443 / 256), (-221 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-885 / 512) globalCoverNode05778 globalCoverNode05779

theorem globalCoverNode05781 : (⟨1, (257 / 256), (-443 / 256), (-221 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (513 / 512) globalCoverNode05773 globalCoverNode05780

theorem globalCoverNode05782 : (⟨1, (257 / 256), (-111 / 64), (-221 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-443 / 256) globalCoverNode05752 globalCoverNode05781

theorem globalCoverNode05783 : (⟨(257 / 256), (129 / 128), (-111 / 64), (-443 / 256)⟩ : Rectangle).Covered :=
  globalBox2894

theorem globalCoverNode05784 : (⟨(257 / 256), (515 / 512), (-443 / 256), (-885 / 512)⟩ : Rectangle).Covered :=
  globalBox2895 globalEscape1460

theorem globalCoverNode05785 : (⟨(257 / 256), (515 / 512), (-885 / 512), (-221 / 128)⟩ : Rectangle).Covered :=
  globalBox2896 globalEscape1461

theorem globalCoverNode05786 : (⟨(257 / 256), (515 / 512), (-443 / 256), (-221 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-885 / 512) globalCoverNode05784 globalCoverNode05785

theorem globalCoverNode05787 : (⟨(515 / 512), (129 / 128), (-443 / 256), (-221 / 128)⟩ : Rectangle).Covered :=
  globalBox2897 globalEscape1462

theorem globalCoverNode05788 : (⟨(257 / 256), (129 / 128), (-443 / 256), (-221 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (515 / 512) globalCoverNode05786 globalCoverNode05787

theorem globalCoverNode05789 : (⟨(257 / 256), (129 / 128), (-111 / 64), (-221 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-443 / 256) globalCoverNode05783 globalCoverNode05788

theorem globalCoverNode05790 : (⟨1, (129 / 128), (-111 / 64), (-221 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (257 / 256) globalCoverNode05782 globalCoverNode05789

theorem globalCoverNode05791 : (⟨1, (257 / 256), (-221 / 128), (-441 / 256)⟩ : Rectangle).Covered :=
  globalBox2898 globalRepelling1333

theorem globalCoverNode05792 : (⟨1, (257 / 256), (-441 / 256), (-55 / 32)⟩ : Rectangle).Covered :=
  globalBox2899 globalRepelling1334

theorem globalCoverNode05793 : (⟨1, (257 / 256), (-221 / 128), (-55 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-441 / 256) globalCoverNode05791 globalCoverNode05792

theorem globalCoverNode05794 : (⟨(257 / 256), (129 / 128), (-221 / 128), (-441 / 256)⟩ : Rectangle).Covered :=
  globalBox2900 globalEscape1463

theorem globalCoverNode05795 : (⟨(257 / 256), (129 / 128), (-441 / 256), (-55 / 32)⟩ : Rectangle).Covered :=
  globalBox2901 globalEscape1464

theorem globalCoverNode05796 : (⟨(257 / 256), (129 / 128), (-221 / 128), (-55 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-441 / 256) globalCoverNode05794 globalCoverNode05795

theorem globalCoverNode05797 : (⟨1, (129 / 128), (-221 / 128), (-55 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (257 / 256) globalCoverNode05793 globalCoverNode05796

theorem globalCoverNode05798 : (⟨1, (129 / 128), (-111 / 64), (-55 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-221 / 128) globalCoverNode05790 globalCoverNode05797

theorem globalCoverNode05799 : (⟨(129 / 128), (259 / 256), (-111 / 64), (-443 / 256)⟩ : Rectangle).Covered :=
  globalBox2902

theorem globalCoverNode05800 : (⟨(129 / 128), (259 / 256), (-443 / 256), (-221 / 128)⟩ : Rectangle).Covered :=
  globalBox2903 globalEscape1465

theorem globalCoverNode05801 : (⟨(129 / 128), (259 / 256), (-111 / 64), (-221 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-443 / 256) globalCoverNode05799 globalCoverNode05800

theorem globalCoverNode05802 : (⟨(259 / 256), (65 / 64), (-111 / 64), (-221 / 128)⟩ : Rectangle).Covered :=
  globalBox2904

theorem globalCoverNode05803 : (⟨(129 / 128), (65 / 64), (-111 / 64), (-221 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (259 / 256) globalCoverNode05801 globalCoverNode05802

theorem globalCoverNode05804 : (⟨(129 / 128), (65 / 64), (-221 / 128), (-55 / 32)⟩ : Rectangle).Covered :=
  globalBox2905 globalRepelling1335

theorem globalCoverNode05805 : (⟨(129 / 128), (65 / 64), (-111 / 64), (-55 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-221 / 128) globalCoverNode05803 globalCoverNode05804

theorem globalCoverNode05806 : (⟨1, (65 / 64), (-111 / 64), (-55 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (129 / 128) globalCoverNode05798 globalCoverNode05805

theorem globalCoverNode05807 : (⟨1, (65 / 64), (-7 / 4), (-55 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-111 / 64) globalCoverNode05735 globalCoverNode05806

theorem globalCoverNode05808 : (⟨(65 / 64), (33 / 32), (-7 / 4), (-111 / 64)⟩ : Rectangle).Covered :=
  globalBox2906

theorem globalCoverNode05809 : (⟨(65 / 64), (33 / 32), (-111 / 64), (-55 / 32)⟩ : Rectangle).Covered :=
  globalBox2907 globalRepelling1336

theorem globalCoverNode05810 : (⟨(65 / 64), (33 / 32), (-7 / 4), (-55 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-111 / 64) globalCoverNode05808 globalCoverNode05809

theorem globalCoverNode05811 : (⟨1, (33 / 32), (-7 / 4), (-55 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (65 / 64) globalCoverNode05807 globalCoverNode05810

theorem globalCoverNode05812 : (⟨1, (33 / 32), (-55 / 32), (-27 / 16)⟩ : Rectangle).Covered :=
  globalBox2908 globalRepelling1337

theorem globalCoverNode05813 : (⟨1, (33 / 32), (-7 / 4), (-27 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-55 / 32) globalCoverNode05811 globalCoverNode05812

theorem globalCoverNode05814 : (⟨(33 / 32), (17 / 16), (-7 / 4), (-55 / 32)⟩ : Rectangle).Covered :=
  globalBox2909

theorem globalCoverNode05815 : (⟨(33 / 32), (17 / 16), (-55 / 32), (-27 / 16)⟩ : Rectangle).Covered :=
  globalBox2910 globalRepelling1338

theorem globalCoverNode05816 : (⟨(33 / 32), (17 / 16), (-7 / 4), (-27 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-55 / 32) globalCoverNode05814 globalCoverNode05815

theorem globalCoverNode05817 : (⟨1, (17 / 16), (-7 / 4), (-27 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (33 / 32) globalCoverNode05813 globalCoverNode05816

theorem globalCoverNode05818 : (⟨1, (17 / 16), (-27 / 16), (-13 / 8)⟩ : Rectangle).Covered :=
  globalBox2911 globalRepelling1339

theorem globalCoverNode05819 : (⟨1, (17 / 16), (-7 / 4), (-13 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-27 / 16) globalCoverNode05817 globalCoverNode05818

theorem globalCoverNode05820 : (⟨(17 / 16), (9 / 8), (-7 / 4), (-27 / 16)⟩ : Rectangle).Covered :=
  globalBox2912 globalRepelling1340

theorem globalCoverNode05821 : (⟨(17 / 16), (9 / 8), (-27 / 16), (-13 / 8)⟩ : Rectangle).Covered :=
  globalBox2913 globalRepelling1341

theorem globalCoverNode05822 : (⟨(17 / 16), (9 / 8), (-7 / 4), (-13 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-27 / 16) globalCoverNode05820 globalCoverNode05821

theorem globalCoverNode05823 : (⟨1, (9 / 8), (-7 / 4), (-13 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (17 / 16) globalCoverNode05819 globalCoverNode05822

theorem globalCoverNode05824 : (⟨1, (9 / 8), (-13 / 8), (-3 / 2)⟩ : Rectangle).Covered :=
  globalBox2914 globalRepelling1342

theorem globalCoverNode05825 : (⟨1, (9 / 8), (-7 / 4), (-3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-13 / 8) globalCoverNode05823 globalCoverNode05824

theorem globalCoverNode05826 : (⟨(9 / 8), (5 / 4), (-7 / 4), (-13 / 8)⟩ : Rectangle).Covered :=
  globalBox2915 globalRepelling1343

theorem globalCoverNode05827 : (⟨(9 / 8), (5 / 4), (-13 / 8), (-3 / 2)⟩ : Rectangle).Covered :=
  globalBox2916 globalRepelling1344

theorem globalCoverNode05828 : (⟨(9 / 8), (5 / 4), (-7 / 4), (-3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-13 / 8) globalCoverNode05826 globalCoverNode05827

theorem globalCoverNode05829 : (⟨1, (5 / 4), (-7 / 4), (-3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (9 / 8) globalCoverNode05825 globalCoverNode05828

theorem globalCoverNode05830 : (⟨1, (5 / 4), -2, (-3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-7 / 4) globalCoverNode05734 globalCoverNode05829

theorem globalCoverNode05831 : (⟨(5 / 4), (3 / 2), -2, (-7 / 4)⟩ : Rectangle).Covered :=
  globalBox2917

theorem globalCoverNode05832 : (⟨(5 / 4), (3 / 2), (-7 / 4), (-3 / 2)⟩ : Rectangle).Covered :=
  globalBox2918 globalRepelling1345

theorem globalCoverNode05833 : (⟨(5 / 4), (3 / 2), -2, (-3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-7 / 4) globalCoverNode05831 globalCoverNode05832

theorem globalCoverNode05834 : (⟨1, (3 / 2), -2, (-3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (5 / 4) globalCoverNode05830 globalCoverNode05833

theorem globalCoverNode05835 : (⟨1, (5 / 4), (-3 / 2), (-5 / 4)⟩ : Rectangle).Covered :=
  globalBox2919 globalRepelling1346

theorem globalCoverNode05836 : (⟨1, (5 / 4), (-5 / 4), -1⟩ : Rectangle).Covered :=
  globalBox2920 globalRepelling1347

theorem globalCoverNode05837 : (⟨1, (5 / 4), (-3 / 2), -1⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-5 / 4) globalCoverNode05835 globalCoverNode05836

theorem globalCoverNode05838 : (⟨(5 / 4), (3 / 2), (-3 / 2), (-5 / 4)⟩ : Rectangle).Covered :=
  globalBox2921 globalEscape1466

theorem globalCoverNode05839 : (⟨(5 / 4), (3 / 2), (-5 / 4), -1⟩ : Rectangle).Covered :=
  globalBox2922 globalEscape1467

theorem globalCoverNode05840 : (⟨(5 / 4), (3 / 2), (-3 / 2), -1⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-5 / 4) globalCoverNode05838 globalCoverNode05839

theorem globalCoverNode05841 : (⟨1, (3 / 2), (-3 / 2), -1⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (5 / 4) globalCoverNode05837 globalCoverNode05840

theorem globalCoverNode05842 : (⟨1, (3 / 2), -2, -1⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-3 / 2) globalCoverNode05834 globalCoverNode05841

theorem globalCoverNode05843 : (⟨(3 / 2), 2, -2, (-3 / 2)⟩ : Rectangle).Covered :=
  globalBox2923

theorem globalCoverNode05844 : (⟨(3 / 2), 2, (-3 / 2), -1⟩ : Rectangle).Covered :=
  globalBox2924 globalEscape1468

theorem globalCoverNode05845 : (⟨(3 / 2), 2, -2, -1⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-3 / 2) globalCoverNode05843 globalCoverNode05844

theorem globalCoverNode05846 : (⟨1, 2, -2, -1⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (3 / 2) globalCoverNode05842 globalCoverNode05845

theorem globalCoverNode05847 : (⟨1, (5 / 4), -1, (-3 / 4)⟩ : Rectangle).Covered :=
  globalBox2925 globalRepelling1348

theorem globalCoverNode05848 : (⟨1, (5 / 4), (-3 / 4), (-1 / 2)⟩ : Rectangle).Covered :=
  globalBox2926 globalEscape1469

theorem globalCoverNode05849 : (⟨1, (5 / 4), -1, (-1 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-3 / 4) globalCoverNode05847 globalCoverNode05848

theorem globalCoverNode05850 : (⟨(5 / 4), (3 / 2), -1, (-3 / 4)⟩ : Rectangle).Covered :=
  globalBox2927 globalEscape1470

theorem globalCoverNode05851 : (⟨(5 / 4), (3 / 2), (-3 / 4), (-1 / 2)⟩ : Rectangle).Covered :=
  globalBox2928 globalEscape1471

theorem globalCoverNode05852 : (⟨(5 / 4), (3 / 2), -1, (-1 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-3 / 4) globalCoverNode05850 globalCoverNode05851

theorem globalCoverNode05853 : (⟨1, (3 / 2), -1, (-1 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (5 / 4) globalCoverNode05849 globalCoverNode05852

theorem globalCoverNode05854 : (⟨1, (5 / 4), (-1 / 2), (-1 / 4)⟩ : Rectangle).Covered :=
  globalBox2929 globalEscape1472

theorem globalCoverNode05855 : (⟨1, (5 / 4), (-1 / 4), 0⟩ : Rectangle).Covered :=
  globalBox2930 globalEscape1473

theorem globalCoverNode05856 : (⟨1, (5 / 4), (-1 / 2), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 4) globalCoverNode05854 globalCoverNode05855

theorem globalCoverNode05857 : (⟨(5 / 4), (3 / 2), (-1 / 2), 0⟩ : Rectangle).Covered :=
  globalBox2931 globalEscape1474

theorem globalCoverNode05858 : (⟨1, (3 / 2), (-1 / 2), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (5 / 4) globalCoverNode05856 globalCoverNode05857

theorem globalCoverNode05859 : (⟨1, (3 / 2), -1, 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 2) globalCoverNode05853 globalCoverNode05858

theorem globalCoverNode05860 : (⟨(3 / 2), 2, -1, (-1 / 2)⟩ : Rectangle).Covered :=
  globalBox2932 globalEscape1475

theorem globalCoverNode05861 : (⟨(3 / 2), 2, (-1 / 2), 0⟩ : Rectangle).Covered :=
  globalBox2933 globalEscape1476

theorem globalCoverNode05862 : (⟨(3 / 2), 2, -1, 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 2) globalCoverNode05860 globalCoverNode05861

theorem globalCoverNode05863 : (⟨1, 2, -1, 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (3 / 2) globalCoverNode05859 globalCoverNode05862

theorem globalCoverNode05864 : (⟨1, 2, -2, 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1) globalCoverNode05846 globalCoverNode05863

theorem globalCoverNode05865 : (⟨0, 2, -2, 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false 1 globalCoverNode05733 globalCoverNode05864

end Submission.Obl.characteristic_ray_cover_lower_half.GlobalParameterCover
