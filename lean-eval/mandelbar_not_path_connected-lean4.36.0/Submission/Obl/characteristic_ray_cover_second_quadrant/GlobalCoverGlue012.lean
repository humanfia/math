import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_second_quadrant.GlobalCoverGlue011

open Submission.Obl.relative_characteristic_wake
open Submission.Obl.localized_attachment_neutral_data

namespace Submission.Obl.characteristic_ray_cover_second_quadrant.GlobalParameterCover

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalCoverNode03072 : (⟨(-605 / 512), (-1209 / 1024), (43 / 256), (173 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-2419 / 2048) globalCoverNode03068 globalCoverNode03071

theorem globalCoverNode03073 : (⟨(-605 / 512), (-2419 / 2048), (173 / 1024), (347 / 2048)⟩ : Rectangle).Covered :=
  globalBox1542 globalEscape0786

theorem globalCoverNode03074 : (⟨(-605 / 512), (-4839 / 4096), (347 / 2048), (87 / 512)⟩ : Rectangle).Covered :=
  globalBox1543 globalEscape0787

theorem globalCoverNode03075 : (⟨(-4839 / 4096), (-2419 / 2048), (347 / 2048), (87 / 512)⟩ : Rectangle).Covered :=
  globalBox1544 globalEscape0788

theorem globalCoverNode03076 : (⟨(-605 / 512), (-2419 / 2048), (347 / 2048), (87 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-4839 / 4096) globalCoverNode03074 globalCoverNode03075

theorem globalCoverNode03077 : (⟨(-605 / 512), (-2419 / 2048), (173 / 1024), (87 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (347 / 2048) globalCoverNode03073 globalCoverNode03076

theorem globalCoverNode03078 : (⟨(-2419 / 2048), (-1209 / 1024), (173 / 1024), (347 / 2048)⟩ : Rectangle).Covered :=
  globalBox1545 globalEscape0789

theorem globalCoverNode03079 : (⟨(-2419 / 2048), (-4837 / 4096), (347 / 2048), (87 / 512)⟩ : Rectangle).Covered :=
  globalBox1546 globalEscape0790

theorem globalCoverNode03080 : (⟨(-4837 / 4096), (-1209 / 1024), (347 / 2048), (87 / 512)⟩ : Rectangle).Covered :=
  globalBox1547 globalEscape0791

theorem globalCoverNode03081 : (⟨(-2419 / 2048), (-1209 / 1024), (347 / 2048), (87 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-4837 / 4096) globalCoverNode03079 globalCoverNode03080

theorem globalCoverNode03082 : (⟨(-2419 / 2048), (-1209 / 1024), (173 / 1024), (87 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (347 / 2048) globalCoverNode03078 globalCoverNode03081

theorem globalCoverNode03083 : (⟨(-605 / 512), (-1209 / 1024), (173 / 1024), (87 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-2419 / 2048) globalCoverNode03077 globalCoverNode03082

theorem globalCoverNode03084 : (⟨(-605 / 512), (-1209 / 1024), (43 / 256), (87 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (173 / 1024) globalCoverNode03072 globalCoverNode03083

theorem globalCoverNode03085 : (⟨(-1209 / 1024), (-151 / 128), (43 / 256), (173 / 1024)⟩ : Rectangle).Covered :=
  globalBox1548 globalRepelling0717

theorem globalCoverNode03086 : (⟨(-1209 / 1024), (-2417 / 2048), (173 / 1024), (347 / 2048)⟩ : Rectangle).Covered :=
  globalBox1549 globalEscape0792

theorem globalCoverNode03087 : (⟨(-1209 / 1024), (-2417 / 2048), (347 / 2048), (87 / 512)⟩ : Rectangle).Covered :=
  globalBox1550 globalRepelling0718

theorem globalCoverNode03088 : (⟨(-1209 / 1024), (-2417 / 2048), (173 / 1024), (87 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (347 / 2048) globalCoverNode03086 globalCoverNode03087

theorem globalCoverNode03089 : (⟨(-2417 / 2048), (-151 / 128), (173 / 1024), (347 / 2048)⟩ : Rectangle).Covered :=
  globalBox1551 globalEscape0793

theorem globalCoverNode03090 : (⟨(-2417 / 2048), (-151 / 128), (347 / 2048), (87 / 512)⟩ : Rectangle).Covered :=
  globalBox1552 globalRepelling0719

theorem globalCoverNode03091 : (⟨(-2417 / 2048), (-151 / 128), (173 / 1024), (87 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (347 / 2048) globalCoverNode03089 globalCoverNode03090

theorem globalCoverNode03092 : (⟨(-1209 / 1024), (-151 / 128), (173 / 1024), (87 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-2417 / 2048) globalCoverNode03088 globalCoverNode03091

theorem globalCoverNode03093 : (⟨(-1209 / 1024), (-151 / 128), (43 / 256), (87 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (173 / 1024) globalCoverNode03085 globalCoverNode03092

theorem globalCoverNode03094 : (⟨(-605 / 512), (-151 / 128), (43 / 256), (87 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1209 / 1024) globalCoverNode03084 globalCoverNode03093

theorem globalCoverNode03095 : (⟨(-605 / 512), (-4839 / 4096), (87 / 512), (349 / 2048)⟩ : Rectangle).Covered :=
  globalBox1553 globalEscape0794

theorem globalCoverNode03096 : (⟨(-4839 / 4096), (-2419 / 2048), (87 / 512), (349 / 2048)⟩ : Rectangle).Covered :=
  globalBox1554 globalEscape0795

theorem globalCoverNode03097 : (⟨(-605 / 512), (-2419 / 2048), (87 / 512), (349 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-4839 / 4096) globalCoverNode03095 globalCoverNode03096

theorem globalCoverNode03098 : (⟨(-605 / 512), (-2419 / 2048), (349 / 2048), (175 / 1024)⟩ : Rectangle).Covered :=
  globalBox1555

theorem globalCoverNode03099 : (⟨(-605 / 512), (-2419 / 2048), (87 / 512), (175 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (349 / 2048) globalCoverNode03097 globalCoverNode03098

theorem globalCoverNode03100 : (⟨(-2419 / 2048), (-4837 / 4096), (87 / 512), (349 / 2048)⟩ : Rectangle).Covered :=
  globalBox1556 globalEscape0796

theorem globalCoverNode03101 : (⟨(-4837 / 4096), (-1209 / 1024), (87 / 512), (349 / 2048)⟩ : Rectangle).Covered :=
  globalBox1557

theorem globalCoverNode03102 : (⟨(-2419 / 2048), (-1209 / 1024), (87 / 512), (349 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-4837 / 4096) globalCoverNode03100 globalCoverNode03101

theorem globalCoverNode03103 : (⟨(-2419 / 2048), (-1209 / 1024), (349 / 2048), (175 / 1024)⟩ : Rectangle).Covered :=
  globalBox1558

theorem globalCoverNode03104 : (⟨(-2419 / 2048), (-1209 / 1024), (87 / 512), (175 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (349 / 2048) globalCoverNode03102 globalCoverNode03103

theorem globalCoverNode03105 : (⟨(-605 / 512), (-1209 / 1024), (87 / 512), (175 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-2419 / 2048) globalCoverNode03099 globalCoverNode03104

theorem globalCoverNode03106 : (⟨(-605 / 512), (-1209 / 1024), (175 / 1024), (11 / 64)⟩ : Rectangle).Covered :=
  globalBox1559

theorem globalCoverNode03107 : (⟨(-605 / 512), (-1209 / 1024), (87 / 512), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (175 / 1024) globalCoverNode03105 globalCoverNode03106

theorem globalCoverNode03108 : (⟨(-1209 / 1024), (-151 / 128), (87 / 512), (11 / 64)⟩ : Rectangle).Covered :=
  globalBox1560

theorem globalCoverNode03109 : (⟨(-605 / 512), (-151 / 128), (87 / 512), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1209 / 1024) globalCoverNode03107 globalCoverNode03108

theorem globalCoverNode03110 : (⟨(-605 / 512), (-151 / 128), (43 / 256), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (87 / 512) globalCoverNode03094 globalCoverNode03109

theorem globalCoverNode03111 : (⟨(-303 / 256), (-151 / 128), (43 / 256), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-605 / 512) globalCoverNode03065 globalCoverNode03110

theorem globalCoverNode03112 : (⟨(-303 / 256), (-151 / 128), (21 / 128), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (43 / 256) globalCoverNode02998 globalCoverNode03111

theorem globalCoverNode03113 : (⟨(-19 / 16), (-151 / 128), (21 / 128), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-303 / 256) globalCoverNode02967 globalCoverNode03112

theorem globalCoverNode03114 : (⟨(-19 / 16), (-151 / 128), (5 / 32), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (21 / 128) globalCoverNode02876 globalCoverNode03113

theorem globalCoverNode03115 : (⟨(-151 / 128), (-301 / 256), (5 / 32), (41 / 256)⟩ : Rectangle).Covered :=
  globalBox1561 globalRepelling0720

theorem globalCoverNode03116 : (⟨(-151 / 128), (-301 / 256), (41 / 256), (21 / 128)⟩ : Rectangle).Covered :=
  globalBox1562 globalRepelling0721

theorem globalCoverNode03117 : (⟨(-151 / 128), (-301 / 256), (5 / 32), (21 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (41 / 256) globalCoverNode03115 globalCoverNode03116

theorem globalCoverNode03118 : (⟨(-301 / 256), (-75 / 64), (5 / 32), (41 / 256)⟩ : Rectangle).Covered :=
  globalBox1563 globalRepelling0722

theorem globalCoverNode03119 : (⟨(-301 / 256), (-75 / 64), (41 / 256), (21 / 128)⟩ : Rectangle).Covered :=
  globalBox1564 globalRepelling0723

theorem globalCoverNode03120 : (⟨(-301 / 256), (-75 / 64), (5 / 32), (21 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (41 / 256) globalCoverNode03118 globalCoverNode03119

theorem globalCoverNode03121 : (⟨(-151 / 128), (-75 / 64), (5 / 32), (21 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-301 / 256) globalCoverNode03117 globalCoverNode03120

theorem globalCoverNode03122 : (⟨(-151 / 128), (-603 / 512), (21 / 128), (85 / 512)⟩ : Rectangle).Covered :=
  globalBox1565 globalRepelling0724

theorem globalCoverNode03123 : (⟨(-151 / 128), (-603 / 512), (85 / 512), (43 / 256)⟩ : Rectangle).Covered :=
  globalBox1566 globalRepelling0725

theorem globalCoverNode03124 : (⟨(-151 / 128), (-603 / 512), (21 / 128), (43 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (85 / 512) globalCoverNode03122 globalCoverNode03123

theorem globalCoverNode03125 : (⟨(-603 / 512), (-301 / 256), (21 / 128), (85 / 512)⟩ : Rectangle).Covered :=
  globalBox1567 globalRepelling0726

theorem globalCoverNode03126 : (⟨(-603 / 512), (-301 / 256), (85 / 512), (43 / 256)⟩ : Rectangle).Covered :=
  globalBox1568 globalRepelling0727

theorem globalCoverNode03127 : (⟨(-603 / 512), (-301 / 256), (21 / 128), (43 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (85 / 512) globalCoverNode03125 globalCoverNode03126

theorem globalCoverNode03128 : (⟨(-151 / 128), (-301 / 256), (21 / 128), (43 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-603 / 512) globalCoverNode03124 globalCoverNode03127

theorem globalCoverNode03129 : (⟨(-151 / 128), (-1207 / 1024), (43 / 256), (173 / 1024)⟩ : Rectangle).Covered :=
  globalBox1569 globalRepelling0728

theorem globalCoverNode03130 : (⟨(-151 / 128), (-1207 / 1024), (173 / 1024), (87 / 512)⟩ : Rectangle).Covered :=
  globalBox1570 globalRepelling0729

theorem globalCoverNode03131 : (⟨(-151 / 128), (-1207 / 1024), (43 / 256), (87 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (173 / 1024) globalCoverNode03129 globalCoverNode03130

theorem globalCoverNode03132 : (⟨(-1207 / 1024), (-603 / 512), (43 / 256), (173 / 1024)⟩ : Rectangle).Covered :=
  globalBox1571 globalRepelling0730

theorem globalCoverNode03133 : (⟨(-1207 / 1024), (-603 / 512), (173 / 1024), (87 / 512)⟩ : Rectangle).Covered :=
  globalBox1572 globalRepelling0731

theorem globalCoverNode03134 : (⟨(-1207 / 1024), (-603 / 512), (43 / 256), (87 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (173 / 1024) globalCoverNode03132 globalCoverNode03133

theorem globalCoverNode03135 : (⟨(-151 / 128), (-603 / 512), (43 / 256), (87 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1207 / 1024) globalCoverNode03131 globalCoverNode03134

theorem globalCoverNode03136 : (⟨(-151 / 128), (-603 / 512), (87 / 512), (11 / 64)⟩ : Rectangle).Covered :=
  globalBox1573

theorem globalCoverNode03137 : (⟨(-151 / 128), (-603 / 512), (43 / 256), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (87 / 512) globalCoverNode03135 globalCoverNode03136

theorem globalCoverNode03138 : (⟨(-603 / 512), (-301 / 256), (43 / 256), (87 / 512)⟩ : Rectangle).Covered :=
  globalBox1574 globalRepelling0732

theorem globalCoverNode03139 : (⟨(-603 / 512), (-301 / 256), (87 / 512), (11 / 64)⟩ : Rectangle).Covered :=
  globalBox1575

theorem globalCoverNode03140 : (⟨(-603 / 512), (-301 / 256), (43 / 256), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (87 / 512) globalCoverNode03138 globalCoverNode03139

theorem globalCoverNode03141 : (⟨(-151 / 128), (-301 / 256), (43 / 256), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-603 / 512) globalCoverNode03137 globalCoverNode03140

theorem globalCoverNode03142 : (⟨(-151 / 128), (-301 / 256), (21 / 128), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (43 / 256) globalCoverNode03128 globalCoverNode03141

theorem globalCoverNode03143 : (⟨(-301 / 256), (-75 / 64), (21 / 128), (43 / 256)⟩ : Rectangle).Covered :=
  globalBox1576 globalRepelling0733

theorem globalCoverNode03144 : (⟨(-301 / 256), (-601 / 512), (43 / 256), (87 / 512)⟩ : Rectangle).Covered :=
  globalBox1577 globalRepelling0734

theorem globalCoverNode03145 : (⟨(-301 / 256), (-601 / 512), (87 / 512), (11 / 64)⟩ : Rectangle).Covered :=
  globalBox1578

theorem globalCoverNode03146 : (⟨(-301 / 256), (-601 / 512), (43 / 256), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (87 / 512) globalCoverNode03144 globalCoverNode03145

theorem globalCoverNode03147 : (⟨(-601 / 512), (-75 / 64), (43 / 256), (87 / 512)⟩ : Rectangle).Covered :=
  globalBox1579 globalRepelling0735

theorem globalCoverNode03148 : (⟨(-601 / 512), (-75 / 64), (87 / 512), (11 / 64)⟩ : Rectangle).Covered :=
  globalBox1580 globalRepelling0736

theorem globalCoverNode03149 : (⟨(-601 / 512), (-75 / 64), (43 / 256), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (87 / 512) globalCoverNode03147 globalCoverNode03148

theorem globalCoverNode03150 : (⟨(-301 / 256), (-75 / 64), (43 / 256), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-601 / 512) globalCoverNode03146 globalCoverNode03149

theorem globalCoverNode03151 : (⟨(-301 / 256), (-75 / 64), (21 / 128), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (43 / 256) globalCoverNode03143 globalCoverNode03150

theorem globalCoverNode03152 : (⟨(-151 / 128), (-75 / 64), (21 / 128), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-301 / 256) globalCoverNode03142 globalCoverNode03151

theorem globalCoverNode03153 : (⟨(-151 / 128), (-75 / 64), (5 / 32), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (21 / 128) globalCoverNode03121 globalCoverNode03152

theorem globalCoverNode03154 : (⟨(-19 / 16), (-75 / 64), (5 / 32), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-151 / 128) globalCoverNode03114 globalCoverNode03153

theorem globalCoverNode03155 : (⟨(-19 / 16), (-607 / 512), (11 / 64), (89 / 512)⟩ : Rectangle).Covered :=
  globalBox1581 globalRepelling0737

theorem globalCoverNode03156 : (⟨(-19 / 16), (-607 / 512), (89 / 512), (45 / 256)⟩ : Rectangle).Covered :=
  globalBox1582 globalRepelling0738

theorem globalCoverNode03157 : (⟨(-19 / 16), (-607 / 512), (11 / 64), (45 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (89 / 512) globalCoverNode03155 globalCoverNode03156

theorem globalCoverNode03158 : (⟨(-607 / 512), (-1213 / 1024), (11 / 64), (177 / 1024)⟩ : Rectangle).Covered :=
  globalBox1583 globalRepelling0739

theorem globalCoverNode03159 : (⟨(-607 / 512), (-1213 / 1024), (177 / 1024), (89 / 512)⟩ : Rectangle).Covered :=
  globalBox1584 globalRepelling0740

theorem globalCoverNode03160 : (⟨(-607 / 512), (-1213 / 1024), (11 / 64), (89 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (177 / 1024) globalCoverNode03158 globalCoverNode03159

theorem globalCoverNode03161 : (⟨(-1213 / 1024), (-303 / 256), (11 / 64), (177 / 1024)⟩ : Rectangle).Covered :=
  globalBox1585 globalRepelling0741

theorem globalCoverNode03162 : (⟨(-1213 / 1024), (-303 / 256), (177 / 1024), (89 / 512)⟩ : Rectangle).Covered :=
  globalBox1586 globalRepelling0742

theorem globalCoverNode03163 : (⟨(-1213 / 1024), (-303 / 256), (11 / 64), (89 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (177 / 1024) globalCoverNode03161 globalCoverNode03162

theorem globalCoverNode03164 : (⟨(-607 / 512), (-303 / 256), (11 / 64), (89 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1213 / 1024) globalCoverNode03160 globalCoverNode03163

theorem globalCoverNode03165 : (⟨(-607 / 512), (-1213 / 1024), (89 / 512), (179 / 1024)⟩ : Rectangle).Covered :=
  globalBox1587 globalRepelling0743

theorem globalCoverNode03166 : (⟨(-607 / 512), (-1213 / 1024), (179 / 1024), (45 / 256)⟩ : Rectangle).Covered :=
  globalBox1588

theorem globalCoverNode03167 : (⟨(-607 / 512), (-1213 / 1024), (89 / 512), (45 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (179 / 1024) globalCoverNode03165 globalCoverNode03166

theorem globalCoverNode03168 : (⟨(-1213 / 1024), (-303 / 256), (89 / 512), (45 / 256)⟩ : Rectangle).Covered :=
  globalBox1589

theorem globalCoverNode03169 : (⟨(-607 / 512), (-303 / 256), (89 / 512), (45 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1213 / 1024) globalCoverNode03167 globalCoverNode03168

theorem globalCoverNode03170 : (⟨(-607 / 512), (-303 / 256), (11 / 64), (45 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (89 / 512) globalCoverNode03164 globalCoverNode03169

theorem globalCoverNode03171 : (⟨(-19 / 16), (-303 / 256), (11 / 64), (45 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-607 / 512) globalCoverNode03157 globalCoverNode03170

theorem globalCoverNode03172 : (⟨(-19 / 16), (-607 / 512), (45 / 256), (91 / 512)⟩ : Rectangle).Covered :=
  globalBox1590 globalRepelling0744

theorem globalCoverNode03173 : (⟨(-19 / 16), (-607 / 512), (91 / 512), (23 / 128)⟩ : Rectangle).Covered :=
  globalBox1591 globalRepelling0745

theorem globalCoverNode03174 : (⟨(-19 / 16), (-607 / 512), (45 / 256), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (91 / 512) globalCoverNode03172 globalCoverNode03173

theorem globalCoverNode03175 : (⟨(-607 / 512), (-303 / 256), (45 / 256), (23 / 128)⟩ : Rectangle).Covered :=
  globalBox1592

theorem globalCoverNode03176 : (⟨(-19 / 16), (-303 / 256), (45 / 256), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-607 / 512) globalCoverNode03174 globalCoverNode03175

theorem globalCoverNode03177 : (⟨(-19 / 16), (-303 / 256), (11 / 64), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (45 / 256) globalCoverNode03171 globalCoverNode03176

theorem globalCoverNode03178 : (⟨(-303 / 256), (-151 / 128), (11 / 64), (23 / 128)⟩ : Rectangle).Covered :=
  globalBox1593

theorem globalCoverNode03179 : (⟨(-19 / 16), (-151 / 128), (11 / 64), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-303 / 256) globalCoverNode03177 globalCoverNode03178

theorem globalCoverNode03180 : (⟨(-19 / 16), (-303 / 256), (23 / 128), (47 / 256)⟩ : Rectangle).Covered :=
  globalBox1594 globalRepelling0746

theorem globalCoverNode03181 : (⟨(-19 / 16), (-303 / 256), (47 / 256), (3 / 16)⟩ : Rectangle).Covered :=
  globalBox1595 globalRepelling0747

theorem globalCoverNode03182 : (⟨(-19 / 16), (-303 / 256), (23 / 128), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (47 / 256) globalCoverNode03180 globalCoverNode03181

theorem globalCoverNode03183 : (⟨(-303 / 256), (-151 / 128), (23 / 128), (47 / 256)⟩ : Rectangle).Covered :=
  globalBox1596

theorem globalCoverNode03184 : (⟨(-303 / 256), (-151 / 128), (47 / 256), (3 / 16)⟩ : Rectangle).Covered :=
  globalBox1597 globalRepelling0748

theorem globalCoverNode03185 : (⟨(-303 / 256), (-151 / 128), (23 / 128), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (47 / 256) globalCoverNode03183 globalCoverNode03184

theorem globalCoverNode03186 : (⟨(-19 / 16), (-151 / 128), (23 / 128), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-303 / 256) globalCoverNode03182 globalCoverNode03185

theorem globalCoverNode03187 : (⟨(-19 / 16), (-151 / 128), (11 / 64), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (23 / 128) globalCoverNode03179 globalCoverNode03186

theorem globalCoverNode03188 : (⟨(-151 / 128), (-75 / 64), (11 / 64), (23 / 128)⟩ : Rectangle).Covered :=
  globalBox1598

theorem globalCoverNode03189 : (⟨(-151 / 128), (-301 / 256), (23 / 128), (3 / 16)⟩ : Rectangle).Covered :=
  globalBox1599

theorem globalCoverNode03190 : (⟨(-301 / 256), (-75 / 64), (23 / 128), (47 / 256)⟩ : Rectangle).Covered :=
  globalBox1600

theorem globalCoverNode03191 : (⟨(-301 / 256), (-75 / 64), (47 / 256), (3 / 16)⟩ : Rectangle).Covered :=
  globalBox1601 globalRepelling0749

theorem globalCoverNode03192 : (⟨(-301 / 256), (-75 / 64), (23 / 128), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (47 / 256) globalCoverNode03190 globalCoverNode03191

theorem globalCoverNode03193 : (⟨(-151 / 128), (-75 / 64), (23 / 128), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-301 / 256) globalCoverNode03189 globalCoverNode03192

theorem globalCoverNode03194 : (⟨(-151 / 128), (-75 / 64), (11 / 64), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (23 / 128) globalCoverNode03188 globalCoverNode03193

theorem globalCoverNode03195 : (⟨(-19 / 16), (-75 / 64), (11 / 64), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-151 / 128) globalCoverNode03187 globalCoverNode03194

theorem globalCoverNode03196 : (⟨(-19 / 16), (-75 / 64), (5 / 32), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (11 / 64) globalCoverNode03154 globalCoverNode03195

theorem globalCoverNode03197 : (⟨(-75 / 64), (-149 / 128), (5 / 32), (21 / 128)⟩ : Rectangle).Covered :=
  globalBox1602 globalRepelling0750

theorem globalCoverNode03198 : (⟨(-75 / 64), (-299 / 256), (21 / 128), (43 / 256)⟩ : Rectangle).Covered :=
  globalBox1603 globalRepelling0751

theorem globalCoverNode03199 : (⟨(-75 / 64), (-299 / 256), (43 / 256), (11 / 64)⟩ : Rectangle).Covered :=
  globalBox1604 globalRepelling0752

theorem globalCoverNode03200 : (⟨(-75 / 64), (-299 / 256), (21 / 128), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (43 / 256) globalCoverNode03198 globalCoverNode03199

theorem globalCoverNode03201 : (⟨(-299 / 256), (-149 / 128), (21 / 128), (43 / 256)⟩ : Rectangle).Covered :=
  globalBox1605 globalRepelling0753

theorem globalCoverNode03202 : (⟨(-299 / 256), (-149 / 128), (43 / 256), (11 / 64)⟩ : Rectangle).Covered :=
  globalBox1606 globalRepelling0754

theorem globalCoverNode03203 : (⟨(-299 / 256), (-149 / 128), (21 / 128), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (43 / 256) globalCoverNode03201 globalCoverNode03202

theorem globalCoverNode03204 : (⟨(-75 / 64), (-149 / 128), (21 / 128), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-299 / 256) globalCoverNode03200 globalCoverNode03203

theorem globalCoverNode03205 : (⟨(-75 / 64), (-149 / 128), (5 / 32), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (21 / 128) globalCoverNode03197 globalCoverNode03204

theorem globalCoverNode03206 : (⟨(-149 / 128), (-37 / 32), (5 / 32), (21 / 128)⟩ : Rectangle).Covered :=
  globalBox1607 globalRepelling0755

theorem globalCoverNode03207 : (⟨(-149 / 128), (-37 / 32), (21 / 128), (11 / 64)⟩ : Rectangle).Covered :=
  globalBox1608 globalRepelling0756

theorem globalCoverNode03208 : (⟨(-149 / 128), (-37 / 32), (5 / 32), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (21 / 128) globalCoverNode03206 globalCoverNode03207

theorem globalCoverNode03209 : (⟨(-75 / 64), (-37 / 32), (5 / 32), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-149 / 128) globalCoverNode03205 globalCoverNode03208

theorem globalCoverNode03210 : (⟨(-75 / 64), (-599 / 512), (11 / 64), (45 / 256)⟩ : Rectangle).Covered :=
  globalBox1609

theorem globalCoverNode03211 : (⟨(-599 / 512), (-299 / 256), (11 / 64), (89 / 512)⟩ : Rectangle).Covered :=
  globalBox1610 globalRepelling0757

theorem globalCoverNode03212 : (⟨(-599 / 512), (-299 / 256), (89 / 512), (45 / 256)⟩ : Rectangle).Covered :=
  globalBox1611 globalRepelling0758

theorem globalCoverNode03213 : (⟨(-599 / 512), (-299 / 256), (11 / 64), (45 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (89 / 512) globalCoverNode03211 globalCoverNode03212

theorem globalCoverNode03214 : (⟨(-75 / 64), (-299 / 256), (11 / 64), (45 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-599 / 512) globalCoverNode03210 globalCoverNode03213

theorem globalCoverNode03215 : (⟨(-75 / 64), (-299 / 256), (45 / 256), (23 / 128)⟩ : Rectangle).Covered :=
  globalBox1612

theorem globalCoverNode03216 : (⟨(-75 / 64), (-299 / 256), (11 / 64), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (45 / 256) globalCoverNode03214 globalCoverNode03215

theorem globalCoverNode03217 : (⟨(-299 / 256), (-149 / 128), (11 / 64), (45 / 256)⟩ : Rectangle).Covered :=
  globalBox1613 globalRepelling0759

theorem globalCoverNode03218 : (⟨(-299 / 256), (-1195 / 1024), (45 / 256), (181 / 1024)⟩ : Rectangle).Covered :=
  globalBox1614 globalRepelling0760

theorem globalCoverNode03219 : (⟨(-299 / 256), (-1195 / 1024), (181 / 1024), (91 / 512)⟩ : Rectangle).Covered :=
  globalBox1615

theorem globalCoverNode03220 : (⟨(-299 / 256), (-1195 / 1024), (45 / 256), (91 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (181 / 1024) globalCoverNode03218 globalCoverNode03219

theorem globalCoverNode03221 : (⟨(-1195 / 1024), (-597 / 512), (45 / 256), (181 / 1024)⟩ : Rectangle).Covered :=
  globalBox1616 globalRepelling0761

theorem globalCoverNode03222 : (⟨(-1195 / 1024), (-597 / 512), (181 / 1024), (91 / 512)⟩ : Rectangle).Covered :=
  globalBox1617 globalRepelling0762

theorem globalCoverNode03223 : (⟨(-1195 / 1024), (-597 / 512), (45 / 256), (91 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (181 / 1024) globalCoverNode03221 globalCoverNode03222

theorem globalCoverNode03224 : (⟨(-299 / 256), (-597 / 512), (45 / 256), (91 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1195 / 1024) globalCoverNode03220 globalCoverNode03223

theorem globalCoverNode03225 : (⟨(-299 / 256), (-1195 / 1024), (91 / 512), (23 / 128)⟩ : Rectangle).Covered :=
  globalBox1618

theorem globalCoverNode03226 : (⟨(-1195 / 1024), (-2389 / 2048), (91 / 512), (365 / 2048)⟩ : Rectangle).Covered :=
  globalBox1619 globalRepelling0763

theorem globalCoverNode03227 : (⟨(-1195 / 1024), (-4779 / 4096), (365 / 2048), (183 / 1024)⟩ : Rectangle).Covered :=
  globalBox1620

theorem globalCoverNode03228 : (⟨(-4779 / 4096), (-2389 / 2048), (365 / 2048), (731 / 4096)⟩ : Rectangle).Covered :=
  globalBox1621 globalRepelling0764

theorem globalCoverNode03229 : (⟨(-4779 / 4096), (-2389 / 2048), (731 / 4096), (183 / 1024)⟩ : Rectangle).Covered :=
  globalBox1622 globalRepelling0765

theorem globalCoverNode03230 : (⟨(-4779 / 4096), (-2389 / 2048), (365 / 2048), (183 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (731 / 4096) globalCoverNode03228 globalCoverNode03229

theorem globalCoverNode03231 : (⟨(-1195 / 1024), (-2389 / 2048), (365 / 2048), (183 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-4779 / 4096) globalCoverNode03227 globalCoverNode03230

theorem globalCoverNode03232 : (⟨(-1195 / 1024), (-2389 / 2048), (91 / 512), (183 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (365 / 2048) globalCoverNode03226 globalCoverNode03231

theorem globalCoverNode03233 : (⟨(-2389 / 2048), (-597 / 512), (91 / 512), (365 / 2048)⟩ : Rectangle).Covered :=
  globalBox1623 globalRepelling0766

theorem globalCoverNode03234 : (⟨(-2389 / 2048), (-4777 / 4096), (365 / 2048), (731 / 4096)⟩ : Rectangle).Covered :=
  globalBox1624 globalRepelling0767

theorem globalCoverNode03235 : (⟨(-2389 / 2048), (-4777 / 4096), (731 / 4096), (183 / 1024)⟩ : Rectangle).Covered :=
  globalBox1625 globalRepelling0768

theorem globalCoverNode03236 : (⟨(-2389 / 2048), (-4777 / 4096), (365 / 2048), (183 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (731 / 4096) globalCoverNode03234 globalCoverNode03235

theorem globalCoverNode03237 : (⟨(-4777 / 4096), (-597 / 512), (365 / 2048), (731 / 4096)⟩ : Rectangle).Covered :=
  globalBox1626 globalRepelling0769

theorem globalCoverNode03238 : (⟨(-4777 / 4096), (-597 / 512), (731 / 4096), (183 / 1024)⟩ : Rectangle).Covered :=
  globalBox1627 globalRepelling0770

theorem globalCoverNode03239 : (⟨(-4777 / 4096), (-597 / 512), (365 / 2048), (183 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (731 / 4096) globalCoverNode03237 globalCoverNode03238

theorem globalCoverNode03240 : (⟨(-2389 / 2048), (-597 / 512), (365 / 2048), (183 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-4777 / 4096) globalCoverNode03236 globalCoverNode03239

theorem globalCoverNode03241 : (⟨(-2389 / 2048), (-597 / 512), (91 / 512), (183 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (365 / 2048) globalCoverNode03233 globalCoverNode03240

theorem globalCoverNode03242 : (⟨(-1195 / 1024), (-597 / 512), (91 / 512), (183 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-2389 / 2048) globalCoverNode03232 globalCoverNode03241

theorem globalCoverNode03243 : (⟨(-1195 / 1024), (-4779 / 4096), (183 / 1024), (367 / 2048)⟩ : Rectangle).Covered :=
  globalBox1628

theorem globalCoverNode03244 : (⟨(-4779 / 4096), (-9557 / 8192), (183 / 1024), (1465 / 8192)⟩ : Rectangle).Covered :=
  globalBox1629 globalEscape0797

theorem globalCoverNode03245 : (⟨(-4779 / 4096), (-9557 / 8192), (1465 / 8192), (733 / 4096)⟩ : Rectangle).Covered :=
  globalBox1630 globalEscape0798

theorem globalCoverNode03246 : (⟨(-4779 / 4096), (-9557 / 8192), (183 / 1024), (733 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1465 / 8192) globalCoverNode03244 globalCoverNode03245

theorem globalCoverNode03247 : (⟨(-9557 / 8192), (-2389 / 2048), (183 / 1024), (1465 / 8192)⟩ : Rectangle).Covered :=
  globalBox1631 globalEscape0799

theorem globalCoverNode03248 : (⟨(-9557 / 8192), (-2389 / 2048), (1465 / 8192), (733 / 4096)⟩ : Rectangle).Covered :=
  globalBox1632 globalEscape0800

theorem globalCoverNode03249 : (⟨(-9557 / 8192), (-2389 / 2048), (183 / 1024), (733 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1465 / 8192) globalCoverNode03247 globalCoverNode03248

theorem globalCoverNode03250 : (⟨(-4779 / 4096), (-2389 / 2048), (183 / 1024), (733 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-9557 / 8192) globalCoverNode03246 globalCoverNode03249

theorem globalCoverNode03251 : (⟨(-4779 / 4096), (-19115 / 16384), (733 / 4096), (1467 / 8192)⟩ : Rectangle).Covered :=
  globalBox1633 globalEscape0801

theorem globalCoverNode03252 : (⟨(-19115 / 16384), (-9557 / 8192), (733 / 4096), (1467 / 8192)⟩ : Rectangle).Covered :=
  globalBox1634 globalEscape0802

theorem globalCoverNode03253 : (⟨(-4779 / 4096), (-9557 / 8192), (733 / 4096), (1467 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-19115 / 16384) globalCoverNode03251 globalCoverNode03252

theorem globalCoverNode03254 : (⟨(-4779 / 4096), (-19115 / 16384), (1467 / 8192), (367 / 2048)⟩ : Rectangle).Covered :=
  globalBox1635 globalEscape0803

theorem globalCoverNode03255 : (⟨(-19115 / 16384), (-9557 / 8192), (1467 / 8192), (367 / 2048)⟩ : Rectangle).Covered :=
  globalBox1636 globalEscape0804

theorem globalCoverNode03256 : (⟨(-4779 / 4096), (-9557 / 8192), (1467 / 8192), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-19115 / 16384) globalCoverNode03254 globalCoverNode03255

theorem globalCoverNode03257 : (⟨(-4779 / 4096), (-9557 / 8192), (733 / 4096), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1467 / 8192) globalCoverNode03253 globalCoverNode03256

theorem globalCoverNode03258 : (⟨(-9557 / 8192), (-2389 / 2048), (733 / 4096), (1467 / 8192)⟩ : Rectangle).Covered :=
  globalBox1637 globalEscape0805

theorem globalCoverNode03259 : (⟨(-9557 / 8192), (-19113 / 16384), (1467 / 8192), (367 / 2048)⟩ : Rectangle).Covered :=
  globalBox1638 globalEscape0806

theorem globalCoverNode03260 : (⟨(-19113 / 16384), (-2389 / 2048), (1467 / 8192), (367 / 2048)⟩ : Rectangle).Covered :=
  globalBox1639 globalEscape0807

theorem globalCoverNode03261 : (⟨(-9557 / 8192), (-2389 / 2048), (1467 / 8192), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-19113 / 16384) globalCoverNode03259 globalCoverNode03260

theorem globalCoverNode03262 : (⟨(-9557 / 8192), (-2389 / 2048), (733 / 4096), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1467 / 8192) globalCoverNode03258 globalCoverNode03261

theorem globalCoverNode03263 : (⟨(-4779 / 4096), (-2389 / 2048), (733 / 4096), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-9557 / 8192) globalCoverNode03257 globalCoverNode03262

theorem globalCoverNode03264 : (⟨(-4779 / 4096), (-2389 / 2048), (183 / 1024), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (733 / 4096) globalCoverNode03250 globalCoverNode03263

theorem globalCoverNode03265 : (⟨(-1195 / 1024), (-2389 / 2048), (183 / 1024), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-4779 / 4096) globalCoverNode03243 globalCoverNode03264

theorem globalCoverNode03266 : (⟨(-1195 / 1024), (-4779 / 4096), (367 / 2048), (23 / 128)⟩ : Rectangle).Covered :=
  globalBox1640

theorem globalCoverNode03267 : (⟨(-4779 / 4096), (-9557 / 8192), (367 / 2048), (1469 / 8192)⟩ : Rectangle).Covered :=
  globalBox1641 globalRepelling0771

theorem globalCoverNode03268 : (⟨(-4779 / 4096), (-9557 / 8192), (1469 / 8192), (735 / 4096)⟩ : Rectangle).Covered :=
  globalBox1642 globalRepelling0772

theorem globalCoverNode03269 : (⟨(-4779 / 4096), (-9557 / 8192), (367 / 2048), (735 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1469 / 8192) globalCoverNode03267 globalCoverNode03268

theorem globalCoverNode03270 : (⟨(-9557 / 8192), (-2389 / 2048), (367 / 2048), (1469 / 8192)⟩ : Rectangle).Covered :=
  globalBox1643 globalRepelling0773

theorem globalCoverNode03271 : (⟨(-9557 / 8192), (-2389 / 2048), (1469 / 8192), (735 / 4096)⟩ : Rectangle).Covered :=
  globalBox1644 globalRepelling0774

theorem globalCoverNode03272 : (⟨(-9557 / 8192), (-2389 / 2048), (367 / 2048), (735 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1469 / 8192) globalCoverNode03270 globalCoverNode03271

theorem globalCoverNode03273 : (⟨(-4779 / 4096), (-2389 / 2048), (367 / 2048), (735 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-9557 / 8192) globalCoverNode03269 globalCoverNode03272

theorem globalCoverNode03274 : (⟨(-4779 / 4096), (-2389 / 2048), (735 / 4096), (23 / 128)⟩ : Rectangle).Covered :=
  globalBox1645 globalRepelling0775

theorem globalCoverNode03275 : (⟨(-4779 / 4096), (-2389 / 2048), (367 / 2048), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (735 / 4096) globalCoverNode03273 globalCoverNode03274

theorem globalCoverNode03276 : (⟨(-1195 / 1024), (-2389 / 2048), (367 / 2048), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-4779 / 4096) globalCoverNode03266 globalCoverNode03275

theorem globalCoverNode03277 : (⟨(-1195 / 1024), (-2389 / 2048), (183 / 1024), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (367 / 2048) globalCoverNode03265 globalCoverNode03276

theorem globalCoverNode03278 : (⟨(-2389 / 2048), (-9555 / 8192), (183 / 1024), (1465 / 8192)⟩ : Rectangle).Covered :=
  globalBox1646 globalEscape0808

theorem globalCoverNode03279 : (⟨(-2389 / 2048), (-9555 / 8192), (1465 / 8192), (733 / 4096)⟩ : Rectangle).Covered :=
  globalBox1647 globalEscape0809

theorem globalCoverNode03280 : (⟨(-2389 / 2048), (-9555 / 8192), (183 / 1024), (733 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1465 / 8192) globalCoverNode03278 globalCoverNode03279

theorem globalCoverNode03281 : (⟨(-9555 / 8192), (-4777 / 4096), (183 / 1024), (1465 / 8192)⟩ : Rectangle).Covered :=
  globalBox1648 globalEscape0810

theorem globalCoverNode03282 : (⟨(-9555 / 8192), (-4777 / 4096), (1465 / 8192), (733 / 4096)⟩ : Rectangle).Covered :=
  globalBox1649 globalEscape0811

theorem globalCoverNode03283 : (⟨(-9555 / 8192), (-4777 / 4096), (183 / 1024), (733 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1465 / 8192) globalCoverNode03281 globalCoverNode03282

theorem globalCoverNode03284 : (⟨(-2389 / 2048), (-4777 / 4096), (183 / 1024), (733 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-9555 / 8192) globalCoverNode03280 globalCoverNode03283

theorem globalCoverNode03285 : (⟨(-2389 / 2048), (-9555 / 8192), (733 / 4096), (1467 / 8192)⟩ : Rectangle).Covered :=
  globalBox1650 globalEscape0812

theorem globalCoverNode03286 : (⟨(-2389 / 2048), (-19111 / 16384), (1467 / 8192), (367 / 2048)⟩ : Rectangle).Covered :=
  globalBox1651 globalEscape0813

theorem globalCoverNode03287 : (⟨(-19111 / 16384), (-9555 / 8192), (1467 / 8192), (367 / 2048)⟩ : Rectangle).Covered :=
  globalBox1652 globalEscape0814

theorem globalCoverNode03288 : (⟨(-2389 / 2048), (-9555 / 8192), (1467 / 8192), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-19111 / 16384) globalCoverNode03286 globalCoverNode03287

theorem globalCoverNode03289 : (⟨(-2389 / 2048), (-9555 / 8192), (733 / 4096), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1467 / 8192) globalCoverNode03285 globalCoverNode03288

theorem globalCoverNode03290 : (⟨(-9555 / 8192), (-4777 / 4096), (733 / 4096), (1467 / 8192)⟩ : Rectangle).Covered :=
  globalBox1653 globalEscape0815

theorem globalCoverNode03291 : (⟨(-9555 / 8192), (-19109 / 16384), (1467 / 8192), (367 / 2048)⟩ : Rectangle).Covered :=
  globalBox1654 globalEscape0816

theorem globalCoverNode03292 : (⟨(-19109 / 16384), (-4777 / 4096), (1467 / 8192), (367 / 2048)⟩ : Rectangle).Covered :=
  globalBox1655 globalEscape0817

theorem globalCoverNode03293 : (⟨(-9555 / 8192), (-4777 / 4096), (1467 / 8192), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-19109 / 16384) globalCoverNode03291 globalCoverNode03292

theorem globalCoverNode03294 : (⟨(-9555 / 8192), (-4777 / 4096), (733 / 4096), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1467 / 8192) globalCoverNode03290 globalCoverNode03293

theorem globalCoverNode03295 : (⟨(-2389 / 2048), (-4777 / 4096), (733 / 4096), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-9555 / 8192) globalCoverNode03289 globalCoverNode03294

theorem globalCoverNode03296 : (⟨(-2389 / 2048), (-4777 / 4096), (183 / 1024), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (733 / 4096) globalCoverNode03284 globalCoverNode03295

theorem globalCoverNode03297 : (⟨(-4777 / 4096), (-9553 / 8192), (183 / 1024), (1465 / 8192)⟩ : Rectangle).Covered :=
  globalBox1656 globalEscape0818

theorem globalCoverNode03298 : (⟨(-4777 / 4096), (-9553 / 8192), (1465 / 8192), (733 / 4096)⟩ : Rectangle).Covered :=
  globalBox1657 globalEscape0819

theorem globalCoverNode03299 : (⟨(-4777 / 4096), (-9553 / 8192), (183 / 1024), (733 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1465 / 8192) globalCoverNode03297 globalCoverNode03298

theorem globalCoverNode03300 : (⟨(-9553 / 8192), (-597 / 512), (183 / 1024), (1465 / 8192)⟩ : Rectangle).Covered :=
  globalBox1658 globalEscape0820

theorem globalCoverNode03301 : (⟨(-9553 / 8192), (-597 / 512), (1465 / 8192), (733 / 4096)⟩ : Rectangle).Covered :=
  globalBox1659 globalEscape0821

theorem globalCoverNode03302 : (⟨(-9553 / 8192), (-597 / 512), (183 / 1024), (733 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1465 / 8192) globalCoverNode03300 globalCoverNode03301

theorem globalCoverNode03303 : (⟨(-4777 / 4096), (-597 / 512), (183 / 1024), (733 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-9553 / 8192) globalCoverNode03299 globalCoverNode03302

theorem globalCoverNode03304 : (⟨(-4777 / 4096), (-9553 / 8192), (733 / 4096), (1467 / 8192)⟩ : Rectangle).Covered :=
  globalBox1660 globalEscape0822

theorem globalCoverNode03305 : (⟨(-4777 / 4096), (-9553 / 8192), (1467 / 8192), (367 / 2048)⟩ : Rectangle).Covered :=
  globalBox1661 globalEscape0823

theorem globalCoverNode03306 : (⟨(-4777 / 4096), (-9553 / 8192), (733 / 4096), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1467 / 8192) globalCoverNode03304 globalCoverNode03305

theorem globalCoverNode03307 : (⟨(-9553 / 8192), (-597 / 512), (733 / 4096), (1467 / 8192)⟩ : Rectangle).Covered :=
  globalBox1662 globalEscape0824

theorem globalCoverNode03308 : (⟨(-9553 / 8192), (-597 / 512), (1467 / 8192), (367 / 2048)⟩ : Rectangle).Covered :=
  globalBox1663 globalEscape0825

theorem globalCoverNode03309 : (⟨(-9553 / 8192), (-597 / 512), (733 / 4096), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1467 / 8192) globalCoverNode03307 globalCoverNode03308

theorem globalCoverNode03310 : (⟨(-4777 / 4096), (-597 / 512), (733 / 4096), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-9553 / 8192) globalCoverNode03306 globalCoverNode03309

theorem globalCoverNode03311 : (⟨(-4777 / 4096), (-597 / 512), (183 / 1024), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (733 / 4096) globalCoverNode03303 globalCoverNode03310

theorem globalCoverNode03312 : (⟨(-2389 / 2048), (-597 / 512), (183 / 1024), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-4777 / 4096) globalCoverNode03296 globalCoverNode03311

theorem globalCoverNode03313 : (⟨(-2389 / 2048), (-9555 / 8192), (367 / 2048), (1469 / 8192)⟩ : Rectangle).Covered :=
  globalBox1664 globalRepelling0776

theorem globalCoverNode03314 : (⟨(-2389 / 2048), (-9555 / 8192), (1469 / 8192), (735 / 4096)⟩ : Rectangle).Covered :=
  globalBox1665 globalRepelling0777

theorem globalCoverNode03315 : (⟨(-2389 / 2048), (-9555 / 8192), (367 / 2048), (735 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1469 / 8192) globalCoverNode03313 globalCoverNode03314

theorem globalCoverNode03316 : (⟨(-9555 / 8192), (-4777 / 4096), (367 / 2048), (1469 / 8192)⟩ : Rectangle).Covered :=
  globalBox1666 globalRepelling0778

theorem globalCoverNode03317 : (⟨(-9555 / 8192), (-4777 / 4096), (1469 / 8192), (735 / 4096)⟩ : Rectangle).Covered :=
  globalBox1667 globalRepelling0779

theorem globalCoverNode03318 : (⟨(-9555 / 8192), (-4777 / 4096), (367 / 2048), (735 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1469 / 8192) globalCoverNode03316 globalCoverNode03317

theorem globalCoverNode03319 : (⟨(-2389 / 2048), (-4777 / 4096), (367 / 2048), (735 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-9555 / 8192) globalCoverNode03315 globalCoverNode03318

theorem globalCoverNode03320 : (⟨(-2389 / 2048), (-4777 / 4096), (735 / 4096), (23 / 128)⟩ : Rectangle).Covered :=
  globalBox1668 globalRepelling0780

theorem globalCoverNode03321 : (⟨(-2389 / 2048), (-4777 / 4096), (367 / 2048), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (735 / 4096) globalCoverNode03319 globalCoverNode03320

theorem globalCoverNode03322 : (⟨(-4777 / 4096), (-9553 / 8192), (367 / 2048), (1469 / 8192)⟩ : Rectangle).Covered :=
  globalBox1669 globalRepelling0781

theorem globalCoverNode03323 : (⟨(-4777 / 4096), (-9553 / 8192), (1469 / 8192), (735 / 4096)⟩ : Rectangle).Covered :=
  globalBox1670 globalRepelling0782

theorem globalCoverNode03324 : (⟨(-4777 / 4096), (-9553 / 8192), (367 / 2048), (735 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1469 / 8192) globalCoverNode03322 globalCoverNode03323

theorem globalCoverNode03325 : (⟨(-9553 / 8192), (-597 / 512), (367 / 2048), (1469 / 8192)⟩ : Rectangle).Covered :=
  globalBox1671 globalRepelling0783

theorem globalCoverNode03326 : (⟨(-9553 / 8192), (-597 / 512), (1469 / 8192), (735 / 4096)⟩ : Rectangle).Covered :=
  globalBox1672 globalRepelling0784

theorem globalCoverNode03327 : (⟨(-9553 / 8192), (-597 / 512), (367 / 2048), (735 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1469 / 8192) globalCoverNode03325 globalCoverNode03326

end Submission.Obl.characteristic_ray_cover_second_quadrant.GlobalParameterCover
