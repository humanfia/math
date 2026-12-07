import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_second_quadrant.GlobalCoverGlue007

open Submission.Obl.relative_characteristic_wake
open Submission.Obl.localized_attachment_neutral_data

namespace Submission.Obl.characteristic_ray_cover_second_quadrant.GlobalParameterCover

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalCoverNode02048 : (⟨(-469 / 256), (-117 / 64), (1 / 128), (3 / 256)⟩ : Rectangle).Covered :=
  globalBox1027 globalRepelling0504

theorem globalCoverNode02049 : (⟨(-469 / 256), (-117 / 64), (3 / 256), (1 / 64)⟩ : Rectangle).Covered :=
  globalBox1028 globalRepelling0505

theorem globalCoverNode02050 : (⟨(-469 / 256), (-117 / 64), (1 / 128), (1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 256) globalCoverNode02048 globalCoverNode02049

theorem globalCoverNode02051 : (⟨(-235 / 128), (-117 / 64), (1 / 128), (1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-469 / 256) globalCoverNode02047 globalCoverNode02050

theorem globalCoverNode02052 : (⟨(-235 / 128), (-117 / 64), 0, (1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 128) globalCoverNode02044 globalCoverNode02051

theorem globalCoverNode02053 : (⟨(-59 / 32), (-117 / 64), 0, (1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-235 / 128) globalCoverNode02037 globalCoverNode02052

theorem globalCoverNode02054 : (⟨(-59 / 32), (-471 / 256), (1 / 64), (5 / 256)⟩ : Rectangle).Covered :=
  globalBox1029 globalEscape0486

theorem globalCoverNode02055 : (⟨(-59 / 32), (-471 / 256), (5 / 256), (3 / 128)⟩ : Rectangle).Covered :=
  globalBox1030 globalEscape0487

theorem globalCoverNode02056 : (⟨(-59 / 32), (-471 / 256), (1 / 64), (3 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (5 / 256) globalCoverNode02054 globalCoverNode02055

theorem globalCoverNode02057 : (⟨(-471 / 256), (-235 / 128), (1 / 64), (5 / 256)⟩ : Rectangle).Covered :=
  globalBox1031 globalEscape0488

theorem globalCoverNode02058 : (⟨(-471 / 256), (-235 / 128), (5 / 256), (3 / 128)⟩ : Rectangle).Covered :=
  globalBox1032 globalEscape0489

theorem globalCoverNode02059 : (⟨(-471 / 256), (-235 / 128), (1 / 64), (3 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (5 / 256) globalCoverNode02057 globalCoverNode02058

theorem globalCoverNode02060 : (⟨(-59 / 32), (-235 / 128), (1 / 64), (3 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-471 / 256) globalCoverNode02056 globalCoverNode02059

theorem globalCoverNode02061 : (⟨(-59 / 32), (-235 / 128), (3 / 128), (1 / 32)⟩ : Rectangle).Covered :=
  globalBox1033 globalEscape0490

theorem globalCoverNode02062 : (⟨(-59 / 32), (-235 / 128), (1 / 64), (1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 128) globalCoverNode02060 globalCoverNode02061

theorem globalCoverNode02063 : (⟨(-235 / 128), (-469 / 256), (1 / 64), (5 / 256)⟩ : Rectangle).Covered :=
  globalBox1034 globalEscape0491

theorem globalCoverNode02064 : (⟨(-235 / 128), (-469 / 256), (5 / 256), (3 / 128)⟩ : Rectangle).Covered :=
  globalBox1035 globalEscape0492

theorem globalCoverNode02065 : (⟨(-235 / 128), (-469 / 256), (1 / 64), (3 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (5 / 256) globalCoverNode02063 globalCoverNode02064

theorem globalCoverNode02066 : (⟨(-469 / 256), (-117 / 64), (1 / 64), (5 / 256)⟩ : Rectangle).Covered :=
  globalBox1036 globalEscape0493

theorem globalCoverNode02067 : (⟨(-469 / 256), (-117 / 64), (5 / 256), (3 / 128)⟩ : Rectangle).Covered :=
  globalBox1037 globalEscape0494

theorem globalCoverNode02068 : (⟨(-469 / 256), (-117 / 64), (1 / 64), (3 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (5 / 256) globalCoverNode02066 globalCoverNode02067

theorem globalCoverNode02069 : (⟨(-235 / 128), (-117 / 64), (1 / 64), (3 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-469 / 256) globalCoverNode02065 globalCoverNode02068

theorem globalCoverNode02070 : (⟨(-235 / 128), (-117 / 64), (3 / 128), (1 / 32)⟩ : Rectangle).Covered :=
  globalBox1038 globalEscape0495

theorem globalCoverNode02071 : (⟨(-235 / 128), (-117 / 64), (1 / 64), (1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 128) globalCoverNode02069 globalCoverNode02070

theorem globalCoverNode02072 : (⟨(-59 / 32), (-117 / 64), (1 / 64), (1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-235 / 128) globalCoverNode02062 globalCoverNode02071

theorem globalCoverNode02073 : (⟨(-59 / 32), (-117 / 64), 0, (1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 64) globalCoverNode02053 globalCoverNode02072

theorem globalCoverNode02074 : (⟨(-117 / 64), (-233 / 128), 0, (1 / 128)⟩ : Rectangle).Covered :=
  globalBox1039 globalRepelling0506

theorem globalCoverNode02075 : (⟨(-117 / 64), (-233 / 128), (1 / 128), (1 / 64)⟩ : Rectangle).Covered :=
  globalBox1040 globalRepelling0507

theorem globalCoverNode02076 : (⟨(-117 / 64), (-233 / 128), 0, (1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 128) globalCoverNode02074 globalCoverNode02075

theorem globalCoverNode02077 : (⟨(-233 / 128), (-29 / 16), 0, (1 / 128)⟩ : Rectangle).Covered :=
  globalBox1041 globalRepelling0508

theorem globalCoverNode02078 : (⟨(-233 / 128), (-29 / 16), (1 / 128), (1 / 64)⟩ : Rectangle).Covered :=
  globalBox1042 globalRepelling0509

theorem globalCoverNode02079 : (⟨(-233 / 128), (-29 / 16), 0, (1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 128) globalCoverNode02077 globalCoverNode02078

theorem globalCoverNode02080 : (⟨(-117 / 64), (-29 / 16), 0, (1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-233 / 128) globalCoverNode02076 globalCoverNode02079

theorem globalCoverNode02081 : (⟨(-117 / 64), (-233 / 128), (1 / 64), (3 / 128)⟩ : Rectangle).Covered :=
  globalBox1043 globalRepelling0510

theorem globalCoverNode02082 : (⟨(-117 / 64), (-233 / 128), (3 / 128), (1 / 32)⟩ : Rectangle).Covered :=
  globalBox1044 globalRepelling0511

theorem globalCoverNode02083 : (⟨(-117 / 64), (-233 / 128), (1 / 64), (1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 128) globalCoverNode02081 globalCoverNode02082

theorem globalCoverNode02084 : (⟨(-233 / 128), (-29 / 16), (1 / 64), (3 / 128)⟩ : Rectangle).Covered :=
  globalBox1045 globalRepelling0512

theorem globalCoverNode02085 : (⟨(-233 / 128), (-29 / 16), (3 / 128), (1 / 32)⟩ : Rectangle).Covered :=
  globalBox1046 globalRepelling0513

theorem globalCoverNode02086 : (⟨(-233 / 128), (-29 / 16), (1 / 64), (1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 128) globalCoverNode02084 globalCoverNode02085

theorem globalCoverNode02087 : (⟨(-117 / 64), (-29 / 16), (1 / 64), (1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-233 / 128) globalCoverNode02083 globalCoverNode02086

theorem globalCoverNode02088 : (⟨(-117 / 64), (-29 / 16), 0, (1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 64) globalCoverNode02080 globalCoverNode02087

theorem globalCoverNode02089 : (⟨(-59 / 32), (-29 / 16), 0, (1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-117 / 64) globalCoverNode02073 globalCoverNode02088

theorem globalCoverNode02090 : (⟨(-59 / 32), (-235 / 128), (1 / 32), (5 / 128)⟩ : Rectangle).Covered :=
  globalBox1047 globalEscape0496

theorem globalCoverNode02091 : (⟨(-59 / 32), (-235 / 128), (5 / 128), (3 / 64)⟩ : Rectangle).Covered :=
  globalBox1048 globalEscape0497

theorem globalCoverNode02092 : (⟨(-59 / 32), (-235 / 128), (1 / 32), (3 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (5 / 128) globalCoverNode02090 globalCoverNode02091

theorem globalCoverNode02093 : (⟨(-235 / 128), (-117 / 64), (1 / 32), (5 / 128)⟩ : Rectangle).Covered :=
  globalBox1049 globalEscape0498

theorem globalCoverNode02094 : (⟨(-235 / 128), (-117 / 64), (5 / 128), (3 / 64)⟩ : Rectangle).Covered :=
  globalBox1050 globalEscape0499

theorem globalCoverNode02095 : (⟨(-235 / 128), (-117 / 64), (1 / 32), (3 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (5 / 128) globalCoverNode02093 globalCoverNode02094

theorem globalCoverNode02096 : (⟨(-59 / 32), (-117 / 64), (1 / 32), (3 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-235 / 128) globalCoverNode02092 globalCoverNode02095

theorem globalCoverNode02097 : (⟨(-59 / 32), (-117 / 64), (3 / 64), (1 / 16)⟩ : Rectangle).Covered :=
  globalBox1051 globalEscape0500

theorem globalCoverNode02098 : (⟨(-59 / 32), (-117 / 64), (1 / 32), (1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 64) globalCoverNode02096 globalCoverNode02097

theorem globalCoverNode02099 : (⟨(-117 / 64), (-29 / 16), (1 / 32), (3 / 64)⟩ : Rectangle).Covered :=
  globalBox1052 globalRepelling0514

theorem globalCoverNode02100 : (⟨(-117 / 64), (-29 / 16), (3 / 64), (1 / 16)⟩ : Rectangle).Covered :=
  globalBox1053 globalEscape0501

theorem globalCoverNode02101 : (⟨(-117 / 64), (-29 / 16), (1 / 32), (1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 64) globalCoverNode02099 globalCoverNode02100

theorem globalCoverNode02102 : (⟨(-59 / 32), (-29 / 16), (1 / 32), (1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-117 / 64) globalCoverNode02098 globalCoverNode02101

theorem globalCoverNode02103 : (⟨(-59 / 32), (-29 / 16), 0, (1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 32) globalCoverNode02089 globalCoverNode02102

theorem globalCoverNode02104 : (⟨(-15 / 8), (-29 / 16), 0, (1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-59 / 32) globalCoverNode01968 globalCoverNode02103

theorem globalCoverNode02105 : (⟨(-15 / 8), (-119 / 64), (1 / 16), (3 / 32)⟩ : Rectangle).Covered :=
  globalBox1054 globalEscape0502

theorem globalCoverNode02106 : (⟨(-119 / 64), (-59 / 32), (1 / 16), (3 / 32)⟩ : Rectangle).Covered :=
  globalBox1055 globalEscape0503

theorem globalCoverNode02107 : (⟨(-15 / 8), (-59 / 32), (1 / 16), (3 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-119 / 64) globalCoverNode02105 globalCoverNode02106

theorem globalCoverNode02108 : (⟨(-15 / 8), (-59 / 32), (3 / 32), (1 / 8)⟩ : Rectangle).Covered :=
  globalBox1056 globalEscape0504

theorem globalCoverNode02109 : (⟨(-15 / 8), (-59 / 32), (1 / 16), (1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 32) globalCoverNode02107 globalCoverNode02108

theorem globalCoverNode02110 : (⟨(-59 / 32), (-117 / 64), (1 / 16), (3 / 32)⟩ : Rectangle).Covered :=
  globalBox1057 globalEscape0505

theorem globalCoverNode02111 : (⟨(-117 / 64), (-29 / 16), (1 / 16), (3 / 32)⟩ : Rectangle).Covered :=
  globalBox1058 globalEscape0506

theorem globalCoverNode02112 : (⟨(-59 / 32), (-29 / 16), (1 / 16), (3 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-117 / 64) globalCoverNode02110 globalCoverNode02111

theorem globalCoverNode02113 : (⟨(-59 / 32), (-29 / 16), (3 / 32), (1 / 8)⟩ : Rectangle).Covered :=
  globalBox1059 globalEscape0507

theorem globalCoverNode02114 : (⟨(-59 / 32), (-29 / 16), (1 / 16), (1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 32) globalCoverNode02112 globalCoverNode02113

theorem globalCoverNode02115 : (⟨(-15 / 8), (-29 / 16), (1 / 16), (1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-59 / 32) globalCoverNode02109 globalCoverNode02114

theorem globalCoverNode02116 : (⟨(-15 / 8), (-29 / 16), 0, (1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 16) globalCoverNode02104 globalCoverNode02115

theorem globalCoverNode02117 : (⟨(-29 / 16), (-115 / 64), 0, (1 / 64)⟩ : Rectangle).Covered :=
  globalBox1060 globalRepelling0515

theorem globalCoverNode02118 : (⟨(-29 / 16), (-115 / 64), (1 / 64), (1 / 32)⟩ : Rectangle).Covered :=
  globalBox1061 globalRepelling0516

theorem globalCoverNode02119 : (⟨(-29 / 16), (-115 / 64), 0, (1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 64) globalCoverNode02117 globalCoverNode02118

theorem globalCoverNode02120 : (⟨(-115 / 64), (-57 / 32), 0, (1 / 64)⟩ : Rectangle).Covered :=
  globalBox1062 globalRepelling0517

theorem globalCoverNode02121 : (⟨(-115 / 64), (-57 / 32), (1 / 64), (1 / 32)⟩ : Rectangle).Covered :=
  globalBox1063 globalRepelling0518

theorem globalCoverNode02122 : (⟨(-115 / 64), (-57 / 32), 0, (1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 64) globalCoverNode02120 globalCoverNode02121

theorem globalCoverNode02123 : (⟨(-29 / 16), (-57 / 32), 0, (1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-115 / 64) globalCoverNode02119 globalCoverNode02122

theorem globalCoverNode02124 : (⟨(-29 / 16), (-57 / 32), (1 / 32), (1 / 16)⟩ : Rectangle).Covered :=
  globalBox1064 globalRepelling0519

theorem globalCoverNode02125 : (⟨(-29 / 16), (-57 / 32), 0, (1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 32) globalCoverNode02123 globalCoverNode02124

theorem globalCoverNode02126 : (⟨(-57 / 32), (-7 / 4), 0, (1 / 32)⟩ : Rectangle).Covered :=
  globalBox1065 globalRepelling0520

theorem globalCoverNode02127 : (⟨(-57 / 32), (-7 / 4), (1 / 32), (1 / 16)⟩ : Rectangle).Covered :=
  globalBox1066 globalRepelling0521

theorem globalCoverNode02128 : (⟨(-57 / 32), (-7 / 4), 0, (1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 32) globalCoverNode02126 globalCoverNode02127

theorem globalCoverNode02129 : (⟨(-29 / 16), (-7 / 4), 0, (1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-57 / 32) globalCoverNode02125 globalCoverNode02128

theorem globalCoverNode02130 : (⟨(-29 / 16), (-57 / 32), (1 / 16), (3 / 32)⟩ : Rectangle).Covered :=
  globalBox1067 globalRepelling0522

theorem globalCoverNode02131 : (⟨(-29 / 16), (-57 / 32), (3 / 32), (1 / 8)⟩ : Rectangle).Covered :=
  globalBox1068 globalEscape0508

theorem globalCoverNode02132 : (⟨(-29 / 16), (-57 / 32), (1 / 16), (1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 32) globalCoverNode02130 globalCoverNode02131

theorem globalCoverNode02133 : (⟨(-57 / 32), (-7 / 4), (1 / 16), (3 / 32)⟩ : Rectangle).Covered :=
  globalBox1069 globalRepelling0523

theorem globalCoverNode02134 : (⟨(-57 / 32), (-7 / 4), (3 / 32), (1 / 8)⟩ : Rectangle).Covered :=
  globalBox1070 globalEscape0509

theorem globalCoverNode02135 : (⟨(-57 / 32), (-7 / 4), (1 / 16), (1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 32) globalCoverNode02133 globalCoverNode02134

theorem globalCoverNode02136 : (⟨(-29 / 16), (-7 / 4), (1 / 16), (1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-57 / 32) globalCoverNode02132 globalCoverNode02135

theorem globalCoverNode02137 : (⟨(-29 / 16), (-7 / 4), 0, (1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 16) globalCoverNode02129 globalCoverNode02136

theorem globalCoverNode02138 : (⟨(-15 / 8), (-7 / 4), 0, (1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-29 / 16) globalCoverNode02116 globalCoverNode02137

theorem globalCoverNode02139 : (⟨(-15 / 8), (-29 / 16), (1 / 8), (3 / 16)⟩ : Rectangle).Covered :=
  globalBox1071 globalEscape0510

theorem globalCoverNode02140 : (⟨(-15 / 8), (-29 / 16), (3 / 16), (1 / 4)⟩ : Rectangle).Covered :=
  globalBox1072 globalEscape0511

theorem globalCoverNode02141 : (⟨(-15 / 8), (-29 / 16), (1 / 8), (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 16) globalCoverNode02139 globalCoverNode02140

theorem globalCoverNode02142 : (⟨(-29 / 16), (-7 / 4), (1 / 8), (3 / 16)⟩ : Rectangle).Covered :=
  globalBox1073 globalRepelling0524

theorem globalCoverNode02143 : (⟨(-29 / 16), (-7 / 4), (3 / 16), (1 / 4)⟩ : Rectangle).Covered :=
  globalBox1074 globalEscape0512

theorem globalCoverNode02144 : (⟨(-29 / 16), (-7 / 4), (1 / 8), (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 16) globalCoverNode02142 globalCoverNode02143

theorem globalCoverNode02145 : (⟨(-15 / 8), (-7 / 4), (1 / 8), (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-29 / 16) globalCoverNode02141 globalCoverNode02144

theorem globalCoverNode02146 : (⟨(-15 / 8), (-7 / 4), 0, (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 8) globalCoverNode02138 globalCoverNode02145

theorem globalCoverNode02147 : (⟨-2, (-7 / 4), 0, (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-15 / 8) globalCoverNode01655 globalCoverNode02146

theorem globalCoverNode02148 : (⟨-2, (-15 / 8), (1 / 4), (1 / 2)⟩ : Rectangle).Covered :=
  globalBox1075 globalEscape0513

theorem globalCoverNode02149 : (⟨(-15 / 8), (-7 / 4), (1 / 4), (3 / 8)⟩ : Rectangle).Covered :=
  globalBox1076 globalEscape0514

theorem globalCoverNode02150 : (⟨(-15 / 8), (-7 / 4), (3 / 8), (1 / 2)⟩ : Rectangle).Covered :=
  globalBox1077 globalEscape0515

theorem globalCoverNode02151 : (⟨(-15 / 8), (-7 / 4), (1 / 4), (1 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 8) globalCoverNode02149 globalCoverNode02150

theorem globalCoverNode02152 : (⟨-2, (-7 / 4), (1 / 4), (1 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-15 / 8) globalCoverNode02148 globalCoverNode02151

theorem globalCoverNode02153 : (⟨-2, (-7 / 4), 0, (1 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 4) globalCoverNode02147 globalCoverNode02152

theorem globalCoverNode02154 : (⟨(-7 / 4), (-55 / 32), 0, (1 / 32)⟩ : Rectangle).Covered :=
  globalBox1078 globalRepelling0525

theorem globalCoverNode02155 : (⟨(-7 / 4), (-55 / 32), (1 / 32), (1 / 16)⟩ : Rectangle).Covered :=
  globalBox1079 globalRepelling0526

theorem globalCoverNode02156 : (⟨(-7 / 4), (-55 / 32), 0, (1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 32) globalCoverNode02154 globalCoverNode02155

theorem globalCoverNode02157 : (⟨(-55 / 32), (-27 / 16), 0, (1 / 32)⟩ : Rectangle).Covered :=
  globalBox1080 globalRepelling0527

theorem globalCoverNode02158 : (⟨(-55 / 32), (-27 / 16), (1 / 32), (1 / 16)⟩ : Rectangle).Covered :=
  globalBox1081 globalRepelling0528

theorem globalCoverNode02159 : (⟨(-55 / 32), (-27 / 16), 0, (1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 32) globalCoverNode02157 globalCoverNode02158

theorem globalCoverNode02160 : (⟨(-7 / 4), (-27 / 16), 0, (1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-55 / 32) globalCoverNode02156 globalCoverNode02159

theorem globalCoverNode02161 : (⟨(-7 / 4), (-27 / 16), (1 / 16), (1 / 8)⟩ : Rectangle).Covered :=
  globalBox1082 globalRepelling0529

theorem globalCoverNode02162 : (⟨(-7 / 4), (-27 / 16), 0, (1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 16) globalCoverNode02160 globalCoverNode02161

theorem globalCoverNode02163 : (⟨(-27 / 16), (-53 / 32), 0, (1 / 32)⟩ : Rectangle).Covered :=
  globalBox1083 globalRepelling0530

theorem globalCoverNode02164 : (⟨(-27 / 16), (-53 / 32), (1 / 32), (1 / 16)⟩ : Rectangle).Covered :=
  globalBox1084 globalRepelling0531

theorem globalCoverNode02165 : (⟨(-27 / 16), (-53 / 32), 0, (1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 32) globalCoverNode02163 globalCoverNode02164

theorem globalCoverNode02166 : (⟨(-53 / 32), (-105 / 64), 0, (1 / 64)⟩ : Rectangle).Covered :=
  globalBox1085 globalRepelling0532

theorem globalCoverNode02167 : (⟨(-53 / 32), (-105 / 64), (1 / 64), (1 / 32)⟩ : Rectangle).Covered :=
  globalBox1086 globalRepelling0533

theorem globalCoverNode02168 : (⟨(-53 / 32), (-105 / 64), 0, (1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 64) globalCoverNode02166 globalCoverNode02167

theorem globalCoverNode02169 : (⟨(-105 / 64), (-13 / 8), 0, (1 / 64)⟩ : Rectangle).Covered :=
  globalBox1087 globalRepelling0534

theorem globalCoverNode02170 : (⟨(-105 / 64), (-13 / 8), (1 / 64), (1 / 32)⟩ : Rectangle).Covered :=
  globalBox1088 globalRepelling0535

theorem globalCoverNode02171 : (⟨(-105 / 64), (-13 / 8), 0, (1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 64) globalCoverNode02169 globalCoverNode02170

theorem globalCoverNode02172 : (⟨(-53 / 32), (-13 / 8), 0, (1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-105 / 64) globalCoverNode02168 globalCoverNode02171

theorem globalCoverNode02173 : (⟨(-53 / 32), (-13 / 8), (1 / 32), (1 / 16)⟩ : Rectangle).Covered :=
  globalBox1089 globalRepelling0536

theorem globalCoverNode02174 : (⟨(-53 / 32), (-13 / 8), 0, (1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 32) globalCoverNode02172 globalCoverNode02173

theorem globalCoverNode02175 : (⟨(-27 / 16), (-13 / 8), 0, (1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-53 / 32) globalCoverNode02165 globalCoverNode02174

theorem globalCoverNode02176 : (⟨(-27 / 16), (-13 / 8), (1 / 16), (1 / 8)⟩ : Rectangle).Covered :=
  globalBox1090 globalRepelling0537

theorem globalCoverNode02177 : (⟨(-27 / 16), (-13 / 8), 0, (1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 16) globalCoverNode02175 globalCoverNode02176

theorem globalCoverNode02178 : (⟨(-7 / 4), (-13 / 8), 0, (1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-27 / 16) globalCoverNode02162 globalCoverNode02177

theorem globalCoverNode02179 : (⟨(-7 / 4), (-13 / 8), (1 / 8), (1 / 4)⟩ : Rectangle).Covered :=
  globalBox1091 globalRepelling0538

theorem globalCoverNode02180 : (⟨(-7 / 4), (-13 / 8), 0, (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 8) globalCoverNode02178 globalCoverNode02179

theorem globalCoverNode02181 : (⟨(-13 / 8), (-103 / 64), 0, (1 / 64)⟩ : Rectangle).Covered :=
  globalBox1092 globalRepelling0539

theorem globalCoverNode02182 : (⟨(-13 / 8), (-103 / 64), (1 / 64), (1 / 32)⟩ : Rectangle).Covered :=
  globalBox1093 globalRepelling0540

theorem globalCoverNode02183 : (⟨(-13 / 8), (-103 / 64), 0, (1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 64) globalCoverNode02181 globalCoverNode02182

theorem globalCoverNode02184 : (⟨(-103 / 64), (-51 / 32), 0, (1 / 64)⟩ : Rectangle).Covered :=
  globalBox1094 globalRepelling0541

theorem globalCoverNode02185 : (⟨(-103 / 64), (-51 / 32), (1 / 64), (1 / 32)⟩ : Rectangle).Covered :=
  globalBox1095 globalRepelling0542

theorem globalCoverNode02186 : (⟨(-103 / 64), (-51 / 32), 0, (1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 64) globalCoverNode02184 globalCoverNode02185

theorem globalCoverNode02187 : (⟨(-13 / 8), (-51 / 32), 0, (1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-103 / 64) globalCoverNode02183 globalCoverNode02186

theorem globalCoverNode02188 : (⟨(-13 / 8), (-51 / 32), (1 / 32), (1 / 16)⟩ : Rectangle).Covered :=
  globalBox1096 globalRepelling0543

theorem globalCoverNode02189 : (⟨(-13 / 8), (-51 / 32), 0, (1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 32) globalCoverNode02187 globalCoverNode02188

theorem globalCoverNode02190 : (⟨(-51 / 32), (-25 / 16), 0, (1 / 32)⟩ : Rectangle).Covered :=
  globalBox1097 globalRepelling0544

theorem globalCoverNode02191 : (⟨(-51 / 32), (-25 / 16), (1 / 32), (1 / 16)⟩ : Rectangle).Covered :=
  globalBox1098 globalRepelling0545

theorem globalCoverNode02192 : (⟨(-51 / 32), (-25 / 16), 0, (1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 32) globalCoverNode02190 globalCoverNode02191

theorem globalCoverNode02193 : (⟨(-13 / 8), (-25 / 16), 0, (1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-51 / 32) globalCoverNode02189 globalCoverNode02192

theorem globalCoverNode02194 : (⟨(-13 / 8), (-25 / 16), (1 / 16), (1 / 8)⟩ : Rectangle).Covered :=
  globalBox1099 globalRepelling0546

theorem globalCoverNode02195 : (⟨(-13 / 8), (-25 / 16), 0, (1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 16) globalCoverNode02193 globalCoverNode02194

theorem globalCoverNode02196 : (⟨(-25 / 16), (-49 / 32), 0, (1 / 32)⟩ : Rectangle).Covered :=
  globalBox1100 globalRepelling0547

theorem globalCoverNode02197 : (⟨(-25 / 16), (-49 / 32), (1 / 32), (1 / 16)⟩ : Rectangle).Covered :=
  globalBox1101 globalRepelling0548

theorem globalCoverNode02198 : (⟨(-25 / 16), (-49 / 32), 0, (1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 32) globalCoverNode02196 globalCoverNode02197

theorem globalCoverNode02199 : (⟨(-49 / 32), (-3 / 2), 0, (1 / 32)⟩ : Rectangle).Covered :=
  globalBox1102 globalRepelling0549

theorem globalCoverNode02200 : (⟨(-49 / 32), (-3 / 2), (1 / 32), (1 / 16)⟩ : Rectangle).Covered :=
  globalBox1103 globalRepelling0550

theorem globalCoverNode02201 : (⟨(-49 / 32), (-3 / 2), 0, (1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 32) globalCoverNode02199 globalCoverNode02200

theorem globalCoverNode02202 : (⟨(-25 / 16), (-3 / 2), 0, (1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-49 / 32) globalCoverNode02198 globalCoverNode02201

theorem globalCoverNode02203 : (⟨(-25 / 16), (-3 / 2), (1 / 16), (1 / 8)⟩ : Rectangle).Covered :=
  globalBox1104 globalRepelling0551

theorem globalCoverNode02204 : (⟨(-25 / 16), (-3 / 2), 0, (1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 16) globalCoverNode02202 globalCoverNode02203

theorem globalCoverNode02205 : (⟨(-13 / 8), (-3 / 2), 0, (1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-25 / 16) globalCoverNode02195 globalCoverNode02204

theorem globalCoverNode02206 : (⟨(-13 / 8), (-25 / 16), (1 / 8), (3 / 16)⟩ : Rectangle).Covered :=
  globalBox1105 globalRepelling0552

theorem globalCoverNode02207 : (⟨(-13 / 8), (-25 / 16), (3 / 16), (1 / 4)⟩ : Rectangle).Covered :=
  globalBox1106 globalRepelling0553

theorem globalCoverNode02208 : (⟨(-13 / 8), (-25 / 16), (1 / 8), (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 16) globalCoverNode02206 globalCoverNode02207

theorem globalCoverNode02209 : (⟨(-25 / 16), (-3 / 2), (1 / 8), (3 / 16)⟩ : Rectangle).Covered :=
  globalBox1107 globalRepelling0554

theorem globalCoverNode02210 : (⟨(-25 / 16), (-49 / 32), (3 / 16), (1 / 4)⟩ : Rectangle).Covered :=
  globalBox1108 globalEscape0516

theorem globalCoverNode02211 : (⟨(-49 / 32), (-3 / 2), (3 / 16), (7 / 32)⟩ : Rectangle).Covered :=
  globalBox1109 globalEscape0517

theorem globalCoverNode02212 : (⟨(-49 / 32), (-3 / 2), (7 / 32), (1 / 4)⟩ : Rectangle).Covered :=
  globalBox1110 globalEscape0518

theorem globalCoverNode02213 : (⟨(-49 / 32), (-3 / 2), (3 / 16), (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7 / 32) globalCoverNode02211 globalCoverNode02212

theorem globalCoverNode02214 : (⟨(-25 / 16), (-3 / 2), (3 / 16), (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-49 / 32) globalCoverNode02210 globalCoverNode02213

theorem globalCoverNode02215 : (⟨(-25 / 16), (-3 / 2), (1 / 8), (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 16) globalCoverNode02209 globalCoverNode02214

theorem globalCoverNode02216 : (⟨(-13 / 8), (-3 / 2), (1 / 8), (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-25 / 16) globalCoverNode02208 globalCoverNode02215

theorem globalCoverNode02217 : (⟨(-13 / 8), (-3 / 2), 0, (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 8) globalCoverNode02205 globalCoverNode02216

theorem globalCoverNode02218 : (⟨(-7 / 4), (-3 / 2), 0, (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-13 / 8) globalCoverNode02180 globalCoverNode02217

theorem globalCoverNode02219 : (⟨(-7 / 4), (-27 / 16), (1 / 4), (3 / 8)⟩ : Rectangle).Covered :=
  globalBox1111 globalEscape0519

theorem globalCoverNode02220 : (⟨(-27 / 16), (-13 / 8), (1 / 4), (3 / 8)⟩ : Rectangle).Covered :=
  globalBox1112 globalEscape0520

theorem globalCoverNode02221 : (⟨(-7 / 4), (-13 / 8), (1 / 4), (3 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-27 / 16) globalCoverNode02219 globalCoverNode02220

theorem globalCoverNode02222 : (⟨(-7 / 4), (-13 / 8), (3 / 8), (1 / 2)⟩ : Rectangle).Covered :=
  globalBox1113 globalEscape0521

theorem globalCoverNode02223 : (⟨(-7 / 4), (-13 / 8), (1 / 4), (1 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 8) globalCoverNode02221 globalCoverNode02222

theorem globalCoverNode02224 : (⟨(-13 / 8), (-25 / 16), (1 / 4), (3 / 8)⟩ : Rectangle).Covered :=
  globalBox1114 globalEscape0522

theorem globalCoverNode02225 : (⟨(-25 / 16), (-3 / 2), (1 / 4), (3 / 8)⟩ : Rectangle).Covered :=
  globalBox1115 globalEscape0523

theorem globalCoverNode02226 : (⟨(-13 / 8), (-3 / 2), (1 / 4), (3 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-25 / 16) globalCoverNode02224 globalCoverNode02225

theorem globalCoverNode02227 : (⟨(-13 / 8), (-3 / 2), (3 / 8), (1 / 2)⟩ : Rectangle).Covered :=
  globalBox1116 globalEscape0524

theorem globalCoverNode02228 : (⟨(-13 / 8), (-3 / 2), (1 / 4), (1 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 8) globalCoverNode02226 globalCoverNode02227

theorem globalCoverNode02229 : (⟨(-7 / 4), (-3 / 2), (1 / 4), (1 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-13 / 8) globalCoverNode02223 globalCoverNode02228

theorem globalCoverNode02230 : (⟨(-7 / 4), (-3 / 2), 0, (1 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 4) globalCoverNode02218 globalCoverNode02229

theorem globalCoverNode02231 : (⟨-2, (-3 / 2), 0, (1 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-7 / 4) globalCoverNode02153 globalCoverNode02230

theorem globalCoverNode02232 : (⟨-2, (-7 / 4), (1 / 2), 1⟩ : Rectangle).Covered :=
  globalBox1117 globalEscape0525

theorem globalCoverNode02233 : (⟨(-7 / 4), (-3 / 2), (1 / 2), (3 / 4)⟩ : Rectangle).Covered :=
  globalBox1118 globalEscape0526

theorem globalCoverNode02234 : (⟨(-7 / 4), (-3 / 2), (3 / 4), 1⟩ : Rectangle).Covered :=
  globalBox1119 globalEscape0527

theorem globalCoverNode02235 : (⟨(-7 / 4), (-3 / 2), (1 / 2), 1⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 4) globalCoverNode02233 globalCoverNode02234

theorem globalCoverNode02236 : (⟨-2, (-3 / 2), (1 / 2), 1⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-7 / 4) globalCoverNode02232 globalCoverNode02235

theorem globalCoverNode02237 : (⟨-2, (-3 / 2), 0, 1⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 2) globalCoverNode02231 globalCoverNode02236

theorem globalCoverNode02238 : (⟨(-3 / 2), (-23 / 16), 0, (1 / 16)⟩ : Rectangle).Covered :=
  globalBox1120 globalRepelling0555

theorem globalCoverNode02239 : (⟨(-3 / 2), (-23 / 16), (1 / 16), (1 / 8)⟩ : Rectangle).Covered :=
  globalBox1121 globalRepelling0556

theorem globalCoverNode02240 : (⟨(-3 / 2), (-23 / 16), 0, (1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 16) globalCoverNode02238 globalCoverNode02239

theorem globalCoverNode02241 : (⟨(-23 / 16), (-11 / 8), 0, (1 / 16)⟩ : Rectangle).Covered :=
  globalBox1122 globalRepelling0557

theorem globalCoverNode02242 : (⟨(-23 / 16), (-11 / 8), (1 / 16), (1 / 8)⟩ : Rectangle).Covered :=
  globalBox1123 globalRepelling0558

theorem globalCoverNode02243 : (⟨(-23 / 16), (-11 / 8), 0, (1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 16) globalCoverNode02241 globalCoverNode02242

theorem globalCoverNode02244 : (⟨(-3 / 2), (-11 / 8), 0, (1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-23 / 16) globalCoverNode02240 globalCoverNode02243

theorem globalCoverNode02245 : (⟨(-3 / 2), (-47 / 32), (1 / 8), (5 / 32)⟩ : Rectangle).Covered :=
  globalBox1124 globalRepelling0559

theorem globalCoverNode02246 : (⟨(-3 / 2), (-47 / 32), (5 / 32), (3 / 16)⟩ : Rectangle).Covered :=
  globalBox1125 globalEscape0528

theorem globalCoverNode02247 : (⟨(-3 / 2), (-47 / 32), (1 / 8), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (5 / 32) globalCoverNode02245 globalCoverNode02246

theorem globalCoverNode02248 : (⟨(-47 / 32), (-23 / 16), (1 / 8), (5 / 32)⟩ : Rectangle).Covered :=
  globalBox1126 globalRepelling0560

theorem globalCoverNode02249 : (⟨(-47 / 32), (-23 / 16), (5 / 32), (3 / 16)⟩ : Rectangle).Covered :=
  globalBox1127 globalRepelling0561

theorem globalCoverNode02250 : (⟨(-47 / 32), (-23 / 16), (1 / 8), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (5 / 32) globalCoverNode02248 globalCoverNode02249

theorem globalCoverNode02251 : (⟨(-3 / 2), (-23 / 16), (1 / 8), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-47 / 32) globalCoverNode02247 globalCoverNode02250

theorem globalCoverNode02252 : (⟨(-3 / 2), (-47 / 32), (3 / 16), (7 / 32)⟩ : Rectangle).Covered :=
  globalBox1128 globalEscape0529

theorem globalCoverNode02253 : (⟨(-3 / 2), (-47 / 32), (7 / 32), (1 / 4)⟩ : Rectangle).Covered :=
  globalBox1129 globalEscape0530

theorem globalCoverNode02254 : (⟨(-3 / 2), (-47 / 32), (3 / 16), (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7 / 32) globalCoverNode02252 globalCoverNode02253

theorem globalCoverNode02255 : (⟨(-47 / 32), (-23 / 16), (3 / 16), (7 / 32)⟩ : Rectangle).Covered :=
  globalBox1130 globalEscape0531

theorem globalCoverNode02256 : (⟨(-47 / 32), (-23 / 16), (7 / 32), (1 / 4)⟩ : Rectangle).Covered :=
  globalBox1131 globalEscape0532

theorem globalCoverNode02257 : (⟨(-47 / 32), (-23 / 16), (3 / 16), (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7 / 32) globalCoverNode02255 globalCoverNode02256

theorem globalCoverNode02258 : (⟨(-3 / 2), (-23 / 16), (3 / 16), (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-47 / 32) globalCoverNode02254 globalCoverNode02257

theorem globalCoverNode02259 : (⟨(-3 / 2), (-23 / 16), (1 / 8), (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 16) globalCoverNode02251 globalCoverNode02258

theorem globalCoverNode02260 : (⟨(-23 / 16), (-45 / 32), (1 / 8), (5 / 32)⟩ : Rectangle).Covered :=
  globalBox1132 globalRepelling0562

theorem globalCoverNode02261 : (⟨(-23 / 16), (-45 / 32), (5 / 32), (3 / 16)⟩ : Rectangle).Covered :=
  globalBox1133 globalRepelling0563

theorem globalCoverNode02262 : (⟨(-23 / 16), (-45 / 32), (1 / 8), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (5 / 32) globalCoverNode02260 globalCoverNode02261

theorem globalCoverNode02263 : (⟨(-45 / 32), (-11 / 8), (1 / 8), (5 / 32)⟩ : Rectangle).Covered :=
  globalBox1134 globalRepelling0564

theorem globalCoverNode02264 : (⟨(-45 / 32), (-89 / 64), (5 / 32), (11 / 64)⟩ : Rectangle).Covered :=
  globalBox1135 globalEscape0533

theorem globalCoverNode02265 : (⟨(-45 / 32), (-89 / 64), (11 / 64), (3 / 16)⟩ : Rectangle).Covered :=
  globalBox1136 globalEscape0534

theorem globalCoverNode02266 : (⟨(-45 / 32), (-89 / 64), (5 / 32), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (11 / 64) globalCoverNode02264 globalCoverNode02265

theorem globalCoverNode02267 : (⟨(-89 / 64), (-11 / 8), (5 / 32), (11 / 64)⟩ : Rectangle).Covered :=
  globalBox1137 globalEscape0535

theorem globalCoverNode02268 : (⟨(-89 / 64), (-11 / 8), (11 / 64), (3 / 16)⟩ : Rectangle).Covered :=
  globalBox1138 globalEscape0536

theorem globalCoverNode02269 : (⟨(-89 / 64), (-11 / 8), (5 / 32), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (11 / 64) globalCoverNode02267 globalCoverNode02268

theorem globalCoverNode02270 : (⟨(-45 / 32), (-11 / 8), (5 / 32), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-89 / 64) globalCoverNode02266 globalCoverNode02269

theorem globalCoverNode02271 : (⟨(-45 / 32), (-11 / 8), (1 / 8), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (5 / 32) globalCoverNode02263 globalCoverNode02270

theorem globalCoverNode02272 : (⟨(-23 / 16), (-11 / 8), (1 / 8), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-45 / 32) globalCoverNode02262 globalCoverNode02271

theorem globalCoverNode02273 : (⟨(-23 / 16), (-45 / 32), (3 / 16), (7 / 32)⟩ : Rectangle).Covered :=
  globalBox1139 globalEscape0537

theorem globalCoverNode02274 : (⟨(-23 / 16), (-45 / 32), (7 / 32), (1 / 4)⟩ : Rectangle).Covered :=
  globalBox1140 globalEscape0538

theorem globalCoverNode02275 : (⟨(-23 / 16), (-45 / 32), (3 / 16), (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7 / 32) globalCoverNode02273 globalCoverNode02274

theorem globalCoverNode02276 : (⟨(-45 / 32), (-89 / 64), (3 / 16), (7 / 32)⟩ : Rectangle).Covered :=
  globalBox1141 globalEscape0539

theorem globalCoverNode02277 : (⟨(-89 / 64), (-11 / 8), (3 / 16), (7 / 32)⟩ : Rectangle).Covered :=
  globalBox1142 globalEscape0540

theorem globalCoverNode02278 : (⟨(-45 / 32), (-11 / 8), (3 / 16), (7 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-89 / 64) globalCoverNode02276 globalCoverNode02277

theorem globalCoverNode02279 : (⟨(-45 / 32), (-11 / 8), (7 / 32), (1 / 4)⟩ : Rectangle).Covered :=
  globalBox1143 globalEscape0541

theorem globalCoverNode02280 : (⟨(-45 / 32), (-11 / 8), (3 / 16), (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7 / 32) globalCoverNode02278 globalCoverNode02279

theorem globalCoverNode02281 : (⟨(-23 / 16), (-11 / 8), (3 / 16), (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-45 / 32) globalCoverNode02275 globalCoverNode02280

theorem globalCoverNode02282 : (⟨(-23 / 16), (-11 / 8), (1 / 8), (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 16) globalCoverNode02272 globalCoverNode02281

theorem globalCoverNode02283 : (⟨(-3 / 2), (-11 / 8), (1 / 8), (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-23 / 16) globalCoverNode02259 globalCoverNode02282

theorem globalCoverNode02284 : (⟨(-3 / 2), (-11 / 8), 0, (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 8) globalCoverNode02244 globalCoverNode02283

theorem globalCoverNode02285 : (⟨(-11 / 8), (-21 / 16), 0, (1 / 16)⟩ : Rectangle).Covered :=
  globalBox1144 globalRepelling0565

theorem globalCoverNode02286 : (⟨(-11 / 8), (-43 / 32), (1 / 16), (3 / 32)⟩ : Rectangle).Covered :=
  globalBox1145 globalRepelling0566

theorem globalCoverNode02287 : (⟨(-11 / 8), (-43 / 32), (3 / 32), (1 / 8)⟩ : Rectangle).Covered :=
  globalBox1146 globalRepelling0567

theorem globalCoverNode02288 : (⟨(-11 / 8), (-43 / 32), (1 / 16), (1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 32) globalCoverNode02286 globalCoverNode02287

theorem globalCoverNode02289 : (⟨(-43 / 32), (-21 / 16), (1 / 16), (3 / 32)⟩ : Rectangle).Covered :=
  globalBox1147 globalRepelling0568

theorem globalCoverNode02290 : (⟨(-43 / 32), (-21 / 16), (3 / 32), (1 / 8)⟩ : Rectangle).Covered :=
  globalBox1148 globalRepelling0569

theorem globalCoverNode02291 : (⟨(-43 / 32), (-21 / 16), (1 / 16), (1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 32) globalCoverNode02289 globalCoverNode02290

theorem globalCoverNode02292 : (⟨(-11 / 8), (-21 / 16), (1 / 16), (1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-43 / 32) globalCoverNode02288 globalCoverNode02291

theorem globalCoverNode02293 : (⟨(-11 / 8), (-21 / 16), 0, (1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 16) globalCoverNode02285 globalCoverNode02292

theorem globalCoverNode02294 : (⟨(-21 / 16), (-5 / 4), 0, (1 / 16)⟩ : Rectangle).Covered :=
  globalBox1149 globalRepelling0570

theorem globalCoverNode02295 : (⟨(-21 / 16), (-41 / 32), (1 / 16), (3 / 32)⟩ : Rectangle).Covered :=
  globalBox1150 globalRepelling0571

theorem globalCoverNode02296 : (⟨(-21 / 16), (-41 / 32), (3 / 32), (1 / 8)⟩ : Rectangle).Covered :=
  globalBox1151 globalRepelling0572

theorem globalCoverNode02297 : (⟨(-21 / 16), (-41 / 32), (1 / 16), (1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 32) globalCoverNode02295 globalCoverNode02296

theorem globalCoverNode02298 : (⟨(-41 / 32), (-5 / 4), (1 / 16), (3 / 32)⟩ : Rectangle).Covered :=
  globalBox1152 globalRepelling0573

theorem globalCoverNode02299 : (⟨(-41 / 32), (-5 / 4), (3 / 32), (1 / 8)⟩ : Rectangle).Covered :=
  globalBox1153 globalRepelling0574

theorem globalCoverNode02300 : (⟨(-41 / 32), (-5 / 4), (1 / 16), (1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 32) globalCoverNode02298 globalCoverNode02299

theorem globalCoverNode02301 : (⟨(-21 / 16), (-5 / 4), (1 / 16), (1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-41 / 32) globalCoverNode02297 globalCoverNode02300

theorem globalCoverNode02302 : (⟨(-21 / 16), (-5 / 4), 0, (1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 16) globalCoverNode02294 globalCoverNode02301

theorem globalCoverNode02303 : (⟨(-11 / 8), (-5 / 4), 0, (1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-21 / 16) globalCoverNode02293 globalCoverNode02302

end Submission.Obl.characteristic_ray_cover_second_quadrant.GlobalParameterCover
