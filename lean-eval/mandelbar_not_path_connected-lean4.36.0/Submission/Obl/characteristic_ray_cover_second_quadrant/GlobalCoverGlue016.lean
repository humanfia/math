import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_second_quadrant.GlobalCoverGlue015

open Submission.Obl.relative_characteristic_wake
open Submission.Obl.localized_attachment_neutral_data

namespace Submission.Obl.characteristic_ray_cover_second_quadrant.GlobalParameterCover

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalCoverNode04096 : (⟨(-2359 / 2048), (-1179 / 1024), (375 / 2048), (47 / 256)⟩ : Rectangle).Covered :=
  globalBox2055 globalEscape1046

theorem globalCoverNode04097 : (⟨(-2359 / 2048), (-1179 / 1024), (187 / 1024), (47 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (375 / 2048) globalCoverNode04095 globalCoverNode04096

theorem globalCoverNode04098 : (⟨(-295 / 256), (-1179 / 1024), (187 / 1024), (47 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-2359 / 2048) globalCoverNode04094 globalCoverNode04097

theorem globalCoverNode04099 : (⟨(-295 / 256), (-1179 / 1024), (93 / 512), (47 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (187 / 1024) globalCoverNode04091 globalCoverNode04098

theorem globalCoverNode04100 : (⟨(-1179 / 1024), (-589 / 512), (93 / 512), (187 / 1024)⟩ : Rectangle).Covered :=
  globalBox2056 globalRepelling0943

theorem globalCoverNode04101 : (⟨(-1179 / 1024), (-2357 / 2048), (187 / 1024), (375 / 2048)⟩ : Rectangle).Covered :=
  globalBox2057 globalEscape1047

theorem globalCoverNode04102 : (⟨(-1179 / 1024), (-2357 / 2048), (375 / 2048), (47 / 256)⟩ : Rectangle).Covered :=
  globalBox2058 globalEscape1048

theorem globalCoverNode04103 : (⟨(-1179 / 1024), (-2357 / 2048), (187 / 1024), (47 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (375 / 2048) globalCoverNode04101 globalCoverNode04102

theorem globalCoverNode04104 : (⟨(-2357 / 2048), (-589 / 512), (187 / 1024), (375 / 2048)⟩ : Rectangle).Covered :=
  globalBox2059 globalEscape1049

theorem globalCoverNode04105 : (⟨(-2357 / 2048), (-589 / 512), (375 / 2048), (47 / 256)⟩ : Rectangle).Covered :=
  globalBox2060 globalEscape1050

theorem globalCoverNode04106 : (⟨(-2357 / 2048), (-589 / 512), (187 / 1024), (47 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (375 / 2048) globalCoverNode04104 globalCoverNode04105

theorem globalCoverNode04107 : (⟨(-1179 / 1024), (-589 / 512), (187 / 1024), (47 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-2357 / 2048) globalCoverNode04103 globalCoverNode04106

theorem globalCoverNode04108 : (⟨(-1179 / 1024), (-589 / 512), (93 / 512), (47 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (187 / 1024) globalCoverNode04100 globalCoverNode04107

theorem globalCoverNode04109 : (⟨(-295 / 256), (-589 / 512), (93 / 512), (47 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1179 / 1024) globalCoverNode04099 globalCoverNode04108

theorem globalCoverNode04110 : (⟨(-295 / 256), (-589 / 512), (23 / 128), (47 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (93 / 512) globalCoverNode04084 globalCoverNode04109

theorem globalCoverNode04111 : (⟨(-589 / 512), (-147 / 128), (23 / 128), (93 / 512)⟩ : Rectangle).Covered :=
  globalBox2061 globalRepelling0944

theorem globalCoverNode04112 : (⟨(-589 / 512), (-1177 / 1024), (93 / 512), (187 / 1024)⟩ : Rectangle).Covered :=
  globalBox2062 globalRepelling0945

theorem globalCoverNode04113 : (⟨(-589 / 512), (-2355 / 2048), (187 / 1024), (375 / 2048)⟩ : Rectangle).Covered :=
  globalBox2063 globalEscape1051

theorem globalCoverNode04114 : (⟨(-589 / 512), (-2355 / 2048), (375 / 2048), (47 / 256)⟩ : Rectangle).Covered :=
  globalBox2064 globalEscape1052

theorem globalCoverNode04115 : (⟨(-589 / 512), (-2355 / 2048), (187 / 1024), (47 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (375 / 2048) globalCoverNode04113 globalCoverNode04114

theorem globalCoverNode04116 : (⟨(-2355 / 2048), (-1177 / 1024), (187 / 1024), (375 / 2048)⟩ : Rectangle).Covered :=
  globalBox2065 globalEscape1053

theorem globalCoverNode04117 : (⟨(-2355 / 2048), (-1177 / 1024), (375 / 2048), (47 / 256)⟩ : Rectangle).Covered :=
  globalBox2066 globalEscape1054

theorem globalCoverNode04118 : (⟨(-2355 / 2048), (-1177 / 1024), (187 / 1024), (47 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (375 / 2048) globalCoverNode04116 globalCoverNode04117

theorem globalCoverNode04119 : (⟨(-589 / 512), (-1177 / 1024), (187 / 1024), (47 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-2355 / 2048) globalCoverNode04115 globalCoverNode04118

theorem globalCoverNode04120 : (⟨(-589 / 512), (-1177 / 1024), (93 / 512), (47 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (187 / 1024) globalCoverNode04112 globalCoverNode04119

theorem globalCoverNode04121 : (⟨(-1177 / 1024), (-147 / 128), (93 / 512), (187 / 1024)⟩ : Rectangle).Covered :=
  globalBox2067 globalRepelling0946

theorem globalCoverNode04122 : (⟨(-1177 / 1024), (-147 / 128), (187 / 1024), (47 / 256)⟩ : Rectangle).Covered :=
  globalBox2068 globalRepelling0947

theorem globalCoverNode04123 : (⟨(-1177 / 1024), (-147 / 128), (93 / 512), (47 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (187 / 1024) globalCoverNode04121 globalCoverNode04122

theorem globalCoverNode04124 : (⟨(-589 / 512), (-147 / 128), (93 / 512), (47 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1177 / 1024) globalCoverNode04120 globalCoverNode04123

theorem globalCoverNode04125 : (⟨(-589 / 512), (-147 / 128), (23 / 128), (47 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (93 / 512) globalCoverNode04111 globalCoverNode04124

theorem globalCoverNode04126 : (⟨(-295 / 256), (-147 / 128), (23 / 128), (47 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-589 / 512) globalCoverNode04110 globalCoverNode04125

theorem globalCoverNode04127 : (⟨(-295 / 256), (-2359 / 2048), (47 / 256), (189 / 1024)⟩ : Rectangle).Covered :=
  globalBox2069 globalEscape1055

theorem globalCoverNode04128 : (⟨(-2359 / 2048), (-1179 / 1024), (47 / 256), (189 / 1024)⟩ : Rectangle).Covered :=
  globalBox2070 globalEscape1056

theorem globalCoverNode04129 : (⟨(-295 / 256), (-1179 / 1024), (47 / 256), (189 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-2359 / 2048) globalCoverNode04127 globalCoverNode04128

theorem globalCoverNode04130 : (⟨(-295 / 256), (-2359 / 2048), (189 / 1024), (95 / 512)⟩ : Rectangle).Covered :=
  globalBox2071 globalEscape1057

theorem globalCoverNode04131 : (⟨(-2359 / 2048), (-1179 / 1024), (189 / 1024), (95 / 512)⟩ : Rectangle).Covered :=
  globalBox2072 globalEscape1058

theorem globalCoverNode04132 : (⟨(-295 / 256), (-1179 / 1024), (189 / 1024), (95 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-2359 / 2048) globalCoverNode04130 globalCoverNode04131

theorem globalCoverNode04133 : (⟨(-295 / 256), (-1179 / 1024), (47 / 256), (95 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (189 / 1024) globalCoverNode04129 globalCoverNode04132

theorem globalCoverNode04134 : (⟨(-1179 / 1024), (-2357 / 2048), (47 / 256), (189 / 1024)⟩ : Rectangle).Covered :=
  globalBox2073 globalEscape1059

theorem globalCoverNode04135 : (⟨(-2357 / 2048), (-589 / 512), (47 / 256), (189 / 1024)⟩ : Rectangle).Covered :=
  globalBox2074 globalEscape1060

theorem globalCoverNode04136 : (⟨(-1179 / 1024), (-589 / 512), (47 / 256), (189 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-2357 / 2048) globalCoverNode04134 globalCoverNode04135

theorem globalCoverNode04137 : (⟨(-1179 / 1024), (-2357 / 2048), (189 / 1024), (95 / 512)⟩ : Rectangle).Covered :=
  globalBox2075 globalEscape1061

theorem globalCoverNode04138 : (⟨(-2357 / 2048), (-589 / 512), (189 / 1024), (95 / 512)⟩ : Rectangle).Covered :=
  globalBox2076 globalEscape1062

theorem globalCoverNode04139 : (⟨(-1179 / 1024), (-589 / 512), (189 / 1024), (95 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-2357 / 2048) globalCoverNode04137 globalCoverNode04138

theorem globalCoverNode04140 : (⟨(-1179 / 1024), (-589 / 512), (47 / 256), (95 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (189 / 1024) globalCoverNode04136 globalCoverNode04139

theorem globalCoverNode04141 : (⟨(-295 / 256), (-589 / 512), (47 / 256), (95 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1179 / 1024) globalCoverNode04133 globalCoverNode04140

theorem globalCoverNode04142 : (⟨(-295 / 256), (-2359 / 2048), (95 / 512), (191 / 1024)⟩ : Rectangle).Covered :=
  globalBox2077 globalEscape1063

theorem globalCoverNode04143 : (⟨(-2359 / 2048), (-1179 / 1024), (95 / 512), (191 / 1024)⟩ : Rectangle).Covered :=
  globalBox2078 globalEscape1064

theorem globalCoverNode04144 : (⟨(-295 / 256), (-1179 / 1024), (95 / 512), (191 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-2359 / 2048) globalCoverNode04142 globalCoverNode04143

theorem globalCoverNode04145 : (⟨(-295 / 256), (-1179 / 1024), (191 / 1024), (3 / 16)⟩ : Rectangle).Covered :=
  globalBox2079 globalEscape1065

theorem globalCoverNode04146 : (⟨(-295 / 256), (-1179 / 1024), (95 / 512), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (191 / 1024) globalCoverNode04144 globalCoverNode04145

theorem globalCoverNode04147 : (⟨(-1179 / 1024), (-2357 / 2048), (95 / 512), (191 / 1024)⟩ : Rectangle).Covered :=
  globalBox2080 globalEscape1066

theorem globalCoverNode04148 : (⟨(-2357 / 2048), (-589 / 512), (95 / 512), (191 / 1024)⟩ : Rectangle).Covered :=
  globalBox2081 globalEscape1067

theorem globalCoverNode04149 : (⟨(-1179 / 1024), (-589 / 512), (95 / 512), (191 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-2357 / 2048) globalCoverNode04147 globalCoverNode04148

theorem globalCoverNode04150 : (⟨(-1179 / 1024), (-589 / 512), (191 / 1024), (3 / 16)⟩ : Rectangle).Covered :=
  globalBox2082 globalEscape1068

theorem globalCoverNode04151 : (⟨(-1179 / 1024), (-589 / 512), (95 / 512), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (191 / 1024) globalCoverNode04149 globalCoverNode04150

theorem globalCoverNode04152 : (⟨(-295 / 256), (-589 / 512), (95 / 512), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1179 / 1024) globalCoverNode04146 globalCoverNode04151

theorem globalCoverNode04153 : (⟨(-295 / 256), (-589 / 512), (47 / 256), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (95 / 512) globalCoverNode04141 globalCoverNode04152

theorem globalCoverNode04154 : (⟨(-589 / 512), (-2355 / 2048), (47 / 256), (377 / 2048)⟩ : Rectangle).Covered :=
  globalBox2083 globalEscape1069

theorem globalCoverNode04155 : (⟨(-589 / 512), (-2355 / 2048), (377 / 2048), (189 / 1024)⟩ : Rectangle).Covered :=
  globalBox2084 globalEscape1070

theorem globalCoverNode04156 : (⟨(-589 / 512), (-2355 / 2048), (47 / 256), (189 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (377 / 2048) globalCoverNode04154 globalCoverNode04155

theorem globalCoverNode04157 : (⟨(-2355 / 2048), (-1177 / 1024), (47 / 256), (377 / 2048)⟩ : Rectangle).Covered :=
  globalBox2085 globalEscape1071

theorem globalCoverNode04158 : (⟨(-2355 / 2048), (-1177 / 1024), (377 / 2048), (189 / 1024)⟩ : Rectangle).Covered :=
  globalBox2086 globalEscape1072

theorem globalCoverNode04159 : (⟨(-2355 / 2048), (-1177 / 1024), (47 / 256), (189 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (377 / 2048) globalCoverNode04157 globalCoverNode04158

theorem globalCoverNode04160 : (⟨(-589 / 512), (-1177 / 1024), (47 / 256), (189 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-2355 / 2048) globalCoverNode04156 globalCoverNode04159

theorem globalCoverNode04161 : (⟨(-589 / 512), (-2355 / 2048), (189 / 1024), (95 / 512)⟩ : Rectangle).Covered :=
  globalBox2087 globalEscape1073

theorem globalCoverNode04162 : (⟨(-2355 / 2048), (-1177 / 1024), (189 / 1024), (95 / 512)⟩ : Rectangle).Covered :=
  globalBox2088 globalEscape1074

theorem globalCoverNode04163 : (⟨(-589 / 512), (-1177 / 1024), (189 / 1024), (95 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-2355 / 2048) globalCoverNode04161 globalCoverNode04162

theorem globalCoverNode04164 : (⟨(-589 / 512), (-1177 / 1024), (47 / 256), (95 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (189 / 1024) globalCoverNode04160 globalCoverNode04163

theorem globalCoverNode04165 : (⟨(-1177 / 1024), (-2353 / 2048), (47 / 256), (377 / 2048)⟩ : Rectangle).Covered :=
  globalBox2089 globalEscape1075

theorem globalCoverNode04166 : (⟨(-1177 / 1024), (-2353 / 2048), (377 / 2048), (189 / 1024)⟩ : Rectangle).Covered :=
  globalBox2090 globalEscape1076

theorem globalCoverNode04167 : (⟨(-1177 / 1024), (-2353 / 2048), (47 / 256), (189 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (377 / 2048) globalCoverNode04165 globalCoverNode04166

theorem globalCoverNode04168 : (⟨(-2353 / 2048), (-147 / 128), (47 / 256), (377 / 2048)⟩ : Rectangle).Covered :=
  globalBox2091 globalEscape1077

theorem globalCoverNode04169 : (⟨(-2353 / 2048), (-147 / 128), (377 / 2048), (189 / 1024)⟩ : Rectangle).Covered :=
  globalBox2092 globalEscape1078

theorem globalCoverNode04170 : (⟨(-2353 / 2048), (-147 / 128), (47 / 256), (189 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (377 / 2048) globalCoverNode04168 globalCoverNode04169

theorem globalCoverNode04171 : (⟨(-1177 / 1024), (-147 / 128), (47 / 256), (189 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-2353 / 2048) globalCoverNode04167 globalCoverNode04170

theorem globalCoverNode04172 : (⟨(-1177 / 1024), (-2353 / 2048), (189 / 1024), (95 / 512)⟩ : Rectangle).Covered :=
  globalBox2093 globalEscape1079

theorem globalCoverNode04173 : (⟨(-2353 / 2048), (-147 / 128), (189 / 1024), (95 / 512)⟩ : Rectangle).Covered :=
  globalBox2094 globalEscape1080

theorem globalCoverNode04174 : (⟨(-1177 / 1024), (-147 / 128), (189 / 1024), (95 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-2353 / 2048) globalCoverNode04172 globalCoverNode04173

theorem globalCoverNode04175 : (⟨(-1177 / 1024), (-147 / 128), (47 / 256), (95 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (189 / 1024) globalCoverNode04171 globalCoverNode04174

theorem globalCoverNode04176 : (⟨(-589 / 512), (-147 / 128), (47 / 256), (95 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1177 / 1024) globalCoverNode04164 globalCoverNode04175

theorem globalCoverNode04177 : (⟨(-589 / 512), (-2355 / 2048), (95 / 512), (191 / 1024)⟩ : Rectangle).Covered :=
  globalBox2095 globalEscape1081

theorem globalCoverNode04178 : (⟨(-2355 / 2048), (-1177 / 1024), (95 / 512), (191 / 1024)⟩ : Rectangle).Covered :=
  globalBox2096 globalEscape1082

theorem globalCoverNode04179 : (⟨(-589 / 512), (-1177 / 1024), (95 / 512), (191 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-2355 / 2048) globalCoverNode04177 globalCoverNode04178

theorem globalCoverNode04180 : (⟨(-589 / 512), (-1177 / 1024), (191 / 1024), (3 / 16)⟩ : Rectangle).Covered :=
  globalBox2097 globalEscape1083

theorem globalCoverNode04181 : (⟨(-589 / 512), (-1177 / 1024), (95 / 512), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (191 / 1024) globalCoverNode04179 globalCoverNode04180

theorem globalCoverNode04182 : (⟨(-1177 / 1024), (-2353 / 2048), (95 / 512), (191 / 1024)⟩ : Rectangle).Covered :=
  globalBox2098 globalEscape1084

theorem globalCoverNode04183 : (⟨(-2353 / 2048), (-147 / 128), (95 / 512), (191 / 1024)⟩ : Rectangle).Covered :=
  globalBox2099 globalEscape1085

theorem globalCoverNode04184 : (⟨(-1177 / 1024), (-147 / 128), (95 / 512), (191 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-2353 / 2048) globalCoverNode04182 globalCoverNode04183

theorem globalCoverNode04185 : (⟨(-1177 / 1024), (-147 / 128), (191 / 1024), (3 / 16)⟩ : Rectangle).Covered :=
  globalBox2100 globalEscape1086

theorem globalCoverNode04186 : (⟨(-1177 / 1024), (-147 / 128), (95 / 512), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (191 / 1024) globalCoverNode04184 globalCoverNode04185

theorem globalCoverNode04187 : (⟨(-589 / 512), (-147 / 128), (95 / 512), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1177 / 1024) globalCoverNode04181 globalCoverNode04186

theorem globalCoverNode04188 : (⟨(-589 / 512), (-147 / 128), (47 / 256), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (95 / 512) globalCoverNode04176 globalCoverNode04187

theorem globalCoverNode04189 : (⟨(-295 / 256), (-147 / 128), (47 / 256), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-589 / 512) globalCoverNode04153 globalCoverNode04188

theorem globalCoverNode04190 : (⟨(-295 / 256), (-147 / 128), (23 / 128), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (47 / 256) globalCoverNode04126 globalCoverNode04189

theorem globalCoverNode04191 : (⟨(-37 / 32), (-147 / 128), (23 / 128), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-295 / 256) globalCoverNode04077 globalCoverNode04190

theorem globalCoverNode04192 : (⟨(-37 / 32), (-147 / 128), (11 / 64), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (23 / 128) globalCoverNode03942 globalCoverNode04191

theorem globalCoverNode04193 : (⟨(-147 / 128), (-293 / 256), (11 / 64), (45 / 256)⟩ : Rectangle).Covered :=
  globalBox2101 globalRepelling0948

theorem globalCoverNode04194 : (⟨(-147 / 128), (-293 / 256), (45 / 256), (23 / 128)⟩ : Rectangle).Covered :=
  globalBox2102 globalRepelling0949

theorem globalCoverNode04195 : (⟨(-147 / 128), (-293 / 256), (11 / 64), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (45 / 256) globalCoverNode04193 globalCoverNode04194

theorem globalCoverNode04196 : (⟨(-293 / 256), (-73 / 64), (11 / 64), (45 / 256)⟩ : Rectangle).Covered :=
  globalBox2103 globalRepelling0950

theorem globalCoverNode04197 : (⟨(-293 / 256), (-73 / 64), (45 / 256), (23 / 128)⟩ : Rectangle).Covered :=
  globalBox2104 globalRepelling0951

theorem globalCoverNode04198 : (⟨(-293 / 256), (-73 / 64), (11 / 64), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (45 / 256) globalCoverNode04196 globalCoverNode04197

theorem globalCoverNode04199 : (⟨(-147 / 128), (-73 / 64), (11 / 64), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-293 / 256) globalCoverNode04195 globalCoverNode04198

theorem globalCoverNode04200 : (⟨(-147 / 128), (-587 / 512), (23 / 128), (93 / 512)⟩ : Rectangle).Covered :=
  globalBox2105 globalRepelling0952

theorem globalCoverNode04201 : (⟨(-147 / 128), (-587 / 512), (93 / 512), (47 / 256)⟩ : Rectangle).Covered :=
  globalBox2106 globalRepelling0953

theorem globalCoverNode04202 : (⟨(-147 / 128), (-587 / 512), (23 / 128), (47 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (93 / 512) globalCoverNode04200 globalCoverNode04201

theorem globalCoverNode04203 : (⟨(-587 / 512), (-293 / 256), (23 / 128), (93 / 512)⟩ : Rectangle).Covered :=
  globalBox2107 globalRepelling0954

theorem globalCoverNode04204 : (⟨(-587 / 512), (-293 / 256), (93 / 512), (47 / 256)⟩ : Rectangle).Covered :=
  globalBox2108 globalRepelling0955

theorem globalCoverNode04205 : (⟨(-587 / 512), (-293 / 256), (23 / 128), (47 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (93 / 512) globalCoverNode04203 globalCoverNode04204

theorem globalCoverNode04206 : (⟨(-147 / 128), (-293 / 256), (23 / 128), (47 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-587 / 512) globalCoverNode04202 globalCoverNode04205

theorem globalCoverNode04207 : (⟨(-147 / 128), (-1175 / 1024), (47 / 256), (189 / 1024)⟩ : Rectangle).Covered :=
  globalBox2109 globalRepelling0956

theorem globalCoverNode04208 : (⟨(-147 / 128), (-2351 / 2048), (189 / 1024), (95 / 512)⟩ : Rectangle).Covered :=
  globalBox2110 globalEscape1087

theorem globalCoverNode04209 : (⟨(-2351 / 2048), (-1175 / 1024), (189 / 1024), (95 / 512)⟩ : Rectangle).Covered :=
  globalBox2111 globalEscape1088

theorem globalCoverNode04210 : (⟨(-147 / 128), (-1175 / 1024), (189 / 1024), (95 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-2351 / 2048) globalCoverNode04208 globalCoverNode04209

theorem globalCoverNode04211 : (⟨(-147 / 128), (-1175 / 1024), (47 / 256), (95 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (189 / 1024) globalCoverNode04207 globalCoverNode04210

theorem globalCoverNode04212 : (⟨(-1175 / 1024), (-587 / 512), (47 / 256), (189 / 1024)⟩ : Rectangle).Covered :=
  globalBox2112 globalRepelling0957

theorem globalCoverNode04213 : (⟨(-1175 / 1024), (-587 / 512), (189 / 1024), (95 / 512)⟩ : Rectangle).Covered :=
  globalBox2113 globalRepelling0958

theorem globalCoverNode04214 : (⟨(-1175 / 1024), (-587 / 512), (47 / 256), (95 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (189 / 1024) globalCoverNode04212 globalCoverNode04213

theorem globalCoverNode04215 : (⟨(-147 / 128), (-587 / 512), (47 / 256), (95 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1175 / 1024) globalCoverNode04211 globalCoverNode04214

theorem globalCoverNode04216 : (⟨(-147 / 128), (-2351 / 2048), (95 / 512), (191 / 1024)⟩ : Rectangle).Covered :=
  globalBox2114 globalEscape1089

theorem globalCoverNode04217 : (⟨(-2351 / 2048), (-1175 / 1024), (95 / 512), (191 / 1024)⟩ : Rectangle).Covered :=
  globalBox2115 globalEscape1090

theorem globalCoverNode04218 : (⟨(-147 / 128), (-1175 / 1024), (95 / 512), (191 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-2351 / 2048) globalCoverNode04216 globalCoverNode04217

theorem globalCoverNode04219 : (⟨(-147 / 128), (-1175 / 1024), (191 / 1024), (3 / 16)⟩ : Rectangle).Covered :=
  globalBox2116 globalEscape1091

theorem globalCoverNode04220 : (⟨(-147 / 128), (-1175 / 1024), (95 / 512), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (191 / 1024) globalCoverNode04218 globalCoverNode04219

theorem globalCoverNode04221 : (⟨(-1175 / 1024), (-2349 / 2048), (95 / 512), (191 / 1024)⟩ : Rectangle).Covered :=
  globalBox2117 globalEscape1092

theorem globalCoverNode04222 : (⟨(-2349 / 2048), (-587 / 512), (95 / 512), (191 / 1024)⟩ : Rectangle).Covered :=
  globalBox2118 globalEscape1093

theorem globalCoverNode04223 : (⟨(-1175 / 1024), (-587 / 512), (95 / 512), (191 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-2349 / 2048) globalCoverNode04221 globalCoverNode04222

theorem globalCoverNode04224 : (⟨(-1175 / 1024), (-587 / 512), (191 / 1024), (3 / 16)⟩ : Rectangle).Covered :=
  globalBox2119 globalEscape1094

theorem globalCoverNode04225 : (⟨(-1175 / 1024), (-587 / 512), (95 / 512), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (191 / 1024) globalCoverNode04223 globalCoverNode04224

theorem globalCoverNode04226 : (⟨(-147 / 128), (-587 / 512), (95 / 512), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1175 / 1024) globalCoverNode04220 globalCoverNode04225

theorem globalCoverNode04227 : (⟨(-147 / 128), (-587 / 512), (47 / 256), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (95 / 512) globalCoverNode04215 globalCoverNode04226

theorem globalCoverNode04228 : (⟨(-587 / 512), (-293 / 256), (47 / 256), (95 / 512)⟩ : Rectangle).Covered :=
  globalBox2120 globalRepelling0959

theorem globalCoverNode04229 : (⟨(-587 / 512), (-1173 / 1024), (95 / 512), (191 / 1024)⟩ : Rectangle).Covered :=
  globalBox2121 globalRepelling0960

theorem globalCoverNode04230 : (⟨(-587 / 512), (-1173 / 1024), (191 / 1024), (3 / 16)⟩ : Rectangle).Covered :=
  globalBox2122 globalEscape1095

theorem globalCoverNode04231 : (⟨(-587 / 512), (-1173 / 1024), (95 / 512), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (191 / 1024) globalCoverNode04229 globalCoverNode04230

theorem globalCoverNode04232 : (⟨(-1173 / 1024), (-293 / 256), (95 / 512), (191 / 1024)⟩ : Rectangle).Covered :=
  globalBox2123 globalRepelling0961

theorem globalCoverNode04233 : (⟨(-1173 / 1024), (-293 / 256), (191 / 1024), (3 / 16)⟩ : Rectangle).Covered :=
  globalBox2124 globalEscape1096

theorem globalCoverNode04234 : (⟨(-1173 / 1024), (-293 / 256), (95 / 512), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (191 / 1024) globalCoverNode04232 globalCoverNode04233

theorem globalCoverNode04235 : (⟨(-587 / 512), (-293 / 256), (95 / 512), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1173 / 1024) globalCoverNode04231 globalCoverNode04234

theorem globalCoverNode04236 : (⟨(-587 / 512), (-293 / 256), (47 / 256), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (95 / 512) globalCoverNode04228 globalCoverNode04235

theorem globalCoverNode04237 : (⟨(-147 / 128), (-293 / 256), (47 / 256), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-587 / 512) globalCoverNode04227 globalCoverNode04236

theorem globalCoverNode04238 : (⟨(-147 / 128), (-293 / 256), (23 / 128), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (47 / 256) globalCoverNode04206 globalCoverNode04237

theorem globalCoverNode04239 : (⟨(-293 / 256), (-73 / 64), (23 / 128), (47 / 256)⟩ : Rectangle).Covered :=
  globalBox2125 globalRepelling0962

theorem globalCoverNode04240 : (⟨(-293 / 256), (-585 / 512), (47 / 256), (95 / 512)⟩ : Rectangle).Covered :=
  globalBox2126 globalRepelling0963

theorem globalCoverNode04241 : (⟨(-293 / 256), (-585 / 512), (95 / 512), (3 / 16)⟩ : Rectangle).Covered :=
  globalBox2127 globalRepelling0964

theorem globalCoverNode04242 : (⟨(-293 / 256), (-585 / 512), (47 / 256), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (95 / 512) globalCoverNode04240 globalCoverNode04241

theorem globalCoverNode04243 : (⟨(-585 / 512), (-73 / 64), (47 / 256), (95 / 512)⟩ : Rectangle).Covered :=
  globalBox2128 globalRepelling0965

theorem globalCoverNode04244 : (⟨(-585 / 512), (-73 / 64), (95 / 512), (3 / 16)⟩ : Rectangle).Covered :=
  globalBox2129 globalRepelling0966

theorem globalCoverNode04245 : (⟨(-585 / 512), (-73 / 64), (47 / 256), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (95 / 512) globalCoverNode04243 globalCoverNode04244

theorem globalCoverNode04246 : (⟨(-293 / 256), (-73 / 64), (47 / 256), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-585 / 512) globalCoverNode04242 globalCoverNode04245

theorem globalCoverNode04247 : (⟨(-293 / 256), (-73 / 64), (23 / 128), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (47 / 256) globalCoverNode04239 globalCoverNode04246

theorem globalCoverNode04248 : (⟨(-147 / 128), (-73 / 64), (23 / 128), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-293 / 256) globalCoverNode04238 globalCoverNode04247

theorem globalCoverNode04249 : (⟨(-147 / 128), (-73 / 64), (11 / 64), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (23 / 128) globalCoverNode04199 globalCoverNode04248

theorem globalCoverNode04250 : (⟨(-37 / 32), (-73 / 64), (11 / 64), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-147 / 128) globalCoverNode04192 globalCoverNode04249

theorem globalCoverNode04251 : (⟨(-37 / 32), (-73 / 64), (5 / 32), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (11 / 64) globalCoverNode03929 globalCoverNode04250

theorem globalCoverNode04252 : (⟨(-73 / 64), (-9 / 8), (5 / 32), (11 / 64)⟩ : Rectangle).Covered :=
  globalBox2130 globalRepelling0967

theorem globalCoverNode04253 : (⟨(-73 / 64), (-145 / 128), (11 / 64), (23 / 128)⟩ : Rectangle).Covered :=
  globalBox2131 globalRepelling0968

theorem globalCoverNode04254 : (⟨(-73 / 64), (-291 / 256), (23 / 128), (47 / 256)⟩ : Rectangle).Covered :=
  globalBox2132 globalRepelling0969

theorem globalCoverNode04255 : (⟨(-73 / 64), (-291 / 256), (47 / 256), (3 / 16)⟩ : Rectangle).Covered :=
  globalBox2133 globalRepelling0970

theorem globalCoverNode04256 : (⟨(-73 / 64), (-291 / 256), (23 / 128), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (47 / 256) globalCoverNode04254 globalCoverNode04255

theorem globalCoverNode04257 : (⟨(-291 / 256), (-145 / 128), (23 / 128), (47 / 256)⟩ : Rectangle).Covered :=
  globalBox2134 globalRepelling0971

theorem globalCoverNode04258 : (⟨(-291 / 256), (-145 / 128), (47 / 256), (3 / 16)⟩ : Rectangle).Covered :=
  globalBox2135 globalRepelling0972

theorem globalCoverNode04259 : (⟨(-291 / 256), (-145 / 128), (23 / 128), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (47 / 256) globalCoverNode04257 globalCoverNode04258

theorem globalCoverNode04260 : (⟨(-73 / 64), (-145 / 128), (23 / 128), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-291 / 256) globalCoverNode04256 globalCoverNode04259

theorem globalCoverNode04261 : (⟨(-73 / 64), (-145 / 128), (11 / 64), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (23 / 128) globalCoverNode04253 globalCoverNode04260

theorem globalCoverNode04262 : (⟨(-145 / 128), (-9 / 8), (11 / 64), (23 / 128)⟩ : Rectangle).Covered :=
  globalBox2136 globalRepelling0973

theorem globalCoverNode04263 : (⟨(-145 / 128), (-9 / 8), (23 / 128), (3 / 16)⟩ : Rectangle).Covered :=
  globalBox2137 globalRepelling0974

theorem globalCoverNode04264 : (⟨(-145 / 128), (-9 / 8), (11 / 64), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (23 / 128) globalCoverNode04262 globalCoverNode04263

theorem globalCoverNode04265 : (⟨(-73 / 64), (-9 / 8), (11 / 64), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-145 / 128) globalCoverNode04261 globalCoverNode04264

theorem globalCoverNode04266 : (⟨(-73 / 64), (-9 / 8), (5 / 32), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (11 / 64) globalCoverNode04252 globalCoverNode04265

theorem globalCoverNode04267 : (⟨(-37 / 32), (-9 / 8), (5 / 32), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-73 / 64) globalCoverNode04251 globalCoverNode04266

theorem globalCoverNode04268 : (⟨(-37 / 32), (-9 / 8), (1 / 8), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (5 / 32) globalCoverNode03922 globalCoverNode04267

theorem globalCoverNode04269 : (⟨(-19 / 16), (-9 / 8), (1 / 8), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-37 / 32) globalCoverNode03915 globalCoverNode04268

theorem globalCoverNode04270 : (⟨(-19 / 16), (-151 / 128), (3 / 16), (25 / 128)⟩ : Rectangle).Covered :=
  globalBox2138 globalRepelling0975

theorem globalCoverNode04271 : (⟨(-19 / 16), (-151 / 128), (25 / 128), (13 / 64)⟩ : Rectangle).Covered :=
  globalBox2139 globalRepelling0976

theorem globalCoverNode04272 : (⟨(-19 / 16), (-151 / 128), (3 / 16), (13 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (25 / 128) globalCoverNode04270 globalCoverNode04271

theorem globalCoverNode04273 : (⟨(-151 / 128), (-75 / 64), (3 / 16), (25 / 128)⟩ : Rectangle).Covered :=
  globalBox2140 globalRepelling0977

theorem globalCoverNode04274 : (⟨(-151 / 128), (-75 / 64), (25 / 128), (13 / 64)⟩ : Rectangle).Covered :=
  globalBox2141 globalRepelling0978

theorem globalCoverNode04275 : (⟨(-151 / 128), (-75 / 64), (3 / 16), (13 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (25 / 128) globalCoverNode04273 globalCoverNode04274

theorem globalCoverNode04276 : (⟨(-19 / 16), (-75 / 64), (3 / 16), (13 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-151 / 128) globalCoverNode04272 globalCoverNode04275

theorem globalCoverNode04277 : (⟨(-19 / 16), (-75 / 64), (13 / 64), (7 / 32)⟩ : Rectangle).Covered :=
  globalBox2142 globalRepelling0979

theorem globalCoverNode04278 : (⟨(-19 / 16), (-75 / 64), (3 / 16), (7 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (13 / 64) globalCoverNode04276 globalCoverNode04277

theorem globalCoverNode04279 : (⟨(-75 / 64), (-149 / 128), (3 / 16), (25 / 128)⟩ : Rectangle).Covered :=
  globalBox2143 globalRepelling0980

theorem globalCoverNode04280 : (⟨(-75 / 64), (-149 / 128), (25 / 128), (13 / 64)⟩ : Rectangle).Covered :=
  globalBox2144 globalRepelling0981

theorem globalCoverNode04281 : (⟨(-75 / 64), (-149 / 128), (3 / 16), (13 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (25 / 128) globalCoverNode04279 globalCoverNode04280

theorem globalCoverNode04282 : (⟨(-149 / 128), (-297 / 256), (3 / 16), (49 / 256)⟩ : Rectangle).Covered :=
  globalBox2145 globalRepelling0982

theorem globalCoverNode04283 : (⟨(-149 / 128), (-297 / 256), (49 / 256), (25 / 128)⟩ : Rectangle).Covered :=
  globalBox2146 globalRepelling0983

theorem globalCoverNode04284 : (⟨(-149 / 128), (-297 / 256), (3 / 16), (25 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (49 / 256) globalCoverNode04282 globalCoverNode04283

theorem globalCoverNode04285 : (⟨(-297 / 256), (-37 / 32), (3 / 16), (49 / 256)⟩ : Rectangle).Covered :=
  globalBox2147 globalRepelling0984

theorem globalCoverNode04286 : (⟨(-297 / 256), (-37 / 32), (49 / 256), (25 / 128)⟩ : Rectangle).Covered :=
  globalBox2148 globalRepelling0985

theorem globalCoverNode04287 : (⟨(-297 / 256), (-37 / 32), (3 / 16), (25 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (49 / 256) globalCoverNode04285 globalCoverNode04286

theorem globalCoverNode04288 : (⟨(-149 / 128), (-37 / 32), (3 / 16), (25 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-297 / 256) globalCoverNode04284 globalCoverNode04287

theorem globalCoverNode04289 : (⟨(-149 / 128), (-37 / 32), (25 / 128), (13 / 64)⟩ : Rectangle).Covered :=
  globalBox2149 globalRepelling0986

theorem globalCoverNode04290 : (⟨(-149 / 128), (-37 / 32), (3 / 16), (13 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (25 / 128) globalCoverNode04288 globalCoverNode04289

theorem globalCoverNode04291 : (⟨(-75 / 64), (-37 / 32), (3 / 16), (13 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-149 / 128) globalCoverNode04281 globalCoverNode04290

theorem globalCoverNode04292 : (⟨(-75 / 64), (-37 / 32), (13 / 64), (7 / 32)⟩ : Rectangle).Covered :=
  globalBox2150 globalRepelling0987

theorem globalCoverNode04293 : (⟨(-75 / 64), (-37 / 32), (3 / 16), (7 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (13 / 64) globalCoverNode04291 globalCoverNode04292

theorem globalCoverNode04294 : (⟨(-19 / 16), (-37 / 32), (3 / 16), (7 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-75 / 64) globalCoverNode04278 globalCoverNode04293

theorem globalCoverNode04295 : (⟨(-19 / 16), (-37 / 32), (7 / 32), (1 / 4)⟩ : Rectangle).Covered :=
  globalBox2151 globalRepelling0988

theorem globalCoverNode04296 : (⟨(-19 / 16), (-37 / 32), (3 / 16), (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7 / 32) globalCoverNode04294 globalCoverNode04295

theorem globalCoverNode04297 : (⟨(-37 / 32), (-591 / 512), (3 / 16), (97 / 512)⟩ : Rectangle).Covered :=
  globalBox2152 globalRepelling0989

theorem globalCoverNode04298 : (⟨(-37 / 32), (-591 / 512), (97 / 512), (49 / 256)⟩ : Rectangle).Covered :=
  globalBox2153 globalEscape1097

theorem globalCoverNode04299 : (⟨(-37 / 32), (-591 / 512), (3 / 16), (49 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (97 / 512) globalCoverNode04297 globalCoverNode04298

theorem globalCoverNode04300 : (⟨(-591 / 512), (-295 / 256), (3 / 16), (97 / 512)⟩ : Rectangle).Covered :=
  globalBox2154 globalRepelling0990

theorem globalCoverNode04301 : (⟨(-591 / 512), (-295 / 256), (97 / 512), (49 / 256)⟩ : Rectangle).Covered :=
  globalBox2155 globalEscape1098

theorem globalCoverNode04302 : (⟨(-591 / 512), (-295 / 256), (3 / 16), (49 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (97 / 512) globalCoverNode04300 globalCoverNode04301

theorem globalCoverNode04303 : (⟨(-37 / 32), (-295 / 256), (3 / 16), (49 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-591 / 512) globalCoverNode04299 globalCoverNode04302

theorem globalCoverNode04304 : (⟨(-37 / 32), (-295 / 256), (49 / 256), (25 / 128)⟩ : Rectangle).Covered :=
  globalBox2156 globalRepelling0991

theorem globalCoverNode04305 : (⟨(-37 / 32), (-295 / 256), (3 / 16), (25 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (49 / 256) globalCoverNode04303 globalCoverNode04304

theorem globalCoverNode04306 : (⟨(-295 / 256), (-1179 / 1024), (3 / 16), (193 / 1024)⟩ : Rectangle).Covered :=
  globalBox2157 globalEscape1099

theorem globalCoverNode04307 : (⟨(-295 / 256), (-1179 / 1024), (193 / 1024), (97 / 512)⟩ : Rectangle).Covered :=
  globalBox2158 globalEscape1100

theorem globalCoverNode04308 : (⟨(-295 / 256), (-1179 / 1024), (3 / 16), (97 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (193 / 1024) globalCoverNode04306 globalCoverNode04307

theorem globalCoverNode04309 : (⟨(-1179 / 1024), (-589 / 512), (3 / 16), (193 / 1024)⟩ : Rectangle).Covered :=
  globalBox2159 globalEscape1101

theorem globalCoverNode04310 : (⟨(-1179 / 1024), (-589 / 512), (193 / 1024), (97 / 512)⟩ : Rectangle).Covered :=
  globalBox2160 globalEscape1102

theorem globalCoverNode04311 : (⟨(-1179 / 1024), (-589 / 512), (3 / 16), (97 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (193 / 1024) globalCoverNode04309 globalCoverNode04310

theorem globalCoverNode04312 : (⟨(-295 / 256), (-589 / 512), (3 / 16), (97 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1179 / 1024) globalCoverNode04308 globalCoverNode04311

theorem globalCoverNode04313 : (⟨(-295 / 256), (-589 / 512), (97 / 512), (49 / 256)⟩ : Rectangle).Covered :=
  globalBox2161 globalRepelling0992

theorem globalCoverNode04314 : (⟨(-295 / 256), (-589 / 512), (3 / 16), (49 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (97 / 512) globalCoverNode04312 globalCoverNode04313

theorem globalCoverNode04315 : (⟨(-589 / 512), (-1177 / 1024), (3 / 16), (193 / 1024)⟩ : Rectangle).Covered :=
  globalBox2162 globalEscape1103

theorem globalCoverNode04316 : (⟨(-589 / 512), (-1177 / 1024), (193 / 1024), (97 / 512)⟩ : Rectangle).Covered :=
  globalBox2163 globalEscape1104

theorem globalCoverNode04317 : (⟨(-589 / 512), (-1177 / 1024), (3 / 16), (97 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (193 / 1024) globalCoverNode04315 globalCoverNode04316

theorem globalCoverNode04318 : (⟨(-1177 / 1024), (-147 / 128), (3 / 16), (193 / 1024)⟩ : Rectangle).Covered :=
  globalBox2164 globalEscape1105

theorem globalCoverNode04319 : (⟨(-1177 / 1024), (-147 / 128), (193 / 1024), (97 / 512)⟩ : Rectangle).Covered :=
  globalBox2165 globalEscape1106

theorem globalCoverNode04320 : (⟨(-1177 / 1024), (-147 / 128), (3 / 16), (97 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (193 / 1024) globalCoverNode04318 globalCoverNode04319

theorem globalCoverNode04321 : (⟨(-589 / 512), (-147 / 128), (3 / 16), (97 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1177 / 1024) globalCoverNode04317 globalCoverNode04320

theorem globalCoverNode04322 : (⟨(-589 / 512), (-1177 / 1024), (97 / 512), (49 / 256)⟩ : Rectangle).Covered :=
  globalBox2166 globalEscape1107

theorem globalCoverNode04323 : (⟨(-1177 / 1024), (-147 / 128), (97 / 512), (49 / 256)⟩ : Rectangle).Covered :=
  globalBox2167 globalEscape1108

theorem globalCoverNode04324 : (⟨(-589 / 512), (-147 / 128), (97 / 512), (49 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1177 / 1024) globalCoverNode04322 globalCoverNode04323

theorem globalCoverNode04325 : (⟨(-589 / 512), (-147 / 128), (3 / 16), (49 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (97 / 512) globalCoverNode04321 globalCoverNode04324

theorem globalCoverNode04326 : (⟨(-295 / 256), (-147 / 128), (3 / 16), (49 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-589 / 512) globalCoverNode04314 globalCoverNode04325

theorem globalCoverNode04327 : (⟨(-295 / 256), (-589 / 512), (49 / 256), (99 / 512)⟩ : Rectangle).Covered :=
  globalBox2168 globalEscape1109

theorem globalCoverNode04328 : (⟨(-295 / 256), (-589 / 512), (99 / 512), (25 / 128)⟩ : Rectangle).Covered :=
  globalBox2169 globalEscape1110

theorem globalCoverNode04329 : (⟨(-295 / 256), (-589 / 512), (49 / 256), (25 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (99 / 512) globalCoverNode04327 globalCoverNode04328

theorem globalCoverNode04330 : (⟨(-589 / 512), (-147 / 128), (49 / 256), (99 / 512)⟩ : Rectangle).Covered :=
  globalBox2170 globalEscape1111

theorem globalCoverNode04331 : (⟨(-589 / 512), (-147 / 128), (99 / 512), (25 / 128)⟩ : Rectangle).Covered :=
  globalBox2171 globalEscape1112

theorem globalCoverNode04332 : (⟨(-589 / 512), (-147 / 128), (49 / 256), (25 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (99 / 512) globalCoverNode04330 globalCoverNode04331

theorem globalCoverNode04333 : (⟨(-295 / 256), (-147 / 128), (49 / 256), (25 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-589 / 512) globalCoverNode04329 globalCoverNode04332

theorem globalCoverNode04334 : (⟨(-295 / 256), (-147 / 128), (3 / 16), (25 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (49 / 256) globalCoverNode04326 globalCoverNode04333

theorem globalCoverNode04335 : (⟨(-37 / 32), (-147 / 128), (3 / 16), (25 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-295 / 256) globalCoverNode04305 globalCoverNode04334

theorem globalCoverNode04336 : (⟨(-37 / 32), (-295 / 256), (25 / 128), (51 / 256)⟩ : Rectangle).Covered :=
  globalBox2172 globalRepelling0993

theorem globalCoverNode04337 : (⟨(-37 / 32), (-295 / 256), (51 / 256), (13 / 64)⟩ : Rectangle).Covered :=
  globalBox2173 globalRepelling0994

theorem globalCoverNode04338 : (⟨(-37 / 32), (-295 / 256), (25 / 128), (13 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (51 / 256) globalCoverNode04336 globalCoverNode04337

theorem globalCoverNode04339 : (⟨(-295 / 256), (-147 / 128), (25 / 128), (51 / 256)⟩ : Rectangle).Covered :=
  globalBox2174 globalRepelling0995

theorem globalCoverNode04340 : (⟨(-295 / 256), (-147 / 128), (51 / 256), (13 / 64)⟩ : Rectangle).Covered :=
  globalBox2175 globalRepelling0996

theorem globalCoverNode04341 : (⟨(-295 / 256), (-147 / 128), (25 / 128), (13 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (51 / 256) globalCoverNode04339 globalCoverNode04340

theorem globalCoverNode04342 : (⟨(-37 / 32), (-147 / 128), (25 / 128), (13 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-295 / 256) globalCoverNode04338 globalCoverNode04341

theorem globalCoverNode04343 : (⟨(-37 / 32), (-147 / 128), (3 / 16), (13 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (25 / 128) globalCoverNode04335 globalCoverNode04342

theorem globalCoverNode04344 : (⟨(-147 / 128), (-1175 / 1024), (3 / 16), (193 / 1024)⟩ : Rectangle).Covered :=
  globalBox2176 globalEscape1113

theorem globalCoverNode04345 : (⟨(-147 / 128), (-1175 / 1024), (193 / 1024), (97 / 512)⟩ : Rectangle).Covered :=
  globalBox2177 globalEscape1114

theorem globalCoverNode04346 : (⟨(-147 / 128), (-1175 / 1024), (3 / 16), (97 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (193 / 1024) globalCoverNode04344 globalCoverNode04345

theorem globalCoverNode04347 : (⟨(-1175 / 1024), (-587 / 512), (3 / 16), (193 / 1024)⟩ : Rectangle).Covered :=
  globalBox2178 globalEscape1115

theorem globalCoverNode04348 : (⟨(-1175 / 1024), (-587 / 512), (193 / 1024), (97 / 512)⟩ : Rectangle).Covered :=
  globalBox2179 globalEscape1116

theorem globalCoverNode04349 : (⟨(-1175 / 1024), (-587 / 512), (3 / 16), (97 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (193 / 1024) globalCoverNode04347 globalCoverNode04348

theorem globalCoverNode04350 : (⟨(-147 / 128), (-587 / 512), (3 / 16), (97 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1175 / 1024) globalCoverNode04346 globalCoverNode04349

theorem globalCoverNode04351 : (⟨(-147 / 128), (-1175 / 1024), (97 / 512), (49 / 256)⟩ : Rectangle).Covered :=
  globalBox2180 globalEscape1117

end Submission.Obl.characteristic_ray_cover_second_quadrant.GlobalParameterCover
