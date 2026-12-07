import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalBoxBatch020
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalBoxBatch021
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalCoverGlue019
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalEscapeBatch010
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalNotCommonCertificates
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalRepellingBatch0144
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalRepellingBatch0145
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalRepellingBatch0146
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalRepellingBatch0147
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalRepellingBatch0148
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalRepellingBatch0149
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalRepellingBatch0150
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalRepellingBatch0151
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalRepellingBatch0152

open Submission.Obl.attachment_periodic_access_height

namespace Submission.Obl.characteristic_ray_cover_lower_half.GlobalParameterCover

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalCoverNode05120 : (⟨(511 / 512), (4089 / 4096), (-1771 / 1024), (-3541 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-7083 / 4096) globalCoverNode05112 globalCoverNode05119

theorem globalCoverNode05121 : (⟨(4089 / 4096), (8179 / 8192), (-1771 / 1024), (-14167 / 8192)⟩ : Rectangle).Covered :=
  globalBox2568 globalRepelling1158

theorem globalCoverNode05122 : (⟨(4089 / 4096), (16357 / 16384), (-14167 / 8192), (-28333 / 16384)⟩ : Rectangle).Covered :=
  globalBox2569 globalRepelling1159

theorem globalCoverNode05123 : (⟨(4089 / 4096), (16357 / 16384), (-28333 / 16384), (-7083 / 4096)⟩ : Rectangle).Covered :=
  globalBox2570 globalRepelling1160

theorem globalCoverNode05124 : (⟨(4089 / 4096), (16357 / 16384), (-14167 / 8192), (-7083 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-28333 / 16384) globalCoverNode05122 globalCoverNode05123

theorem globalCoverNode05125 : (⟨(16357 / 16384), (8179 / 8192), (-14167 / 8192), (-28333 / 16384)⟩ : Rectangle).Covered :=
  globalBox2571 globalRepelling1161

theorem globalCoverNode05126 : (⟨(16357 / 16384), (32715 / 32768), (-28333 / 16384), (-56665 / 32768)⟩ : Rectangle).Covered :=
  globalBox2572 globalRepelling1162

theorem globalCoverNode05127 : (⟨(16357 / 16384), (32715 / 32768), (-56665 / 32768), (-7083 / 4096)⟩ : Rectangle).Covered :=
  globalBox2573 globalRepelling1163

theorem globalCoverNode05128 : (⟨(16357 / 16384), (32715 / 32768), (-28333 / 16384), (-7083 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-56665 / 32768) globalCoverNode05126 globalCoverNode05127

theorem globalCoverNode05129 : (⟨(32715 / 32768), (65431 / 65536), (-28333 / 16384), (-113331 / 65536)⟩ : Rectangle).Covered :=
  globalBox2574 globalRepelling1164

theorem globalCoverNode05130 : (⟨(32715 / 32768), (130861 / 131072), (-113331 / 65536), (-56665 / 32768)⟩ : Rectangle).Covered :=
  globalBox2575 globalNotCommon02

theorem globalCoverNode05131 : (⟨(130861 / 131072), (65431 / 65536), (-113331 / 65536), (-56665 / 32768)⟩ : Rectangle).Covered :=
  globalBox2576 globalNotCommon02

theorem globalCoverNode05132 : (⟨(32715 / 32768), (65431 / 65536), (-113331 / 65536), (-56665 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (130861 / 131072) globalCoverNode05130 globalCoverNode05131

theorem globalCoverNode05133 : (⟨(32715 / 32768), (65431 / 65536), (-28333 / 16384), (-56665 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-113331 / 65536) globalCoverNode05129 globalCoverNode05132

theorem globalCoverNode05134 : (⟨(65431 / 65536), (8179 / 8192), (-28333 / 16384), (-56665 / 32768)⟩ : Rectangle).Covered :=
  globalBox2577 globalNotCommon02

theorem globalCoverNode05135 : (⟨(32715 / 32768), (8179 / 8192), (-28333 / 16384), (-56665 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (65431 / 65536) globalCoverNode05133 globalCoverNode05134

theorem globalCoverNode05136 : (⟨(32715 / 32768), (8179 / 8192), (-56665 / 32768), (-7083 / 4096)⟩ : Rectangle).Covered :=
  globalBox2578 globalNotCommon02

theorem globalCoverNode05137 : (⟨(32715 / 32768), (8179 / 8192), (-28333 / 16384), (-7083 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-56665 / 32768) globalCoverNode05135 globalCoverNode05136

theorem globalCoverNode05138 : (⟨(16357 / 16384), (8179 / 8192), (-28333 / 16384), (-7083 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (32715 / 32768) globalCoverNode05128 globalCoverNode05137

theorem globalCoverNode05139 : (⟨(16357 / 16384), (8179 / 8192), (-14167 / 8192), (-7083 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-28333 / 16384) globalCoverNode05125 globalCoverNode05138

theorem globalCoverNode05140 : (⟨(4089 / 4096), (8179 / 8192), (-14167 / 8192), (-7083 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (16357 / 16384) globalCoverNode05124 globalCoverNode05139

theorem globalCoverNode05141 : (⟨(4089 / 4096), (8179 / 8192), (-1771 / 1024), (-7083 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-14167 / 8192) globalCoverNode05121 globalCoverNode05140

theorem globalCoverNode05142 : (⟨(8179 / 8192), (2045 / 2048), (-1771 / 1024), (-7083 / 4096)⟩ : Rectangle).Covered :=
  globalBox2579 globalNotCommon02

theorem globalCoverNode05143 : (⟨(4089 / 4096), (2045 / 2048), (-1771 / 1024), (-7083 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (8179 / 8192) globalCoverNode05141 globalCoverNode05142

theorem globalCoverNode05144 : (⟨(4089 / 4096), (8179 / 8192), (-7083 / 4096), (-14165 / 8192)⟩ : Rectangle).Covered :=
  globalBox2580 globalNotCommon02

theorem globalCoverNode05145 : (⟨(4089 / 4096), (8179 / 8192), (-14165 / 8192), (-3541 / 2048)⟩ : Rectangle).Covered :=
  globalBox2581 globalRepelling1165

theorem globalCoverNode05146 : (⟨(4089 / 4096), (8179 / 8192), (-7083 / 4096), (-3541 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-14165 / 8192) globalCoverNode05144 globalCoverNode05145

theorem globalCoverNode05147 : (⟨(8179 / 8192), (2045 / 2048), (-7083 / 4096), (-14165 / 8192)⟩ : Rectangle).Covered :=
  globalBox2582 globalNotCommon02

theorem globalCoverNode05148 : (⟨(8179 / 8192), (16359 / 16384), (-14165 / 8192), (-3541 / 2048)⟩ : Rectangle).Covered :=
  globalBox2583 globalNotCommon02

theorem globalCoverNode05149 : (⟨(16359 / 16384), (2045 / 2048), (-14165 / 8192), (-28329 / 16384)⟩ : Rectangle).Covered :=
  globalBox2584 globalNotCommon02

theorem globalCoverNode05150 : (⟨(16359 / 16384), (2045 / 2048), (-28329 / 16384), (-3541 / 2048)⟩ : Rectangle).Covered :=
  globalBox2585 globalEscape1336

theorem globalCoverNode05151 : (⟨(16359 / 16384), (2045 / 2048), (-14165 / 8192), (-3541 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-28329 / 16384) globalCoverNode05149 globalCoverNode05150

theorem globalCoverNode05152 : (⟨(8179 / 8192), (2045 / 2048), (-14165 / 8192), (-3541 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (16359 / 16384) globalCoverNode05148 globalCoverNode05151

theorem globalCoverNode05153 : (⟨(8179 / 8192), (2045 / 2048), (-7083 / 4096), (-3541 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-14165 / 8192) globalCoverNode05147 globalCoverNode05152

theorem globalCoverNode05154 : (⟨(4089 / 4096), (2045 / 2048), (-7083 / 4096), (-3541 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (8179 / 8192) globalCoverNode05146 globalCoverNode05153

theorem globalCoverNode05155 : (⟨(4089 / 4096), (2045 / 2048), (-1771 / 1024), (-3541 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-7083 / 4096) globalCoverNode05143 globalCoverNode05154

theorem globalCoverNode05156 : (⟨(511 / 512), (2045 / 2048), (-1771 / 1024), (-3541 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (4089 / 4096) globalCoverNode05120 globalCoverNode05155

theorem globalCoverNode05157 : (⟨(511 / 512), (4089 / 4096), (-3541 / 2048), (-7081 / 4096)⟩ : Rectangle).Covered :=
  globalBox2586 globalRepelling1166

theorem globalCoverNode05158 : (⟨(511 / 512), (4089 / 4096), (-7081 / 4096), (-885 / 512)⟩ : Rectangle).Covered :=
  globalBox2587 globalRepelling1167

theorem globalCoverNode05159 : (⟨(511 / 512), (4089 / 4096), (-3541 / 2048), (-885 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-7081 / 4096) globalCoverNode05157 globalCoverNode05158

theorem globalCoverNode05160 : (⟨(4089 / 4096), (8179 / 8192), (-3541 / 2048), (-14163 / 8192)⟩ : Rectangle).Covered :=
  globalBox2588 globalRepelling1168

theorem globalCoverNode05161 : (⟨(4089 / 4096), (8179 / 8192), (-14163 / 8192), (-7081 / 4096)⟩ : Rectangle).Covered :=
  globalBox2589 globalRepelling1169

theorem globalCoverNode05162 : (⟨(4089 / 4096), (8179 / 8192), (-3541 / 2048), (-7081 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-14163 / 8192) globalCoverNode05160 globalCoverNode05161

theorem globalCoverNode05163 : (⟨(8179 / 8192), (2045 / 2048), (-3541 / 2048), (-14163 / 8192)⟩ : Rectangle).Covered :=
  globalBox2590 globalRepelling1170

theorem globalCoverNode05164 : (⟨(8179 / 8192), (2045 / 2048), (-14163 / 8192), (-7081 / 4096)⟩ : Rectangle).Covered :=
  globalBox2591 globalEscape1337

theorem globalCoverNode05165 : (⟨(8179 / 8192), (2045 / 2048), (-3541 / 2048), (-7081 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-14163 / 8192) globalCoverNode05163 globalCoverNode05164

theorem globalCoverNode05166 : (⟨(4089 / 4096), (2045 / 2048), (-3541 / 2048), (-7081 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (8179 / 8192) globalCoverNode05162 globalCoverNode05165

theorem globalCoverNode05167 : (⟨(4089 / 4096), (2045 / 2048), (-7081 / 4096), (-885 / 512)⟩ : Rectangle).Covered :=
  globalBox2592 globalRepelling1171

theorem globalCoverNode05168 : (⟨(4089 / 4096), (2045 / 2048), (-3541 / 2048), (-885 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-7081 / 4096) globalCoverNode05166 globalCoverNode05167

theorem globalCoverNode05169 : (⟨(511 / 512), (2045 / 2048), (-3541 / 2048), (-885 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (4089 / 4096) globalCoverNode05159 globalCoverNode05168

theorem globalCoverNode05170 : (⟨(511 / 512), (2045 / 2048), (-1771 / 1024), (-885 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-3541 / 2048) globalCoverNode05156 globalCoverNode05169

theorem globalCoverNode05171 : (⟨(2045 / 2048), (8181 / 8192), (-1771 / 1024), (-14167 / 8192)⟩ : Rectangle).Covered :=
  globalBox2593 globalRepelling1172

theorem globalCoverNode05172 : (⟨(2045 / 2048), (8181 / 8192), (-14167 / 8192), (-7083 / 4096)⟩ : Rectangle).Covered :=
  globalBox2594 globalNotCommon02

theorem globalCoverNode05173 : (⟨(2045 / 2048), (8181 / 8192), (-1771 / 1024), (-7083 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-14167 / 8192) globalCoverNode05171 globalCoverNode05172

theorem globalCoverNode05174 : (⟨(8181 / 8192), (4091 / 4096), (-1771 / 1024), (-14167 / 8192)⟩ : Rectangle).Covered :=
  globalBox2595 globalRepelling1173

theorem globalCoverNode05175 : (⟨(8181 / 8192), (16363 / 16384), (-14167 / 8192), (-28333 / 16384)⟩ : Rectangle).Covered :=
  globalBox2596 globalEscape1338

theorem globalCoverNode05176 : (⟨(8181 / 8192), (16363 / 16384), (-28333 / 16384), (-7083 / 4096)⟩ : Rectangle).Covered :=
  globalBox2597 globalEscape1339

theorem globalCoverNode05177 : (⟨(8181 / 8192), (16363 / 16384), (-14167 / 8192), (-7083 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-28333 / 16384) globalCoverNode05175 globalCoverNode05176

theorem globalCoverNode05178 : (⟨(16363 / 16384), (4091 / 4096), (-14167 / 8192), (-28333 / 16384)⟩ : Rectangle).Covered :=
  globalBox2598 globalEscape1340

theorem globalCoverNode05179 : (⟨(16363 / 16384), (4091 / 4096), (-28333 / 16384), (-7083 / 4096)⟩ : Rectangle).Covered :=
  globalBox2599 globalEscape1341

theorem globalCoverNode05180 : (⟨(16363 / 16384), (4091 / 4096), (-14167 / 8192), (-7083 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-28333 / 16384) globalCoverNode05178 globalCoverNode05179

theorem globalCoverNode05181 : (⟨(8181 / 8192), (4091 / 4096), (-14167 / 8192), (-7083 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (16363 / 16384) globalCoverNode05177 globalCoverNode05180

theorem globalCoverNode05182 : (⟨(8181 / 8192), (4091 / 4096), (-1771 / 1024), (-7083 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-14167 / 8192) globalCoverNode05174 globalCoverNode05181

theorem globalCoverNode05183 : (⟨(2045 / 2048), (4091 / 4096), (-1771 / 1024), (-7083 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (8181 / 8192) globalCoverNode05173 globalCoverNode05182

theorem globalCoverNode05184 : (⟨(2045 / 2048), (8181 / 8192), (-7083 / 4096), (-14165 / 8192)⟩ : Rectangle).Covered :=
  globalBox2600 globalNotCommon02

theorem globalCoverNode05185 : (⟨(2045 / 2048), (16361 / 16384), (-14165 / 8192), (-28329 / 16384)⟩ : Rectangle).Covered :=
  globalBox2601 globalNotCommon02

theorem globalCoverNode05186 : (⟨(2045 / 2048), (16361 / 16384), (-28329 / 16384), (-3541 / 2048)⟩ : Rectangle).Covered :=
  globalBox2602 globalEscape1342

theorem globalCoverNode05187 : (⟨(2045 / 2048), (16361 / 16384), (-14165 / 8192), (-3541 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-28329 / 16384) globalCoverNode05185 globalCoverNode05186

theorem globalCoverNode05188 : (⟨(16361 / 16384), (8181 / 8192), (-14165 / 8192), (-3541 / 2048)⟩ : Rectangle).Covered :=
  globalBox2603 globalEscape1343

theorem globalCoverNode05189 : (⟨(2045 / 2048), (8181 / 8192), (-14165 / 8192), (-3541 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (16361 / 16384) globalCoverNode05187 globalCoverNode05188

theorem globalCoverNode05190 : (⟨(2045 / 2048), (8181 / 8192), (-7083 / 4096), (-3541 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-14165 / 8192) globalCoverNode05184 globalCoverNode05189

theorem globalCoverNode05191 : (⟨(8181 / 8192), (16363 / 16384), (-7083 / 4096), (-28331 / 16384)⟩ : Rectangle).Covered :=
  globalBox2604 globalEscape1344

theorem globalCoverNode05192 : (⟨(8181 / 8192), (16363 / 16384), (-28331 / 16384), (-14165 / 8192)⟩ : Rectangle).Covered :=
  globalBox2605 globalEscape1345

theorem globalCoverNode05193 : (⟨(8181 / 8192), (16363 / 16384), (-7083 / 4096), (-14165 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-28331 / 16384) globalCoverNode05191 globalCoverNode05192

theorem globalCoverNode05194 : (⟨(16363 / 16384), (4091 / 4096), (-7083 / 4096), (-14165 / 8192)⟩ : Rectangle).Covered :=
  globalBox2606 globalEscape1346

theorem globalCoverNode05195 : (⟨(8181 / 8192), (4091 / 4096), (-7083 / 4096), (-14165 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (16363 / 16384) globalCoverNode05193 globalCoverNode05194

theorem globalCoverNode05196 : (⟨(8181 / 8192), (4091 / 4096), (-14165 / 8192), (-3541 / 2048)⟩ : Rectangle).Covered :=
  globalBox2607 globalEscape1347

theorem globalCoverNode05197 : (⟨(8181 / 8192), (4091 / 4096), (-7083 / 4096), (-3541 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-14165 / 8192) globalCoverNode05195 globalCoverNode05196

theorem globalCoverNode05198 : (⟨(2045 / 2048), (4091 / 4096), (-7083 / 4096), (-3541 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (8181 / 8192) globalCoverNode05190 globalCoverNode05197

theorem globalCoverNode05199 : (⟨(2045 / 2048), (4091 / 4096), (-1771 / 1024), (-3541 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-7083 / 4096) globalCoverNode05183 globalCoverNode05198

theorem globalCoverNode05200 : (⟨(4091 / 4096), (8183 / 8192), (-1771 / 1024), (-14167 / 8192)⟩ : Rectangle).Covered :=
  globalBox2608 globalRepelling1174

theorem globalCoverNode05201 : (⟨(4091 / 4096), (8183 / 8192), (-14167 / 8192), (-7083 / 4096)⟩ : Rectangle).Covered :=
  globalBox2609 globalRepelling1175

theorem globalCoverNode05202 : (⟨(4091 / 4096), (8183 / 8192), (-1771 / 1024), (-7083 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-14167 / 8192) globalCoverNode05200 globalCoverNode05201

theorem globalCoverNode05203 : (⟨(8183 / 8192), (1023 / 1024), (-1771 / 1024), (-14167 / 8192)⟩ : Rectangle).Covered :=
  globalBox2610 globalEscape1348

theorem globalCoverNode05204 : (⟨(8183 / 8192), (1023 / 1024), (-14167 / 8192), (-7083 / 4096)⟩ : Rectangle).Covered :=
  globalBox2611 globalEscape1349

theorem globalCoverNode05205 : (⟨(8183 / 8192), (1023 / 1024), (-1771 / 1024), (-7083 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-14167 / 8192) globalCoverNode05203 globalCoverNode05204

theorem globalCoverNode05206 : (⟨(4091 / 4096), (1023 / 1024), (-1771 / 1024), (-7083 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (8183 / 8192) globalCoverNode05202 globalCoverNode05205

theorem globalCoverNode05207 : (⟨(4091 / 4096), (8183 / 8192), (-7083 / 4096), (-14165 / 8192)⟩ : Rectangle).Covered :=
  globalBox2612 globalEscape1350

theorem globalCoverNode05208 : (⟨(4091 / 4096), (8183 / 8192), (-14165 / 8192), (-3541 / 2048)⟩ : Rectangle).Covered :=
  globalBox2613 globalEscape1351

theorem globalCoverNode05209 : (⟨(4091 / 4096), (8183 / 8192), (-7083 / 4096), (-3541 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-14165 / 8192) globalCoverNode05207 globalCoverNode05208

theorem globalCoverNode05210 : (⟨(8183 / 8192), (1023 / 1024), (-7083 / 4096), (-3541 / 2048)⟩ : Rectangle).Covered :=
  globalBox2614 globalEscape1352

theorem globalCoverNode05211 : (⟨(4091 / 4096), (1023 / 1024), (-7083 / 4096), (-3541 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (8183 / 8192) globalCoverNode05209 globalCoverNode05210

theorem globalCoverNode05212 : (⟨(4091 / 4096), (1023 / 1024), (-1771 / 1024), (-3541 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-7083 / 4096) globalCoverNode05206 globalCoverNode05211

theorem globalCoverNode05213 : (⟨(2045 / 2048), (1023 / 1024), (-1771 / 1024), (-3541 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (4091 / 4096) globalCoverNode05199 globalCoverNode05212

theorem globalCoverNode05214 : (⟨(2045 / 2048), (8181 / 8192), (-3541 / 2048), (-14163 / 8192)⟩ : Rectangle).Covered :=
  globalBox2615 globalEscape1353

theorem globalCoverNode05215 : (⟨(2045 / 2048), (8181 / 8192), (-14163 / 8192), (-7081 / 4096)⟩ : Rectangle).Covered :=
  globalBox2616 globalEscape1354

theorem globalCoverNode05216 : (⟨(2045 / 2048), (8181 / 8192), (-3541 / 2048), (-7081 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-14163 / 8192) globalCoverNode05214 globalCoverNode05215

theorem globalCoverNode05217 : (⟨(8181 / 8192), (4091 / 4096), (-3541 / 2048), (-7081 / 4096)⟩ : Rectangle).Covered :=
  globalBox2617 globalEscape1355

theorem globalCoverNode05218 : (⟨(2045 / 2048), (4091 / 4096), (-3541 / 2048), (-7081 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (8181 / 8192) globalCoverNode05216 globalCoverNode05217

theorem globalCoverNode05219 : (⟨(2045 / 2048), (4091 / 4096), (-7081 / 4096), (-885 / 512)⟩ : Rectangle).Covered :=
  globalBox2618 globalEscape1356

theorem globalCoverNode05220 : (⟨(2045 / 2048), (4091 / 4096), (-3541 / 2048), (-885 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-7081 / 4096) globalCoverNode05218 globalCoverNode05219

theorem globalCoverNode05221 : (⟨(4091 / 4096), (1023 / 1024), (-3541 / 2048), (-7081 / 4096)⟩ : Rectangle).Covered :=
  globalBox2619 globalEscape1357

theorem globalCoverNode05222 : (⟨(4091 / 4096), (1023 / 1024), (-7081 / 4096), (-885 / 512)⟩ : Rectangle).Covered :=
  globalBox2620 globalEscape1358

theorem globalCoverNode05223 : (⟨(4091 / 4096), (1023 / 1024), (-3541 / 2048), (-885 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-7081 / 4096) globalCoverNode05221 globalCoverNode05222

theorem globalCoverNode05224 : (⟨(2045 / 2048), (1023 / 1024), (-3541 / 2048), (-885 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (4091 / 4096) globalCoverNode05220 globalCoverNode05223

theorem globalCoverNode05225 : (⟨(2045 / 2048), (1023 / 1024), (-1771 / 1024), (-885 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-3541 / 2048) globalCoverNode05213 globalCoverNode05224

theorem globalCoverNode05226 : (⟨(511 / 512), (1023 / 1024), (-1771 / 1024), (-885 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (2045 / 2048) globalCoverNode05170 globalCoverNode05225

theorem globalCoverNode05227 : (⟨(511 / 512), (1023 / 1024), (-443 / 256), (-885 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1771 / 1024) globalCoverNode05111 globalCoverNode05226

theorem globalCoverNode05228 : (⟨(1023 / 1024), (2047 / 2048), (-443 / 256), (-3543 / 2048)⟩ : Rectangle).Covered :=
  globalBox2621 globalRepelling1176

theorem globalCoverNode05229 : (⟨(1023 / 1024), (2047 / 2048), (-3543 / 2048), (-1771 / 1024)⟩ : Rectangle).Covered :=
  globalBox2622 globalRepelling1177

theorem globalCoverNode05230 : (⟨(1023 / 1024), (2047 / 2048), (-443 / 256), (-1771 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-3543 / 2048) globalCoverNode05228 globalCoverNode05229

theorem globalCoverNode05231 : (⟨(2047 / 2048), 1, (-443 / 256), (-3543 / 2048)⟩ : Rectangle).Covered :=
  globalBox2623 globalRepelling1178

theorem globalCoverNode05232 : (⟨(2047 / 2048), 1, (-3543 / 2048), (-1771 / 1024)⟩ : Rectangle).Covered :=
  globalBox2624 globalRepelling1179

theorem globalCoverNode05233 : (⟨(2047 / 2048), 1, (-443 / 256), (-1771 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-3543 / 2048) globalCoverNode05231 globalCoverNode05232

theorem globalCoverNode05234 : (⟨(1023 / 1024), 1, (-443 / 256), (-1771 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (2047 / 2048) globalCoverNode05230 globalCoverNode05233

theorem globalCoverNode05235 : (⟨(1023 / 1024), (8185 / 8192), (-1771 / 1024), (-14167 / 8192)⟩ : Rectangle).Covered :=
  globalBox2625 globalEscape1359

theorem globalCoverNode05236 : (⟨(1023 / 1024), (8185 / 8192), (-14167 / 8192), (-7083 / 4096)⟩ : Rectangle).Covered :=
  globalBox2626 globalEscape1360

theorem globalCoverNode05237 : (⟨(1023 / 1024), (8185 / 8192), (-1771 / 1024), (-7083 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-14167 / 8192) globalCoverNode05235 globalCoverNode05236

theorem globalCoverNode05238 : (⟨(8185 / 8192), (4093 / 4096), (-1771 / 1024), (-7083 / 4096)⟩ : Rectangle).Covered :=
  globalBox2627 globalEscape1361

theorem globalCoverNode05239 : (⟨(1023 / 1024), (4093 / 4096), (-1771 / 1024), (-7083 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (8185 / 8192) globalCoverNode05237 globalCoverNode05238

theorem globalCoverNode05240 : (⟨(1023 / 1024), (4093 / 4096), (-7083 / 4096), (-3541 / 2048)⟩ : Rectangle).Covered :=
  globalBox2628 globalEscape1362

theorem globalCoverNode05241 : (⟨(1023 / 1024), (4093 / 4096), (-1771 / 1024), (-3541 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-7083 / 4096) globalCoverNode05239 globalCoverNode05240

theorem globalCoverNode05242 : (⟨(4093 / 4096), (2047 / 2048), (-1771 / 1024), (-7083 / 4096)⟩ : Rectangle).Covered :=
  globalBox2629 globalEscape1363

theorem globalCoverNode05243 : (⟨(4093 / 4096), (2047 / 2048), (-7083 / 4096), (-3541 / 2048)⟩ : Rectangle).Covered :=
  globalBox2630 globalEscape1364

theorem globalCoverNode05244 : (⟨(4093 / 4096), (2047 / 2048), (-1771 / 1024), (-3541 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-7083 / 4096) globalCoverNode05242 globalCoverNode05243

theorem globalCoverNode05245 : (⟨(1023 / 1024), (2047 / 2048), (-1771 / 1024), (-3541 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (4093 / 4096) globalCoverNode05241 globalCoverNode05244

theorem globalCoverNode05246 : (⟨(1023 / 1024), (2047 / 2048), (-3541 / 2048), (-885 / 512)⟩ : Rectangle).Covered :=
  globalBox2631 globalEscape1365

theorem globalCoverNode05247 : (⟨(1023 / 1024), (2047 / 2048), (-1771 / 1024), (-885 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-3541 / 2048) globalCoverNode05245 globalCoverNode05246

theorem globalCoverNode05248 : (⟨(2047 / 2048), 1, (-1771 / 1024), (-3541 / 2048)⟩ : Rectangle).Covered :=
  globalBox2632 globalEscape1366

theorem globalCoverNode05249 : (⟨(2047 / 2048), 1, (-3541 / 2048), (-885 / 512)⟩ : Rectangle).Covered :=
  globalBox2633 globalEscape1367

theorem globalCoverNode05250 : (⟨(2047 / 2048), 1, (-1771 / 1024), (-885 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-3541 / 2048) globalCoverNode05248 globalCoverNode05249

theorem globalCoverNode05251 : (⟨(1023 / 1024), 1, (-1771 / 1024), (-885 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (2047 / 2048) globalCoverNode05247 globalCoverNode05250

theorem globalCoverNode05252 : (⟨(1023 / 1024), 1, (-443 / 256), (-885 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1771 / 1024) globalCoverNode05234 globalCoverNode05251

theorem globalCoverNode05253 : (⟨(511 / 512), 1, (-443 / 256), (-885 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1023 / 1024) globalCoverNode05227 globalCoverNode05252

theorem globalCoverNode05254 : (⟨(511 / 512), (2045 / 2048), (-885 / 512), (-3539 / 2048)⟩ : Rectangle).Covered :=
  globalBox2634 globalRepelling1180

theorem globalCoverNode05255 : (⟨(511 / 512), (2045 / 2048), (-3539 / 2048), (-1769 / 1024)⟩ : Rectangle).Covered :=
  globalBox2635 globalRepelling1181

theorem globalCoverNode05256 : (⟨(511 / 512), (2045 / 2048), (-885 / 512), (-1769 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-3539 / 2048) globalCoverNode05254 globalCoverNode05255

theorem globalCoverNode05257 : (⟨(2045 / 2048), (1023 / 1024), (-885 / 512), (-3539 / 2048)⟩ : Rectangle).Covered :=
  globalBox2636 globalRepelling1182

theorem globalCoverNode05258 : (⟨(2045 / 2048), (1023 / 1024), (-3539 / 2048), (-1769 / 1024)⟩ : Rectangle).Covered :=
  globalBox2637 globalRepelling1183

theorem globalCoverNode05259 : (⟨(2045 / 2048), (1023 / 1024), (-885 / 512), (-1769 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-3539 / 2048) globalCoverNode05257 globalCoverNode05258

theorem globalCoverNode05260 : (⟨(511 / 512), (1023 / 1024), (-885 / 512), (-1769 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (2045 / 2048) globalCoverNode05256 globalCoverNode05259

theorem globalCoverNode05261 : (⟨(511 / 512), (1023 / 1024), (-1769 / 1024), (-221 / 128)⟩ : Rectangle).Covered :=
  globalBox2638 globalRepelling1184

theorem globalCoverNode05262 : (⟨(511 / 512), (1023 / 1024), (-885 / 512), (-221 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1769 / 1024) globalCoverNode05260 globalCoverNode05261

theorem globalCoverNode05263 : (⟨(1023 / 1024), (2047 / 2048), (-885 / 512), (-3539 / 2048)⟩ : Rectangle).Covered :=
  globalBox2639 globalEscape1368

theorem globalCoverNode05264 : (⟨(1023 / 1024), (2047 / 2048), (-3539 / 2048), (-1769 / 1024)⟩ : Rectangle).Covered :=
  globalBox2640 globalEscape1369

theorem globalCoverNode05265 : (⟨(1023 / 1024), (2047 / 2048), (-885 / 512), (-1769 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-3539 / 2048) globalCoverNode05263 globalCoverNode05264

theorem globalCoverNode05266 : (⟨(2047 / 2048), 1, (-885 / 512), (-1769 / 1024)⟩ : Rectangle).Covered :=
  globalBox2641 globalEscape1370

theorem globalCoverNode05267 : (⟨(1023 / 1024), 1, (-885 / 512), (-1769 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (2047 / 2048) globalCoverNode05265 globalCoverNode05266

theorem globalCoverNode05268 : (⟨(1023 / 1024), 1, (-1769 / 1024), (-221 / 128)⟩ : Rectangle).Covered :=
  globalBox2642 globalRepelling1185

theorem globalCoverNode05269 : (⟨(1023 / 1024), 1, (-885 / 512), (-221 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1769 / 1024) globalCoverNode05267 globalCoverNode05268

theorem globalCoverNode05270 : (⟨(511 / 512), 1, (-885 / 512), (-221 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1023 / 1024) globalCoverNode05262 globalCoverNode05269

theorem globalCoverNode05271 : (⟨(511 / 512), 1, (-443 / 256), (-221 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-885 / 512) globalCoverNode05253 globalCoverNode05270

theorem globalCoverNode05272 : (⟨(255 / 256), 1, (-443 / 256), (-221 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (511 / 512) globalCoverNode05092 globalCoverNode05271

theorem globalCoverNode05273 : (⟨(255 / 256), 1, (-111 / 64), (-221 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-443 / 256) globalCoverNode05071 globalCoverNode05272

theorem globalCoverNode05274 : (⟨(127 / 128), 1, (-111 / 64), (-221 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (255 / 256) globalCoverNode05058 globalCoverNode05273

theorem globalCoverNode05275 : (⟨(127 / 128), (255 / 256), (-221 / 128), (-441 / 256)⟩ : Rectangle).Covered :=
  globalBox2643 globalRepelling1186

theorem globalCoverNode05276 : (⟨(127 / 128), (255 / 256), (-441 / 256), (-55 / 32)⟩ : Rectangle).Covered :=
  globalBox2644 globalRepelling1187

theorem globalCoverNode05277 : (⟨(127 / 128), (255 / 256), (-221 / 128), (-55 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-441 / 256) globalCoverNode05275 globalCoverNode05276

theorem globalCoverNode05278 : (⟨(255 / 256), (511 / 512), (-221 / 128), (-883 / 512)⟩ : Rectangle).Covered :=
  globalBox2645 globalRepelling1188

theorem globalCoverNode05279 : (⟨(255 / 256), (511 / 512), (-883 / 512), (-441 / 256)⟩ : Rectangle).Covered :=
  globalBox2646 globalRepelling1189

theorem globalCoverNode05280 : (⟨(255 / 256), (511 / 512), (-221 / 128), (-441 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-883 / 512) globalCoverNode05278 globalCoverNode05279

theorem globalCoverNode05281 : (⟨(511 / 512), 1, (-221 / 128), (-883 / 512)⟩ : Rectangle).Covered :=
  globalBox2647 globalRepelling1190

theorem globalCoverNode05282 : (⟨(511 / 512), 1, (-883 / 512), (-441 / 256)⟩ : Rectangle).Covered :=
  globalBox2648 globalRepelling1191

theorem globalCoverNode05283 : (⟨(511 / 512), 1, (-221 / 128), (-441 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-883 / 512) globalCoverNode05281 globalCoverNode05282

theorem globalCoverNode05284 : (⟨(255 / 256), 1, (-221 / 128), (-441 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (511 / 512) globalCoverNode05280 globalCoverNode05283

theorem globalCoverNode05285 : (⟨(255 / 256), 1, (-441 / 256), (-55 / 32)⟩ : Rectangle).Covered :=
  globalBox2649 globalRepelling1192

theorem globalCoverNode05286 : (⟨(255 / 256), 1, (-221 / 128), (-55 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-441 / 256) globalCoverNode05284 globalCoverNode05285

theorem globalCoverNode05287 : (⟨(127 / 128), 1, (-221 / 128), (-55 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (255 / 256) globalCoverNode05277 globalCoverNode05286

theorem globalCoverNode05288 : (⟨(127 / 128), 1, (-111 / 64), (-55 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-221 / 128) globalCoverNode05274 globalCoverNode05287

theorem globalCoverNode05289 : (⟨(63 / 64), 1, (-111 / 64), (-55 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (127 / 128) globalCoverNode05055 globalCoverNode05288

theorem globalCoverNode05290 : (⟨(63 / 64), 1, (-7 / 4), (-55 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-111 / 64) globalCoverNode05052 globalCoverNode05289

theorem globalCoverNode05291 : (⟨(31 / 32), 1, (-7 / 4), (-55 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (63 / 64) globalCoverNode05045 globalCoverNode05290

theorem globalCoverNode05292 : (⟨(31 / 32), (63 / 64), (-55 / 32), (-109 / 64)⟩ : Rectangle).Covered :=
  globalBox2650 globalRepelling1193

theorem globalCoverNode05293 : (⟨(31 / 32), (125 / 128), (-109 / 64), (-217 / 128)⟩ : Rectangle).Covered :=
  globalBox2651 globalRepelling1194

theorem globalCoverNode05294 : (⟨(31 / 32), (249 / 256), (-217 / 128), (-433 / 256)⟩ : Rectangle).Covered :=
  globalBox2652 globalRepelling1195

theorem globalCoverNode05295 : (⟨(31 / 32), (497 / 512), (-433 / 256), (-865 / 512)⟩ : Rectangle).Covered :=
  globalBox2653 globalRepelling1196

theorem globalCoverNode05296 : (⟨(31 / 32), (497 / 512), (-865 / 512), (-27 / 16)⟩ : Rectangle).Covered :=
  globalBox2654 globalRepelling1197

theorem globalCoverNode05297 : (⟨(31 / 32), (497 / 512), (-433 / 256), (-27 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-865 / 512) globalCoverNode05295 globalCoverNode05296

theorem globalCoverNode05298 : (⟨(497 / 512), (249 / 256), (-433 / 256), (-865 / 512)⟩ : Rectangle).Covered :=
  globalBox2655 globalRepelling1198

theorem globalCoverNode05299 : (⟨(497 / 512), (249 / 256), (-865 / 512), (-27 / 16)⟩ : Rectangle).Covered :=
  globalBox2656 globalRepelling1199

theorem globalCoverNode05300 : (⟨(497 / 512), (249 / 256), (-433 / 256), (-27 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-865 / 512) globalCoverNode05298 globalCoverNode05299

theorem globalCoverNode05301 : (⟨(31 / 32), (249 / 256), (-433 / 256), (-27 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (497 / 512) globalCoverNode05297 globalCoverNode05300

theorem globalCoverNode05302 : (⟨(31 / 32), (249 / 256), (-217 / 128), (-27 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-433 / 256) globalCoverNode05294 globalCoverNode05301

theorem globalCoverNode05303 : (⟨(249 / 256), (125 / 128), (-217 / 128), (-433 / 256)⟩ : Rectangle).Covered :=
  globalBox2657 globalRepelling1200

theorem globalCoverNode05304 : (⟨(249 / 256), (125 / 128), (-433 / 256), (-27 / 16)⟩ : Rectangle).Covered :=
  globalBox2658 globalRepelling1201

theorem globalCoverNode05305 : (⟨(249 / 256), (125 / 128), (-217 / 128), (-27 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-433 / 256) globalCoverNode05303 globalCoverNode05304

theorem globalCoverNode05306 : (⟨(31 / 32), (125 / 128), (-217 / 128), (-27 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (249 / 256) globalCoverNode05302 globalCoverNode05305

theorem globalCoverNode05307 : (⟨(31 / 32), (125 / 128), (-109 / 64), (-27 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-217 / 128) globalCoverNode05293 globalCoverNode05306

theorem globalCoverNode05308 : (⟨(125 / 128), (63 / 64), (-109 / 64), (-217 / 128)⟩ : Rectangle).Covered :=
  globalBox2659 globalRepelling1202

theorem globalCoverNode05309 : (⟨(125 / 128), (63 / 64), (-217 / 128), (-27 / 16)⟩ : Rectangle).Covered :=
  globalBox2660 globalRepelling1203

theorem globalCoverNode05310 : (⟨(125 / 128), (63 / 64), (-109 / 64), (-27 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-217 / 128) globalCoverNode05308 globalCoverNode05309

theorem globalCoverNode05311 : (⟨(31 / 32), (63 / 64), (-109 / 64), (-27 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (125 / 128) globalCoverNode05307 globalCoverNode05310

theorem globalCoverNode05312 : (⟨(31 / 32), (63 / 64), (-55 / 32), (-27 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-109 / 64) globalCoverNode05292 globalCoverNode05311

theorem globalCoverNode05313 : (⟨(63 / 64), (127 / 128), (-55 / 32), (-219 / 128)⟩ : Rectangle).Covered :=
  globalBox2661 globalRepelling1204

theorem globalCoverNode05314 : (⟨(63 / 64), (127 / 128), (-219 / 128), (-109 / 64)⟩ : Rectangle).Covered :=
  globalBox2662 globalRepelling1205

theorem globalCoverNode05315 : (⟨(63 / 64), (127 / 128), (-55 / 32), (-109 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-219 / 128) globalCoverNode05313 globalCoverNode05314

theorem globalCoverNode05316 : (⟨(127 / 128), 1, (-55 / 32), (-219 / 128)⟩ : Rectangle).Covered :=
  globalBox2663 globalRepelling1206

theorem globalCoverNode05317 : (⟨(127 / 128), 1, (-219 / 128), (-109 / 64)⟩ : Rectangle).Covered :=
  globalBox2664 globalRepelling1207

theorem globalCoverNode05318 : (⟨(127 / 128), 1, (-55 / 32), (-109 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-219 / 128) globalCoverNode05316 globalCoverNode05317

theorem globalCoverNode05319 : (⟨(63 / 64), 1, (-55 / 32), (-109 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (127 / 128) globalCoverNode05315 globalCoverNode05318

theorem globalCoverNode05320 : (⟨(63 / 64), 1, (-109 / 64), (-27 / 16)⟩ : Rectangle).Covered :=
  globalBox2665 globalRepelling1208

theorem globalCoverNode05321 : (⟨(63 / 64), 1, (-55 / 32), (-27 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-109 / 64) globalCoverNode05319 globalCoverNode05320

theorem globalCoverNode05322 : (⟨(31 / 32), 1, (-55 / 32), (-27 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (63 / 64) globalCoverNode05312 globalCoverNode05321

theorem globalCoverNode05323 : (⟨(31 / 32), 1, (-7 / 4), (-27 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-55 / 32) globalCoverNode05291 globalCoverNode05322

theorem globalCoverNode05324 : (⟨(15 / 16), 1, (-7 / 4), (-27 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (31 / 32) globalCoverNode05042 globalCoverNode05323

theorem globalCoverNode05325 : (⟨(15 / 16), (121 / 128), (-27 / 16), (-215 / 128)⟩ : Rectangle).Covered :=
  globalBox2666 globalEscape1371

theorem globalCoverNode05326 : (⟨(15 / 16), (121 / 128), (-215 / 128), (-107 / 64)⟩ : Rectangle).Covered :=
  globalBox2667 globalRepelling1209

theorem globalCoverNode05327 : (⟨(15 / 16), (121 / 128), (-27 / 16), (-107 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-215 / 128) globalCoverNode05325 globalCoverNode05326

theorem globalCoverNode05328 : (⟨(121 / 128), (61 / 64), (-27 / 16), (-215 / 128)⟩ : Rectangle).Covered :=
  globalBox2668 globalEscape1372

theorem globalCoverNode05329 : (⟨(121 / 128), (61 / 64), (-215 / 128), (-107 / 64)⟩ : Rectangle).Covered :=
  globalBox2669 globalRepelling1210

theorem globalCoverNode05330 : (⟨(121 / 128), (61 / 64), (-27 / 16), (-107 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-215 / 128) globalCoverNode05328 globalCoverNode05329

theorem globalCoverNode05331 : (⟨(15 / 16), (61 / 64), (-27 / 16), (-107 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (121 / 128) globalCoverNode05327 globalCoverNode05330

theorem globalCoverNode05332 : (⟨(15 / 16), (61 / 64), (-107 / 64), (-53 / 32)⟩ : Rectangle).Covered :=
  globalBox2670 globalRepelling1211

theorem globalCoverNode05333 : (⟨(15 / 16), (61 / 64), (-27 / 16), (-53 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-107 / 64) globalCoverNode05331 globalCoverNode05332

theorem globalCoverNode05334 : (⟨(61 / 64), (245 / 256), (-27 / 16), (-431 / 256)⟩ : Rectangle).Covered :=
  globalBox2671 globalEscape1373

theorem globalCoverNode05335 : (⟨(61 / 64), (245 / 256), (-431 / 256), (-215 / 128)⟩ : Rectangle).Covered :=
  globalBox2672 globalEscape1374

theorem globalCoverNode05336 : (⟨(61 / 64), (245 / 256), (-27 / 16), (-215 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-431 / 256) globalCoverNode05334 globalCoverNode05335

theorem globalCoverNode05337 : (⟨(245 / 256), (123 / 128), (-27 / 16), (-431 / 256)⟩ : Rectangle).Covered :=
  globalBox2673 globalEscape1375

theorem globalCoverNode05338 : (⟨(245 / 256), (123 / 128), (-431 / 256), (-215 / 128)⟩ : Rectangle).Covered :=
  globalBox2674 globalRepelling1212

theorem globalCoverNode05339 : (⟨(245 / 256), (123 / 128), (-27 / 16), (-215 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-431 / 256) globalCoverNode05337 globalCoverNode05338

theorem globalCoverNode05340 : (⟨(61 / 64), (123 / 128), (-27 / 16), (-215 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (245 / 256) globalCoverNode05336 globalCoverNode05339

theorem globalCoverNode05341 : (⟨(61 / 64), (123 / 128), (-215 / 128), (-107 / 64)⟩ : Rectangle).Covered :=
  globalBox2675 globalRepelling1213

theorem globalCoverNode05342 : (⟨(61 / 64), (123 / 128), (-27 / 16), (-107 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-215 / 128) globalCoverNode05340 globalCoverNode05341

theorem globalCoverNode05343 : (⟨(123 / 128), (493 / 512), (-27 / 16), (-431 / 256)⟩ : Rectangle).Covered :=
  globalBox2676 globalEscape1376

theorem globalCoverNode05344 : (⟨(493 / 512), (247 / 256), (-27 / 16), (-863 / 512)⟩ : Rectangle).Covered :=
  globalBox2677 globalEscape1377

theorem globalCoverNode05345 : (⟨(493 / 512), (247 / 256), (-863 / 512), (-431 / 256)⟩ : Rectangle).Covered :=
  globalBox2678 globalEscape1378

theorem globalCoverNode05346 : (⟨(493 / 512), (247 / 256), (-27 / 16), (-431 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-863 / 512) globalCoverNode05344 globalCoverNode05345

theorem globalCoverNode05347 : (⟨(123 / 128), (247 / 256), (-27 / 16), (-431 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (493 / 512) globalCoverNode05343 globalCoverNode05346

theorem globalCoverNode05348 : (⟨(123 / 128), (493 / 512), (-431 / 256), (-861 / 512)⟩ : Rectangle).Covered :=
  globalBox2679 globalEscape1379

theorem globalCoverNode05349 : (⟨(123 / 128), (493 / 512), (-861 / 512), (-215 / 128)⟩ : Rectangle).Covered :=
  globalBox2680 globalEscape1380

theorem globalCoverNode05350 : (⟨(123 / 128), (493 / 512), (-431 / 256), (-215 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-861 / 512) globalCoverNode05348 globalCoverNode05349

theorem globalCoverNode05351 : (⟨(493 / 512), (247 / 256), (-431 / 256), (-861 / 512)⟩ : Rectangle).Covered :=
  globalBox2681 globalRepelling1214

theorem globalCoverNode05352 : (⟨(493 / 512), (247 / 256), (-861 / 512), (-215 / 128)⟩ : Rectangle).Covered :=
  globalBox2682 globalRepelling1215

theorem globalCoverNode05353 : (⟨(493 / 512), (247 / 256), (-431 / 256), (-215 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-861 / 512) globalCoverNode05351 globalCoverNode05352

theorem globalCoverNode05354 : (⟨(123 / 128), (247 / 256), (-431 / 256), (-215 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (493 / 512) globalCoverNode05350 globalCoverNode05353

theorem globalCoverNode05355 : (⟨(123 / 128), (247 / 256), (-27 / 16), (-215 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-431 / 256) globalCoverNode05347 globalCoverNode05354

theorem globalCoverNode05356 : (⟨(247 / 256), (495 / 512), (-27 / 16), (-863 / 512)⟩ : Rectangle).Covered :=
  globalBox2683 globalEscape1381

theorem globalCoverNode05357 : (⟨(247 / 256), (989 / 1024), (-863 / 512), (-431 / 256)⟩ : Rectangle).Covered :=
  globalBox2684 globalEscape1382

theorem globalCoverNode05358 : (⟨(989 / 1024), (495 / 512), (-863 / 512), (-1725 / 1024)⟩ : Rectangle).Covered :=
  globalBox2685 globalEscape1383

theorem globalCoverNode05359 : (⟨(989 / 1024), (495 / 512), (-1725 / 1024), (-431 / 256)⟩ : Rectangle).Covered :=
  globalBox2686 globalEscape1384

theorem globalCoverNode05360 : (⟨(989 / 1024), (495 / 512), (-863 / 512), (-431 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1725 / 1024) globalCoverNode05358 globalCoverNode05359

theorem globalCoverNode05361 : (⟨(247 / 256), (495 / 512), (-863 / 512), (-431 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (989 / 1024) globalCoverNode05357 globalCoverNode05360

theorem globalCoverNode05362 : (⟨(247 / 256), (495 / 512), (-27 / 16), (-431 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-863 / 512) globalCoverNode05356 globalCoverNode05361

theorem globalCoverNode05363 : (⟨(495 / 512), (991 / 1024), (-27 / 16), (-1727 / 1024)⟩ : Rectangle).Covered :=
  globalBox2687 globalEscape1385

theorem globalCoverNode05364 : (⟨(495 / 512), (991 / 1024), (-1727 / 1024), (-863 / 512)⟩ : Rectangle).Covered :=
  globalBox2688 globalEscape1386

theorem globalCoverNode05365 : (⟨(495 / 512), (991 / 1024), (-27 / 16), (-863 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1727 / 1024) globalCoverNode05363 globalCoverNode05364

theorem globalCoverNode05366 : (⟨(991 / 1024), (31 / 32), (-27 / 16), (-1727 / 1024)⟩ : Rectangle).Covered :=
  globalBox2689 globalRepelling1216

theorem globalCoverNode05367 : (⟨(991 / 1024), (31 / 32), (-1727 / 1024), (-863 / 512)⟩ : Rectangle).Covered :=
  globalBox2690 globalRepelling1217

theorem globalCoverNode05368 : (⟨(991 / 1024), (31 / 32), (-27 / 16), (-863 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1727 / 1024) globalCoverNode05366 globalCoverNode05367

theorem globalCoverNode05369 : (⟨(495 / 512), (31 / 32), (-27 / 16), (-863 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (991 / 1024) globalCoverNode05365 globalCoverNode05368

theorem globalCoverNode05370 : (⟨(495 / 512), (1981 / 2048), (-863 / 512), (-1725 / 1024)⟩ : Rectangle).Covered :=
  globalBox2691 globalEscape1387

theorem globalCoverNode05371 : (⟨(1981 / 2048), (991 / 1024), (-863 / 512), (-3451 / 2048)⟩ : Rectangle).Covered :=
  globalBox2692 globalEscape1388

theorem globalCoverNode05372 : (⟨(1981 / 2048), (3963 / 4096), (-3451 / 2048), (-1725 / 1024)⟩ : Rectangle).Covered :=
  globalBox2693 globalEscape1389

theorem globalCoverNode05373 : (⟨(3963 / 4096), (991 / 1024), (-3451 / 2048), (-1725 / 1024)⟩ : Rectangle).Covered :=
  globalBox2694 globalEscape1390

theorem globalCoverNode05374 : (⟨(1981 / 2048), (991 / 1024), (-3451 / 2048), (-1725 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (3963 / 4096) globalCoverNode05372 globalCoverNode05373

theorem globalCoverNode05375 : (⟨(1981 / 2048), (991 / 1024), (-863 / 512), (-1725 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-3451 / 2048) globalCoverNode05371 globalCoverNode05374

end Submission.Obl.characteristic_ray_cover_lower_half.GlobalParameterCover
