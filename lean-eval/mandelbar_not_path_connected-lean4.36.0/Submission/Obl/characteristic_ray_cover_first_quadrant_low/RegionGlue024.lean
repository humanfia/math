import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalBoxBatch024
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalBoxBatch025
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalNotCommonCertificates
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalRepellingBatch0177
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalRepellingBatch0178
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalRepellingBatch0179
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalRepellingBatch0180
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalRepellingBatch0181
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalRepellingBatch0182
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalRepellingBatch0183
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalRepellingBatch0184
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalRepellingBatch0185
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalRepellingBatch0186
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalRepellingBatch0187
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalRepellingBatch0188
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalRepellingBatch0189
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalRepellingBatch0190
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalRepellingBatch0191
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalRepellingBatch0192
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.RegionGlue023

open Submission.Obl.attachment_periodic_access_height
open Complex Set Filter Topology Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalParameterCover

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalCoverNode06144 : (⟨(37 / 128), (19 / 64), (55 / 64), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (111 / 128) globalCoverNode06138 globalCoverNode06143

theorem globalCoverNode06145 : (⟨(9 / 32), (19 / 64), (55 / 64), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (37 / 128) globalCoverNode06131 globalCoverNode06144

theorem globalCoverNode06146 : (⟨(9 / 32), (19 / 64), (27 / 32), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (55 / 64) globalCoverNode06124 globalCoverNode06145

theorem globalCoverNode06147 : (⟨(19 / 64), (77 / 256), (27 / 32), (217 / 256)⟩ : Rectangle).Covered :=
  globalBox3078 globalRepelling1419

theorem globalCoverNode06148 : (⟨(19 / 64), (77 / 256), (217 / 256), (109 / 128)⟩ : Rectangle).Covered :=
  globalBox3079 globalRepelling1420

theorem globalCoverNode06149 : (⟨(19 / 64), (77 / 256), (27 / 32), (109 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (217 / 256) globalCoverNode06147 globalCoverNode06148

theorem globalCoverNode06150 : (⟨(77 / 256), (39 / 128), (27 / 32), (217 / 256)⟩ : Rectangle).Covered :=
  globalBox3080 globalRepelling1421

theorem globalCoverNode06151 : (⟨(77 / 256), (155 / 512), (217 / 256), (435 / 512)⟩ : Rectangle).Covered :=
  globalBox3081 globalRepelling1422

theorem globalCoverNode06152 : (⟨(77 / 256), (155 / 512), (435 / 512), (109 / 128)⟩ : Rectangle).Covered :=
  globalBox3082 globalRepelling1423

theorem globalCoverNode06153 : (⟨(77 / 256), (155 / 512), (217 / 256), (109 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (435 / 512) globalCoverNode06151 globalCoverNode06152

theorem globalCoverNode06154 : (⟨(155 / 512), (39 / 128), (217 / 256), (435 / 512)⟩ : Rectangle).Covered :=
  globalBox3083 globalRepelling1424

theorem globalCoverNode06155 : (⟨(155 / 512), (39 / 128), (435 / 512), (109 / 128)⟩ : Rectangle).Covered :=
  globalBox3084 globalRepelling1425

theorem globalCoverNode06156 : (⟨(155 / 512), (39 / 128), (217 / 256), (109 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (435 / 512) globalCoverNode06154 globalCoverNode06155

theorem globalCoverNode06157 : (⟨(77 / 256), (39 / 128), (217 / 256), (109 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (155 / 512) globalCoverNode06153 globalCoverNode06156

theorem globalCoverNode06158 : (⟨(77 / 256), (39 / 128), (27 / 32), (109 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (217 / 256) globalCoverNode06150 globalCoverNode06157

theorem globalCoverNode06159 : (⟨(19 / 64), (39 / 128), (27 / 32), (109 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (77 / 256) globalCoverNode06149 globalCoverNode06158

theorem globalCoverNode06160 : (⟨(19 / 64), (77 / 256), (109 / 128), (219 / 256)⟩ : Rectangle).Covered :=
  globalBox3085 globalRepelling1426

theorem globalCoverNode06161 : (⟨(19 / 64), (77 / 256), (219 / 256), (55 / 64)⟩ : Rectangle).Covered :=
  globalBox3086 globalRepelling1427

theorem globalCoverNode06162 : (⟨(19 / 64), (77 / 256), (109 / 128), (55 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (219 / 256) globalCoverNode06160 globalCoverNode06161

theorem globalCoverNode06163 : (⟨(77 / 256), (155 / 512), (109 / 128), (437 / 512)⟩ : Rectangle).Covered :=
  globalBox3087 globalRepelling1428

theorem globalCoverNode06164 : (⟨(77 / 256), (155 / 512), (437 / 512), (219 / 256)⟩ : Rectangle).Covered :=
  globalBox3088 globalRepelling1429

theorem globalCoverNode06165 : (⟨(77 / 256), (155 / 512), (109 / 128), (219 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (437 / 512) globalCoverNode06163 globalCoverNode06164

theorem globalCoverNode06166 : (⟨(155 / 512), (39 / 128), (109 / 128), (437 / 512)⟩ : Rectangle).Covered :=
  globalBox3089 globalRepelling1430

theorem globalCoverNode06167 : (⟨(155 / 512), (39 / 128), (437 / 512), (219 / 256)⟩ : Rectangle).Covered :=
  globalBox3090 globalRepelling1431

theorem globalCoverNode06168 : (⟨(155 / 512), (39 / 128), (109 / 128), (219 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (437 / 512) globalCoverNode06166 globalCoverNode06167

theorem globalCoverNode06169 : (⟨(77 / 256), (39 / 128), (109 / 128), (219 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (155 / 512) globalCoverNode06165 globalCoverNode06168

theorem globalCoverNode06170 : (⟨(77 / 256), (39 / 128), (219 / 256), (55 / 64)⟩ : Rectangle).Covered :=
  globalBox3091 globalRepelling1432

theorem globalCoverNode06171 : (⟨(77 / 256), (39 / 128), (109 / 128), (55 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (219 / 256) globalCoverNode06169 globalCoverNode06170

theorem globalCoverNode06172 : (⟨(19 / 64), (39 / 128), (109 / 128), (55 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (77 / 256) globalCoverNode06162 globalCoverNode06171

theorem globalCoverNode06173 : (⟨(19 / 64), (39 / 128), (27 / 32), (55 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (109 / 128) globalCoverNode06159 globalCoverNode06172

theorem globalCoverNode06174 : (⟨(39 / 128), (79 / 256), (27 / 32), (217 / 256)⟩ : Rectangle).Covered :=
  globalBox3092 globalRepelling1433

theorem globalCoverNode06175 : (⟨(39 / 128), (157 / 512), (217 / 256), (435 / 512)⟩ : Rectangle).Covered :=
  globalBox3093 globalRepelling1434

theorem globalCoverNode06176 : (⟨(39 / 128), (157 / 512), (435 / 512), (109 / 128)⟩ : Rectangle).Covered :=
  globalBox3094 globalRepelling1435

theorem globalCoverNode06177 : (⟨(39 / 128), (157 / 512), (217 / 256), (109 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (435 / 512) globalCoverNode06175 globalCoverNode06176

theorem globalCoverNode06178 : (⟨(157 / 512), (79 / 256), (217 / 256), (435 / 512)⟩ : Rectangle).Covered :=
  globalBox3095 globalRepelling1436

theorem globalCoverNode06179 : (⟨(157 / 512), (79 / 256), (435 / 512), (109 / 128)⟩ : Rectangle).Covered :=
  globalBox3096 globalRepelling1437

theorem globalCoverNode06180 : (⟨(157 / 512), (79 / 256), (217 / 256), (109 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (435 / 512) globalCoverNode06178 globalCoverNode06179

theorem globalCoverNode06181 : (⟨(39 / 128), (79 / 256), (217 / 256), (109 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (157 / 512) globalCoverNode06177 globalCoverNode06180

theorem globalCoverNode06182 : (⟨(39 / 128), (79 / 256), (27 / 32), (109 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (217 / 256) globalCoverNode06174 globalCoverNode06181

theorem globalCoverNode06183 : (⟨(79 / 256), (5 / 16), (27 / 32), (217 / 256)⟩ : Rectangle).Covered :=
  globalBox3097 globalRepelling1438

theorem globalCoverNode06184 : (⟨(79 / 256), (5 / 16), (217 / 256), (109 / 128)⟩ : Rectangle).Covered :=
  globalBox3098 globalRepelling1439

theorem globalCoverNode06185 : (⟨(79 / 256), (5 / 16), (27 / 32), (109 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (217 / 256) globalCoverNode06183 globalCoverNode06184

theorem globalCoverNode06186 : (⟨(39 / 128), (5 / 16), (27 / 32), (109 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (79 / 256) globalCoverNode06182 globalCoverNode06185

theorem globalCoverNode06187 : (⟨(39 / 128), (313 / 1024), (109 / 128), (873 / 1024)⟩ : Rectangle).Covered :=
  globalBox3099 globalRepelling1440

theorem globalCoverNode06188 : (⟨(39 / 128), (313 / 1024), (873 / 1024), (437 / 512)⟩ : Rectangle).Covered :=
  globalBox3100 globalRepelling1441

theorem globalCoverNode06189 : (⟨(39 / 128), (313 / 1024), (109 / 128), (437 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (873 / 1024) globalCoverNode06187 globalCoverNode06188

theorem globalCoverNode06190 : (⟨(313 / 1024), (157 / 512), (109 / 128), (873 / 1024)⟩ : Rectangle).Covered :=
  globalBox3101 globalRepelling1442

theorem globalCoverNode06191 : (⟨(313 / 1024), (157 / 512), (873 / 1024), (437 / 512)⟩ : Rectangle).Covered :=
  globalBox3102 globalRepelling1443

theorem globalCoverNode06192 : (⟨(313 / 1024), (157 / 512), (109 / 128), (437 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (873 / 1024) globalCoverNode06190 globalCoverNode06191

theorem globalCoverNode06193 : (⟨(39 / 128), (157 / 512), (109 / 128), (437 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (313 / 1024) globalCoverNode06189 globalCoverNode06192

theorem globalCoverNode06194 : (⟨(39 / 128), (313 / 1024), (437 / 512), (875 / 1024)⟩ : Rectangle).Covered :=
  globalBox3103 globalRepelling1444

theorem globalCoverNode06195 : (⟨(39 / 128), (313 / 1024), (875 / 1024), (219 / 256)⟩ : Rectangle).Covered :=
  globalBox3104 globalRepelling1445

theorem globalCoverNode06196 : (⟨(39 / 128), (313 / 1024), (437 / 512), (219 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (875 / 1024) globalCoverNode06194 globalCoverNode06195

theorem globalCoverNode06197 : (⟨(313 / 1024), (157 / 512), (437 / 512), (875 / 1024)⟩ : Rectangle).Covered :=
  globalBox3105 globalRepelling1446

theorem globalCoverNode06198 : (⟨(313 / 1024), (157 / 512), (875 / 1024), (219 / 256)⟩ : Rectangle).Covered :=
  globalBox3106 globalRepelling1447

theorem globalCoverNode06199 : (⟨(313 / 1024), (157 / 512), (437 / 512), (219 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (875 / 1024) globalCoverNode06197 globalCoverNode06198

theorem globalCoverNode06200 : (⟨(39 / 128), (157 / 512), (437 / 512), (219 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (313 / 1024) globalCoverNode06196 globalCoverNode06199

theorem globalCoverNode06201 : (⟨(39 / 128), (157 / 512), (109 / 128), (219 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (437 / 512) globalCoverNode06193 globalCoverNode06200

theorem globalCoverNode06202 : (⟨(157 / 512), (79 / 256), (109 / 128), (437 / 512)⟩ : Rectangle).Covered :=
  globalBox3107 globalRepelling1448

theorem globalCoverNode06203 : (⟨(157 / 512), (315 / 1024), (437 / 512), (875 / 1024)⟩ : Rectangle).Covered :=
  globalBox3108 globalRepelling1449

theorem globalCoverNode06204 : (⟨(157 / 512), (629 / 2048), (875 / 1024), (1751 / 2048)⟩ : Rectangle).Covered :=
  globalBox3109 globalRepelling1450

theorem globalCoverNode06205 : (⟨(157 / 512), (629 / 2048), (1751 / 2048), (219 / 256)⟩ : Rectangle).Covered :=
  globalBox3110 globalRepelling1451

theorem globalCoverNode06206 : (⟨(157 / 512), (629 / 2048), (875 / 1024), (219 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1751 / 2048) globalCoverNode06204 globalCoverNode06205

theorem globalCoverNode06207 : (⟨(629 / 2048), (315 / 1024), (875 / 1024), (1751 / 2048)⟩ : Rectangle).Covered :=
  globalBox3111 globalRepelling1452

theorem globalCoverNode06208 : (⟨(629 / 2048), (315 / 1024), (1751 / 2048), (219 / 256)⟩ : Rectangle).Covered :=
  globalBox3112 globalRepelling1453

theorem globalCoverNode06209 : (⟨(629 / 2048), (315 / 1024), (875 / 1024), (219 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1751 / 2048) globalCoverNode06207 globalCoverNode06208

theorem globalCoverNode06210 : (⟨(157 / 512), (315 / 1024), (875 / 1024), (219 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (629 / 2048) globalCoverNode06206 globalCoverNode06209

theorem globalCoverNode06211 : (⟨(157 / 512), (315 / 1024), (437 / 512), (219 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (875 / 1024) globalCoverNode06203 globalCoverNode06210

theorem globalCoverNode06212 : (⟨(315 / 1024), (79 / 256), (437 / 512), (875 / 1024)⟩ : Rectangle).Covered :=
  globalBox3113 globalRepelling1454

theorem globalCoverNode06213 : (⟨(315 / 1024), (631 / 2048), (875 / 1024), (1751 / 2048)⟩ : Rectangle).Covered :=
  globalBox3114 globalRepelling1455

theorem globalCoverNode06214 : (⟨(315 / 1024), (631 / 2048), (1751 / 2048), (219 / 256)⟩ : Rectangle).Covered :=
  globalBox3115 globalRepelling1456

theorem globalCoverNode06215 : (⟨(315 / 1024), (631 / 2048), (875 / 1024), (219 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1751 / 2048) globalCoverNode06213 globalCoverNode06214

theorem globalCoverNode06216 : (⟨(631 / 2048), (79 / 256), (875 / 1024), (1751 / 2048)⟩ : Rectangle).Covered :=
  globalBox3116 globalRepelling1457

theorem globalCoverNode06217 : (⟨(631 / 2048), (79 / 256), (1751 / 2048), (219 / 256)⟩ : Rectangle).Covered :=
  globalBox3117 globalRepelling1458

theorem globalCoverNode06218 : (⟨(631 / 2048), (79 / 256), (875 / 1024), (219 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1751 / 2048) globalCoverNode06216 globalCoverNode06217

theorem globalCoverNode06219 : (⟨(315 / 1024), (79 / 256), (875 / 1024), (219 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (631 / 2048) globalCoverNode06215 globalCoverNode06218

theorem globalCoverNode06220 : (⟨(315 / 1024), (79 / 256), (437 / 512), (219 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (875 / 1024) globalCoverNode06212 globalCoverNode06219

theorem globalCoverNode06221 : (⟨(157 / 512), (79 / 256), (437 / 512), (219 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (315 / 1024) globalCoverNode06211 globalCoverNode06220

theorem globalCoverNode06222 : (⟨(157 / 512), (79 / 256), (109 / 128), (219 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (437 / 512) globalCoverNode06202 globalCoverNode06221

theorem globalCoverNode06223 : (⟨(39 / 128), (79 / 256), (109 / 128), (219 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (157 / 512) globalCoverNode06201 globalCoverNode06222

theorem globalCoverNode06224 : (⟨(39 / 128), (157 / 512), (219 / 256), (439 / 512)⟩ : Rectangle).Covered :=
  globalBox3118 globalRepelling1459

theorem globalCoverNode06225 : (⟨(39 / 128), (157 / 512), (439 / 512), (55 / 64)⟩ : Rectangle).Covered :=
  globalBox3119 globalRepelling1460

theorem globalCoverNode06226 : (⟨(39 / 128), (157 / 512), (219 / 256), (55 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (439 / 512) globalCoverNode06224 globalCoverNode06225

theorem globalCoverNode06227 : (⟨(157 / 512), (315 / 1024), (219 / 256), (877 / 1024)⟩ : Rectangle).Covered :=
  globalBox3120 globalRepelling1461

theorem globalCoverNode06228 : (⟨(157 / 512), (315 / 1024), (877 / 1024), (439 / 512)⟩ : Rectangle).Covered :=
  globalBox3121 globalRepelling1462

theorem globalCoverNode06229 : (⟨(157 / 512), (315 / 1024), (219 / 256), (439 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (877 / 1024) globalCoverNode06227 globalCoverNode06228

theorem globalCoverNode06230 : (⟨(315 / 1024), (631 / 2048), (219 / 256), (1753 / 2048)⟩ : Rectangle).Covered :=
  globalBox3122 globalRepelling1463

theorem globalCoverNode06231 : (⟨(315 / 1024), (631 / 2048), (1753 / 2048), (877 / 1024)⟩ : Rectangle).Covered :=
  globalBox3123 globalRepelling1464

theorem globalCoverNode06232 : (⟨(315 / 1024), (631 / 2048), (219 / 256), (877 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1753 / 2048) globalCoverNode06230 globalCoverNode06231

theorem globalCoverNode06233 : (⟨(631 / 2048), (79 / 256), (219 / 256), (1753 / 2048)⟩ : Rectangle).Covered :=
  globalBox3124 globalRepelling1465

theorem globalCoverNode06234 : (⟨(631 / 2048), (1263 / 4096), (1753 / 2048), (3507 / 4096)⟩ : Rectangle).Covered :=
  globalBox3125 globalRepelling1466

theorem globalCoverNode06235 : (⟨(631 / 2048), (1263 / 4096), (3507 / 4096), (877 / 1024)⟩ : Rectangle).Covered :=
  globalBox3126 globalRepelling1467

theorem globalCoverNode06236 : (⟨(631 / 2048), (1263 / 4096), (1753 / 2048), (877 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3507 / 4096) globalCoverNode06234 globalCoverNode06235

theorem globalCoverNode06237 : (⟨(1263 / 4096), (79 / 256), (1753 / 2048), (3507 / 4096)⟩ : Rectangle).Covered :=
  globalBox3127 globalRepelling1468

theorem globalCoverNode06238 : (⟨(1263 / 4096), (79 / 256), (3507 / 4096), (877 / 1024)⟩ : Rectangle).Covered :=
  globalBox3128 globalRepelling1469

theorem globalCoverNode06239 : (⟨(1263 / 4096), (79 / 256), (1753 / 2048), (877 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3507 / 4096) globalCoverNode06237 globalCoverNode06238

theorem globalCoverNode06240 : (⟨(631 / 2048), (79 / 256), (1753 / 2048), (877 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1263 / 4096) globalCoverNode06236 globalCoverNode06239

theorem globalCoverNode06241 : (⟨(631 / 2048), (79 / 256), (219 / 256), (877 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1753 / 2048) globalCoverNode06233 globalCoverNode06240

theorem globalCoverNode06242 : (⟨(315 / 1024), (79 / 256), (219 / 256), (877 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (631 / 2048) globalCoverNode06232 globalCoverNode06241

theorem globalCoverNode06243 : (⟨(315 / 1024), (631 / 2048), (877 / 1024), (1755 / 2048)⟩ : Rectangle).Covered :=
  globalBox3129 globalRepelling1470

theorem globalCoverNode06244 : (⟨(315 / 1024), (631 / 2048), (1755 / 2048), (439 / 512)⟩ : Rectangle).Covered :=
  globalBox3130 globalRepelling1471

theorem globalCoverNode06245 : (⟨(315 / 1024), (631 / 2048), (877 / 1024), (439 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1755 / 2048) globalCoverNode06243 globalCoverNode06244

theorem globalCoverNode06246 : (⟨(631 / 2048), (1263 / 4096), (877 / 1024), (3509 / 4096)⟩ : Rectangle).Covered :=
  globalBox3131 globalRepelling1472

theorem globalCoverNode06247 : (⟨(631 / 2048), (1263 / 4096), (3509 / 4096), (1755 / 2048)⟩ : Rectangle).Covered :=
  globalBox3132 globalRepelling1473

theorem globalCoverNode06248 : (⟨(631 / 2048), (1263 / 4096), (877 / 1024), (1755 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3509 / 4096) globalCoverNode06246 globalCoverNode06247

theorem globalCoverNode06249 : (⟨(1263 / 4096), (79 / 256), (877 / 1024), (3509 / 4096)⟩ : Rectangle).Covered :=
  globalBox3133 globalRepelling1474

theorem globalCoverNode06250 : (⟨(1263 / 4096), (79 / 256), (3509 / 4096), (1755 / 2048)⟩ : Rectangle).Covered :=
  globalBox3134 globalRepelling1475

theorem globalCoverNode06251 : (⟨(1263 / 4096), (79 / 256), (877 / 1024), (1755 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3509 / 4096) globalCoverNode06249 globalCoverNode06250

theorem globalCoverNode06252 : (⟨(631 / 2048), (79 / 256), (877 / 1024), (1755 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1263 / 4096) globalCoverNode06248 globalCoverNode06251

theorem globalCoverNode06253 : (⟨(631 / 2048), (79 / 256), (1755 / 2048), (439 / 512)⟩ : Rectangle).Covered :=
  globalBox3135 globalRepelling1476

theorem globalCoverNode06254 : (⟨(631 / 2048), (79 / 256), (877 / 1024), (439 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1755 / 2048) globalCoverNode06252 globalCoverNode06253

theorem globalCoverNode06255 : (⟨(315 / 1024), (79 / 256), (877 / 1024), (439 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (631 / 2048) globalCoverNode06245 globalCoverNode06254

theorem globalCoverNode06256 : (⟨(315 / 1024), (79 / 256), (219 / 256), (439 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (877 / 1024) globalCoverNode06242 globalCoverNode06255

theorem globalCoverNode06257 : (⟨(157 / 512), (79 / 256), (219 / 256), (439 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (315 / 1024) globalCoverNode06229 globalCoverNode06256

theorem globalCoverNode06258 : (⟨(157 / 512), (315 / 1024), (439 / 512), (879 / 1024)⟩ : Rectangle).Covered :=
  globalBox3136 globalRepelling1477

theorem globalCoverNode06259 : (⟨(157 / 512), (315 / 1024), (879 / 1024), (55 / 64)⟩ : Rectangle).Covered :=
  globalBox3137 globalRepelling1478

theorem globalCoverNode06260 : (⟨(157 / 512), (315 / 1024), (439 / 512), (55 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (879 / 1024) globalCoverNode06258 globalCoverNode06259

theorem globalCoverNode06261 : (⟨(315 / 1024), (79 / 256), (439 / 512), (879 / 1024)⟩ : Rectangle).Covered :=
  globalBox3138 globalRepelling1479

theorem globalCoverNode06262 : (⟨(315 / 1024), (79 / 256), (879 / 1024), (55 / 64)⟩ : Rectangle).Covered :=
  globalBox3139 globalRepelling1480

theorem globalCoverNode06263 : (⟨(315 / 1024), (79 / 256), (439 / 512), (55 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (879 / 1024) globalCoverNode06261 globalCoverNode06262

theorem globalCoverNode06264 : (⟨(157 / 512), (79 / 256), (439 / 512), (55 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (315 / 1024) globalCoverNode06260 globalCoverNode06263

theorem globalCoverNode06265 : (⟨(157 / 512), (79 / 256), (219 / 256), (55 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (439 / 512) globalCoverNode06257 globalCoverNode06264

theorem globalCoverNode06266 : (⟨(39 / 128), (79 / 256), (219 / 256), (55 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (157 / 512) globalCoverNode06226 globalCoverNode06265

theorem globalCoverNode06267 : (⟨(39 / 128), (79 / 256), (109 / 128), (55 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (219 / 256) globalCoverNode06223 globalCoverNode06266

theorem globalCoverNode06268 : (⟨(79 / 256), (159 / 512), (109 / 128), (437 / 512)⟩ : Rectangle).Covered :=
  globalBox3140 globalRepelling1481

theorem globalCoverNode06269 : (⟨(79 / 256), (159 / 512), (437 / 512), (219 / 256)⟩ : Rectangle).Covered :=
  globalBox3141 globalRepelling1482

theorem globalCoverNode06270 : (⟨(79 / 256), (159 / 512), (109 / 128), (219 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (437 / 512) globalCoverNode06268 globalCoverNode06269

theorem globalCoverNode06271 : (⟨(159 / 512), (5 / 16), (109 / 128), (437 / 512)⟩ : Rectangle).Covered :=
  globalBox3142 globalRepelling1483

theorem globalCoverNode06272 : (⟨(159 / 512), (5 / 16), (437 / 512), (219 / 256)⟩ : Rectangle).Covered :=
  globalBox3143 globalRepelling1484

theorem globalCoverNode06273 : (⟨(159 / 512), (5 / 16), (109 / 128), (219 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (437 / 512) globalCoverNode06271 globalCoverNode06272

theorem globalCoverNode06274 : (⟨(79 / 256), (5 / 16), (109 / 128), (219 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (159 / 512) globalCoverNode06270 globalCoverNode06273

theorem globalCoverNode06275 : (⟨(79 / 256), (633 / 2048), (219 / 256), (1753 / 2048)⟩ : Rectangle).Covered :=
  globalBox3144 globalRepelling1485

theorem globalCoverNode06276 : (⟨(79 / 256), (1265 / 4096), (1753 / 2048), (3507 / 4096)⟩ : Rectangle).Covered :=
  globalBox3145 globalRepelling1486

theorem globalCoverNode06277 : (⟨(79 / 256), (1265 / 4096), (3507 / 4096), (877 / 1024)⟩ : Rectangle).Covered :=
  globalBox3146 globalRepelling1487

theorem globalCoverNode06278 : (⟨(79 / 256), (1265 / 4096), (1753 / 2048), (877 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3507 / 4096) globalCoverNode06276 globalCoverNode06277

theorem globalCoverNode06279 : (⟨(1265 / 4096), (633 / 2048), (1753 / 2048), (3507 / 4096)⟩ : Rectangle).Covered :=
  globalBox3147 globalRepelling1488

theorem globalCoverNode06280 : (⟨(1265 / 4096), (633 / 2048), (3507 / 4096), (877 / 1024)⟩ : Rectangle).Covered :=
  globalBox3148 globalRepelling1489

theorem globalCoverNode06281 : (⟨(1265 / 4096), (633 / 2048), (1753 / 2048), (877 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3507 / 4096) globalCoverNode06279 globalCoverNode06280

theorem globalCoverNode06282 : (⟨(79 / 256), (633 / 2048), (1753 / 2048), (877 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1265 / 4096) globalCoverNode06278 globalCoverNode06281

theorem globalCoverNode06283 : (⟨(79 / 256), (633 / 2048), (219 / 256), (877 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1753 / 2048) globalCoverNode06275 globalCoverNode06282

theorem globalCoverNode06284 : (⟨(633 / 2048), (317 / 1024), (219 / 256), (1753 / 2048)⟩ : Rectangle).Covered :=
  globalBox3149 globalRepelling1490

theorem globalCoverNode06285 : (⟨(633 / 2048), (317 / 1024), (1753 / 2048), (877 / 1024)⟩ : Rectangle).Covered :=
  globalBox3150 globalRepelling1491

theorem globalCoverNode06286 : (⟨(633 / 2048), (317 / 1024), (219 / 256), (877 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1753 / 2048) globalCoverNode06284 globalCoverNode06285

theorem globalCoverNode06287 : (⟨(79 / 256), (317 / 1024), (219 / 256), (877 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (633 / 2048) globalCoverNode06283 globalCoverNode06286

theorem globalCoverNode06288 : (⟨(79 / 256), (2529 / 8192), (877 / 1024), (7017 / 8192)⟩ : Rectangle).Covered :=
  globalBox3151 globalRepelling1492

theorem globalCoverNode06289 : (⟨(79 / 256), (2529 / 8192), (7017 / 8192), (3509 / 4096)⟩ : Rectangle).Covered :=
  globalBox3152 globalRepelling1493

theorem globalCoverNode06290 : (⟨(79 / 256), (2529 / 8192), (877 / 1024), (3509 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7017 / 8192) globalCoverNode06288 globalCoverNode06289

theorem globalCoverNode06291 : (⟨(2529 / 8192), (1265 / 4096), (877 / 1024), (7017 / 8192)⟩ : Rectangle).Covered :=
  globalBox3153 globalRepelling1494

theorem globalCoverNode06292 : (⟨(2529 / 8192), (1265 / 4096), (7017 / 8192), (3509 / 4096)⟩ : Rectangle).Covered :=
  globalBox3154 globalRepelling1495

theorem globalCoverNode06293 : (⟨(2529 / 8192), (1265 / 4096), (877 / 1024), (3509 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7017 / 8192) globalCoverNode06291 globalCoverNode06292

theorem globalCoverNode06294 : (⟨(79 / 256), (1265 / 4096), (877 / 1024), (3509 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (2529 / 8192) globalCoverNode06290 globalCoverNode06293

theorem globalCoverNode06295 : (⟨(79 / 256), (2529 / 8192), (3509 / 4096), (7019 / 8192)⟩ : Rectangle).Covered :=
  globalBox3155 globalRepelling1496

theorem globalCoverNode06296 : (⟨(79 / 256), (2529 / 8192), (7019 / 8192), (1755 / 2048)⟩ : Rectangle).Covered :=
  globalBox3156 globalRepelling1497

theorem globalCoverNode06297 : (⟨(79 / 256), (2529 / 8192), (3509 / 4096), (1755 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7019 / 8192) globalCoverNode06295 globalCoverNode06296

theorem globalCoverNode06298 : (⟨(2529 / 8192), (1265 / 4096), (3509 / 4096), (7019 / 8192)⟩ : Rectangle).Covered :=
  globalBox3157 globalRepelling1498

theorem globalCoverNode06299 : (⟨(2529 / 8192), (1265 / 4096), (7019 / 8192), (1755 / 2048)⟩ : Rectangle).Covered :=
  globalBox3158 globalRepelling1499

theorem globalCoverNode06300 : (⟨(2529 / 8192), (1265 / 4096), (3509 / 4096), (1755 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7019 / 8192) globalCoverNode06298 globalCoverNode06299

theorem globalCoverNode06301 : (⟨(79 / 256), (1265 / 4096), (3509 / 4096), (1755 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (2529 / 8192) globalCoverNode06297 globalCoverNode06300

theorem globalCoverNode06302 : (⟨(79 / 256), (1265 / 4096), (877 / 1024), (1755 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3509 / 4096) globalCoverNode06294 globalCoverNode06301

theorem globalCoverNode06303 : (⟨(1265 / 4096), (633 / 2048), (877 / 1024), (3509 / 4096)⟩ : Rectangle).Covered :=
  globalBox3159 globalRepelling1500

theorem globalCoverNode06304 : (⟨(1265 / 4096), (2531 / 8192), (3509 / 4096), (7019 / 8192)⟩ : Rectangle).Covered :=
  globalBox3160 globalRepelling1501

theorem globalCoverNode06305 : (⟨(1265 / 4096), (5061 / 16384), (7019 / 8192), (14039 / 16384)⟩ : Rectangle).Covered :=
  globalBox3161 globalRepelling1502

theorem globalCoverNode06306 : (⟨(1265 / 4096), (5061 / 16384), (14039 / 16384), (1755 / 2048)⟩ : Rectangle).Covered :=
  globalBox3162 globalRepelling1503

theorem globalCoverNode06307 : (⟨(1265 / 4096), (5061 / 16384), (7019 / 8192), (1755 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (14039 / 16384) globalCoverNode06305 globalCoverNode06306

theorem globalCoverNode06308 : (⟨(5061 / 16384), (2531 / 8192), (7019 / 8192), (14039 / 16384)⟩ : Rectangle).Covered :=
  globalBox3163 globalRepelling1504

theorem globalCoverNode06309 : (⟨(5061 / 16384), (2531 / 8192), (14039 / 16384), (1755 / 2048)⟩ : Rectangle).Covered :=
  globalBox3164 globalRepelling1505

theorem globalCoverNode06310 : (⟨(5061 / 16384), (2531 / 8192), (7019 / 8192), (1755 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (14039 / 16384) globalCoverNode06308 globalCoverNode06309

theorem globalCoverNode06311 : (⟨(1265 / 4096), (2531 / 8192), (7019 / 8192), (1755 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (5061 / 16384) globalCoverNode06307 globalCoverNode06310

theorem globalCoverNode06312 : (⟨(1265 / 4096), (2531 / 8192), (3509 / 4096), (1755 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7019 / 8192) globalCoverNode06304 globalCoverNode06311

theorem globalCoverNode06313 : (⟨(2531 / 8192), (633 / 2048), (3509 / 4096), (7019 / 8192)⟩ : Rectangle).Covered :=
  globalBox3165 globalRepelling1506

theorem globalCoverNode06314 : (⟨(2531 / 8192), (5063 / 16384), (7019 / 8192), (14039 / 16384)⟩ : Rectangle).Covered :=
  globalBox3166 globalRepelling1507

theorem globalCoverNode06315 : (⟨(2531 / 8192), (5063 / 16384), (14039 / 16384), (1755 / 2048)⟩ : Rectangle).Covered :=
  globalBox3167 globalRepelling1508

theorem globalCoverNode06316 : (⟨(2531 / 8192), (5063 / 16384), (7019 / 8192), (1755 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (14039 / 16384) globalCoverNode06314 globalCoverNode06315

theorem globalCoverNode06317 : (⟨(5063 / 16384), (633 / 2048), (7019 / 8192), (14039 / 16384)⟩ : Rectangle).Covered :=
  globalBox3168 globalRepelling1509

theorem globalCoverNode06318 : (⟨(5063 / 16384), (633 / 2048), (14039 / 16384), (1755 / 2048)⟩ : Rectangle).Covered :=
  globalBox3169 globalRepelling1510

theorem globalCoverNode06319 : (⟨(5063 / 16384), (633 / 2048), (7019 / 8192), (1755 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (14039 / 16384) globalCoverNode06317 globalCoverNode06318

theorem globalCoverNode06320 : (⟨(2531 / 8192), (633 / 2048), (7019 / 8192), (1755 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (5063 / 16384) globalCoverNode06316 globalCoverNode06319

theorem globalCoverNode06321 : (⟨(2531 / 8192), (633 / 2048), (3509 / 4096), (1755 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7019 / 8192) globalCoverNode06313 globalCoverNode06320

theorem globalCoverNode06322 : (⟨(1265 / 4096), (633 / 2048), (3509 / 4096), (1755 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (2531 / 8192) globalCoverNode06312 globalCoverNode06321

theorem globalCoverNode06323 : (⟨(1265 / 4096), (633 / 2048), (877 / 1024), (1755 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3509 / 4096) globalCoverNode06303 globalCoverNode06322

theorem globalCoverNode06324 : (⟨(79 / 256), (633 / 2048), (877 / 1024), (1755 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1265 / 4096) globalCoverNode06302 globalCoverNode06323

theorem globalCoverNode06325 : (⟨(79 / 256), (1265 / 4096), (1755 / 2048), (3511 / 4096)⟩ : Rectangle).Covered :=
  globalBox3170 globalRepelling1511

theorem globalCoverNode06326 : (⟨(79 / 256), (1265 / 4096), (3511 / 4096), (439 / 512)⟩ : Rectangle).Covered :=
  globalBox3171 globalRepelling1512

theorem globalCoverNode06327 : (⟨(79 / 256), (1265 / 4096), (1755 / 2048), (439 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3511 / 4096) globalCoverNode06325 globalCoverNode06326

theorem globalCoverNode06328 : (⟨(1265 / 4096), (5061 / 16384), (1755 / 2048), (14041 / 16384)⟩ : Rectangle).Covered :=
  globalBox3172 globalRepelling1513

theorem globalCoverNode06329 : (⟨(1265 / 4096), (5061 / 16384), (14041 / 16384), (7021 / 8192)⟩ : Rectangle).Covered :=
  globalBox3173 globalRepelling1514

theorem globalCoverNode06330 : (⟨(1265 / 4096), (5061 / 16384), (1755 / 2048), (7021 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (14041 / 16384) globalCoverNode06328 globalCoverNode06329

theorem globalCoverNode06331 : (⟨(5061 / 16384), (2531 / 8192), (1755 / 2048), (14041 / 16384)⟩ : Rectangle).Covered :=
  globalBox3174 globalRepelling1515

theorem globalCoverNode06332 : (⟨(5061 / 16384), (2531 / 8192), (14041 / 16384), (7021 / 8192)⟩ : Rectangle).Covered :=
  globalBox3175 globalRepelling1516

theorem globalCoverNode06333 : (⟨(5061 / 16384), (2531 / 8192), (1755 / 2048), (7021 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (14041 / 16384) globalCoverNode06331 globalCoverNode06332

theorem globalCoverNode06334 : (⟨(1265 / 4096), (2531 / 8192), (1755 / 2048), (7021 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (5061 / 16384) globalCoverNode06330 globalCoverNode06333

theorem globalCoverNode06335 : (⟨(1265 / 4096), (2531 / 8192), (7021 / 8192), (3511 / 4096)⟩ : Rectangle).Covered :=
  globalBox3176 globalRepelling1517

theorem globalCoverNode06336 : (⟨(1265 / 4096), (2531 / 8192), (1755 / 2048), (3511 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7021 / 8192) globalCoverNode06334 globalCoverNode06335

theorem globalCoverNode06337 : (⟨(2531 / 8192), (10125 / 32768), (1755 / 2048), (28081 / 32768)⟩ : Rectangle).Covered :=
  globalBox3177 globalRepelling1518

theorem globalCoverNode06338 : (⟨(2531 / 8192), (10125 / 32768), (28081 / 32768), (14041 / 16384)⟩ : Rectangle).Covered :=
  globalBox3178 globalRepelling1519

theorem globalCoverNode06339 : (⟨(2531 / 8192), (10125 / 32768), (1755 / 2048), (14041 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (28081 / 32768) globalCoverNode06337 globalCoverNode06338

theorem globalCoverNode06340 : (⟨(10125 / 32768), (5063 / 16384), (1755 / 2048), (28081 / 32768)⟩ : Rectangle).Covered :=
  globalBox3179 globalRepelling1520

theorem globalCoverNode06341 : (⟨(10125 / 32768), (5063 / 16384), (28081 / 32768), (14041 / 16384)⟩ : Rectangle).Covered :=
  globalBox3180 globalRepelling1521

theorem globalCoverNode06342 : (⟨(10125 / 32768), (5063 / 16384), (1755 / 2048), (14041 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (28081 / 32768) globalCoverNode06340 globalCoverNode06341

theorem globalCoverNode06343 : (⟨(2531 / 8192), (5063 / 16384), (1755 / 2048), (14041 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (10125 / 32768) globalCoverNode06339 globalCoverNode06342

theorem globalCoverNode06344 : (⟨(2531 / 8192), (10125 / 32768), (14041 / 16384), (28083 / 32768)⟩ : Rectangle).Covered :=
  globalBox3181 globalRepelling1522

theorem globalCoverNode06345 : (⟨(2531 / 8192), (10125 / 32768), (28083 / 32768), (7021 / 8192)⟩ : Rectangle).Covered :=
  globalBox3182 globalRepelling1523

theorem globalCoverNode06346 : (⟨(2531 / 8192), (10125 / 32768), (14041 / 16384), (7021 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (28083 / 32768) globalCoverNode06344 globalCoverNode06345

theorem globalCoverNode06347 : (⟨(10125 / 32768), (5063 / 16384), (14041 / 16384), (28083 / 32768)⟩ : Rectangle).Covered :=
  globalBox3183 globalRepelling1524

theorem globalCoverNode06348 : (⟨(10125 / 32768), (5063 / 16384), (28083 / 32768), (7021 / 8192)⟩ : Rectangle).Covered :=
  globalBox3184 globalRepelling1525

theorem globalCoverNode06349 : (⟨(10125 / 32768), (5063 / 16384), (14041 / 16384), (7021 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (28083 / 32768) globalCoverNode06347 globalCoverNode06348

theorem globalCoverNode06350 : (⟨(2531 / 8192), (5063 / 16384), (14041 / 16384), (7021 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (10125 / 32768) globalCoverNode06346 globalCoverNode06349

theorem globalCoverNode06351 : (⟨(2531 / 8192), (5063 / 16384), (1755 / 2048), (7021 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (14041 / 16384) globalCoverNode06343 globalCoverNode06350

theorem globalCoverNode06352 : (⟨(5063 / 16384), (633 / 2048), (1755 / 2048), (14041 / 16384)⟩ : Rectangle).Covered :=
  globalBox3185 globalRepelling1526

theorem globalCoverNode06353 : (⟨(5063 / 16384), (10127 / 32768), (14041 / 16384), (28083 / 32768)⟩ : Rectangle).Covered :=
  globalBox3186 globalRepelling1527

theorem globalCoverNode06354 : (⟨(5063 / 16384), (20253 / 65536), (28083 / 32768), (56167 / 65536)⟩ : Rectangle).Covered :=
  globalBox3187 globalRepelling1528

theorem globalCoverNode06355 : (⟨(5063 / 16384), (20253 / 65536), (56167 / 65536), (7021 / 8192)⟩ : Rectangle).Covered :=
  globalBox3188 globalRepelling1529

theorem globalCoverNode06356 : (⟨(5063 / 16384), (20253 / 65536), (28083 / 32768), (7021 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (56167 / 65536) globalCoverNode06354 globalCoverNode06355

theorem globalCoverNode06357 : (⟨(20253 / 65536), (10127 / 32768), (28083 / 32768), (56167 / 65536)⟩ : Rectangle).Covered :=
  globalBox3189 globalRepelling1530

theorem globalCoverNode06358 : (⟨(20253 / 65536), (10127 / 32768), (56167 / 65536), (7021 / 8192)⟩ : Rectangle).Covered :=
  globalBox3190 globalRepelling1531

theorem globalCoverNode06359 : (⟨(20253 / 65536), (10127 / 32768), (28083 / 32768), (7021 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (56167 / 65536) globalCoverNode06357 globalCoverNode06358

theorem globalCoverNode06360 : (⟨(5063 / 16384), (10127 / 32768), (28083 / 32768), (7021 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (20253 / 65536) globalCoverNode06356 globalCoverNode06359

theorem globalCoverNode06361 : (⟨(5063 / 16384), (10127 / 32768), (14041 / 16384), (7021 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (28083 / 32768) globalCoverNode06353 globalCoverNode06360

theorem globalCoverNode06362 : (⟨(10127 / 32768), (633 / 2048), (14041 / 16384), (28083 / 32768)⟩ : Rectangle).Covered :=
  globalBox3191 globalRepelling1532

theorem globalCoverNode06363 : (⟨(10127 / 32768), (20255 / 65536), (28083 / 32768), (56167 / 65536)⟩ : Rectangle).Covered :=
  globalBox3192 globalRepelling1533

theorem globalCoverNode06364 : (⟨(10127 / 32768), (20255 / 65536), (56167 / 65536), (7021 / 8192)⟩ : Rectangle).Covered :=
  globalBox3193 globalRepelling1534

theorem globalCoverNode06365 : (⟨(10127 / 32768), (20255 / 65536), (28083 / 32768), (7021 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (56167 / 65536) globalCoverNode06363 globalCoverNode06364

theorem globalCoverNode06366 : (⟨(20255 / 65536), (633 / 2048), (28083 / 32768), (56167 / 65536)⟩ : Rectangle).Covered :=
  globalBox3194 globalRepelling1535

theorem globalCoverNode06367 : (⟨(20255 / 65536), (633 / 2048), (56167 / 65536), (7021 / 8192)⟩ : Rectangle).Covered :=
  globalBox3195 globalRepelling1536

theorem globalCoverNode06368 : (⟨(20255 / 65536), (633 / 2048), (28083 / 32768), (7021 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (56167 / 65536) globalCoverNode06366 globalCoverNode06367

theorem globalCoverNode06369 : (⟨(10127 / 32768), (633 / 2048), (28083 / 32768), (7021 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (20255 / 65536) globalCoverNode06365 globalCoverNode06368

theorem globalCoverNode06370 : (⟨(10127 / 32768), (633 / 2048), (14041 / 16384), (7021 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (28083 / 32768) globalCoverNode06362 globalCoverNode06369

theorem globalCoverNode06371 : (⟨(5063 / 16384), (633 / 2048), (14041 / 16384), (7021 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (10127 / 32768) globalCoverNode06361 globalCoverNode06370

theorem globalCoverNode06372 : (⟨(5063 / 16384), (633 / 2048), (1755 / 2048), (7021 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (14041 / 16384) globalCoverNode06352 globalCoverNode06371

theorem globalCoverNode06373 : (⟨(2531 / 8192), (633 / 2048), (1755 / 2048), (7021 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (5063 / 16384) globalCoverNode06351 globalCoverNode06372

theorem globalCoverNode06374 : (⟨(2531 / 8192), (10125 / 32768), (7021 / 8192), (28085 / 32768)⟩ : Rectangle).Covered :=
  globalBox3196 globalRepelling1537

theorem globalCoverNode06375 : (⟨(2531 / 8192), (10125 / 32768), (28085 / 32768), (14043 / 16384)⟩ : Rectangle).Covered :=
  globalBox3197 globalRepelling1538

theorem globalCoverNode06376 : (⟨(2531 / 8192), (10125 / 32768), (7021 / 8192), (14043 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (28085 / 32768) globalCoverNode06374 globalCoverNode06375

theorem globalCoverNode06377 : (⟨(10125 / 32768), (5063 / 16384), (7021 / 8192), (28085 / 32768)⟩ : Rectangle).Covered :=
  globalBox3198 globalRepelling1539

theorem globalCoverNode06378 : (⟨(10125 / 32768), (5063 / 16384), (28085 / 32768), (14043 / 16384)⟩ : Rectangle).Covered :=
  globalBox3199 globalRepelling1540

theorem globalCoverNode06379 : (⟨(10125 / 32768), (5063 / 16384), (7021 / 8192), (14043 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (28085 / 32768) globalCoverNode06377 globalCoverNode06378

theorem globalCoverNode06380 : (⟨(2531 / 8192), (5063 / 16384), (7021 / 8192), (14043 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (10125 / 32768) globalCoverNode06376 globalCoverNode06379

theorem globalCoverNode06381 : (⟨(2531 / 8192), (5063 / 16384), (14043 / 16384), (3511 / 4096)⟩ : Rectangle).Covered :=
  globalBox3200 globalRepelling1541

theorem globalCoverNode06382 : (⟨(2531 / 8192), (5063 / 16384), (7021 / 8192), (3511 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (14043 / 16384) globalCoverNode06380 globalCoverNode06381

theorem globalCoverNode06383 : (⟨(5063 / 16384), (20253 / 65536), (7021 / 8192), (56169 / 65536)⟩ : Rectangle).Covered :=
  globalBox3201 globalRepelling1542

theorem globalCoverNode06384 : (⟨(5063 / 16384), (20253 / 65536), (56169 / 65536), (28085 / 32768)⟩ : Rectangle).Covered :=
  globalBox3202 globalRepelling1543

theorem globalCoverNode06385 : (⟨(5063 / 16384), (20253 / 65536), (7021 / 8192), (28085 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (56169 / 65536) globalCoverNode06383 globalCoverNode06384

theorem globalCoverNode06386 : (⟨(20253 / 65536), (40507 / 131072), (7021 / 8192), (56169 / 65536)⟩ : Rectangle).Covered :=
  globalBox3203 globalNotCommon04

theorem globalCoverNode06387 : (⟨(40507 / 131072), (10127 / 32768), (7021 / 8192), (56169 / 65536)⟩ : Rectangle).Covered :=
  globalBox3204 globalNotCommon04

theorem globalCoverNode06388 : (⟨(20253 / 65536), (10127 / 32768), (7021 / 8192), (56169 / 65536)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (40507 / 131072) globalCoverNode06386 globalCoverNode06387

theorem globalCoverNode06389 : (⟨(20253 / 65536), (10127 / 32768), (56169 / 65536), (28085 / 32768)⟩ : Rectangle).Covered :=
  globalBox3205 globalNotCommon04

theorem globalCoverNode06390 : (⟨(20253 / 65536), (10127 / 32768), (7021 / 8192), (28085 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (56169 / 65536) globalCoverNode06388 globalCoverNode06389

theorem globalCoverNode06391 : (⟨(5063 / 16384), (10127 / 32768), (7021 / 8192), (28085 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (20253 / 65536) globalCoverNode06385 globalCoverNode06390

theorem globalCoverNode06392 : (⟨(5063 / 16384), (10127 / 32768), (28085 / 32768), (14043 / 16384)⟩ : Rectangle).Covered :=
  globalBox3206 globalNotCommon04

theorem globalCoverNode06393 : (⟨(5063 / 16384), (10127 / 32768), (7021 / 8192), (14043 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (28085 / 32768) globalCoverNode06391 globalCoverNode06392

theorem globalCoverNode06394 : (⟨(10127 / 32768), (633 / 2048), (7021 / 8192), (14043 / 16384)⟩ : Rectangle).Covered :=
  globalBox3207 globalNotCommon04

theorem globalCoverNode06395 : (⟨(5063 / 16384), (633 / 2048), (7021 / 8192), (14043 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (10127 / 32768) globalCoverNode06393 globalCoverNode06394

theorem globalCoverNode06396 : (⟨(5063 / 16384), (633 / 2048), (14043 / 16384), (3511 / 4096)⟩ : Rectangle).Covered :=
  globalBox3208 globalNotCommon04

theorem globalCoverNode06397 : (⟨(5063 / 16384), (633 / 2048), (7021 / 8192), (3511 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (14043 / 16384) globalCoverNode06395 globalCoverNode06396

theorem globalCoverNode06398 : (⟨(2531 / 8192), (633 / 2048), (7021 / 8192), (3511 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (5063 / 16384) globalCoverNode06382 globalCoverNode06397

theorem globalCoverNode06399 : (⟨(2531 / 8192), (633 / 2048), (1755 / 2048), (3511 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7021 / 8192) globalCoverNode06373 globalCoverNode06398

end Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalParameterCover
