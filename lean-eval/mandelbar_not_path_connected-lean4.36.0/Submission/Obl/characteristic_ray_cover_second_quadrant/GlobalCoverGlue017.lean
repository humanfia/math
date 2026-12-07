import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_second_quadrant.GlobalCoverGlue016

open Submission.Obl.relative_characteristic_wake
open Submission.Obl.localized_attachment_neutral_data

namespace Submission.Obl.characteristic_ray_cover_second_quadrant.GlobalParameterCover

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalCoverNode04352 : (⟨(-1175 / 1024), (-587 / 512), (97 / 512), (49 / 256)⟩ : Rectangle).Covered :=
  globalBox2181 globalEscape1118

theorem globalCoverNode04353 : (⟨(-147 / 128), (-587 / 512), (97 / 512), (49 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1175 / 1024) globalCoverNode04351 globalCoverNode04352

theorem globalCoverNode04354 : (⟨(-147 / 128), (-587 / 512), (3 / 16), (49 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (97 / 512) globalCoverNode04350 globalCoverNode04353

theorem globalCoverNode04355 : (⟨(-587 / 512), (-1173 / 1024), (3 / 16), (193 / 1024)⟩ : Rectangle).Covered :=
  globalBox2182 globalEscape1119

theorem globalCoverNode04356 : (⟨(-587 / 512), (-1173 / 1024), (193 / 1024), (97 / 512)⟩ : Rectangle).Covered :=
  globalBox2183 globalEscape1120

theorem globalCoverNode04357 : (⟨(-587 / 512), (-1173 / 1024), (3 / 16), (97 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (193 / 1024) globalCoverNode04355 globalCoverNode04356

theorem globalCoverNode04358 : (⟨(-1173 / 1024), (-293 / 256), (3 / 16), (193 / 1024)⟩ : Rectangle).Covered :=
  globalBox2184 globalEscape1121

theorem globalCoverNode04359 : (⟨(-1173 / 1024), (-293 / 256), (193 / 1024), (97 / 512)⟩ : Rectangle).Covered :=
  globalBox2185 globalEscape1122

theorem globalCoverNode04360 : (⟨(-1173 / 1024), (-293 / 256), (3 / 16), (97 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (193 / 1024) globalCoverNode04358 globalCoverNode04359

theorem globalCoverNode04361 : (⟨(-587 / 512), (-293 / 256), (3 / 16), (97 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1173 / 1024) globalCoverNode04357 globalCoverNode04360

theorem globalCoverNode04362 : (⟨(-587 / 512), (-1173 / 1024), (97 / 512), (49 / 256)⟩ : Rectangle).Covered :=
  globalBox2186 globalEscape1123

theorem globalCoverNode04363 : (⟨(-1173 / 1024), (-293 / 256), (97 / 512), (49 / 256)⟩ : Rectangle).Covered :=
  globalBox2187 globalEscape1124

theorem globalCoverNode04364 : (⟨(-587 / 512), (-293 / 256), (97 / 512), (49 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1173 / 1024) globalCoverNode04362 globalCoverNode04363

theorem globalCoverNode04365 : (⟨(-587 / 512), (-293 / 256), (3 / 16), (49 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (97 / 512) globalCoverNode04361 globalCoverNode04364

theorem globalCoverNode04366 : (⟨(-147 / 128), (-293 / 256), (3 / 16), (49 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-587 / 512) globalCoverNode04354 globalCoverNode04365

theorem globalCoverNode04367 : (⟨(-147 / 128), (-587 / 512), (49 / 256), (99 / 512)⟩ : Rectangle).Covered :=
  globalBox2188 globalEscape1125

theorem globalCoverNode04368 : (⟨(-147 / 128), (-587 / 512), (99 / 512), (25 / 128)⟩ : Rectangle).Covered :=
  globalBox2189 globalEscape1126

theorem globalCoverNode04369 : (⟨(-147 / 128), (-587 / 512), (49 / 256), (25 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (99 / 512) globalCoverNode04367 globalCoverNode04368

theorem globalCoverNode04370 : (⟨(-587 / 512), (-293 / 256), (49 / 256), (99 / 512)⟩ : Rectangle).Covered :=
  globalBox2190 globalEscape1127

theorem globalCoverNode04371 : (⟨(-587 / 512), (-293 / 256), (99 / 512), (25 / 128)⟩ : Rectangle).Covered :=
  globalBox2191 globalEscape1128

theorem globalCoverNode04372 : (⟨(-587 / 512), (-293 / 256), (49 / 256), (25 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (99 / 512) globalCoverNode04370 globalCoverNode04371

theorem globalCoverNode04373 : (⟨(-147 / 128), (-293 / 256), (49 / 256), (25 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-587 / 512) globalCoverNode04369 globalCoverNode04372

theorem globalCoverNode04374 : (⟨(-147 / 128), (-293 / 256), (3 / 16), (25 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (49 / 256) globalCoverNode04366 globalCoverNode04373

theorem globalCoverNode04375 : (⟨(-293 / 256), (-1171 / 1024), (3 / 16), (193 / 1024)⟩ : Rectangle).Covered :=
  globalBox2192 globalEscape1129

theorem globalCoverNode04376 : (⟨(-293 / 256), (-1171 / 1024), (193 / 1024), (97 / 512)⟩ : Rectangle).Covered :=
  globalBox2193 globalEscape1130

theorem globalCoverNode04377 : (⟨(-293 / 256), (-1171 / 1024), (3 / 16), (97 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (193 / 1024) globalCoverNode04375 globalCoverNode04376

theorem globalCoverNode04378 : (⟨(-1171 / 1024), (-585 / 512), (3 / 16), (193 / 1024)⟩ : Rectangle).Covered :=
  globalBox2194 globalEscape1131

theorem globalCoverNode04379 : (⟨(-1171 / 1024), (-585 / 512), (193 / 1024), (97 / 512)⟩ : Rectangle).Covered :=
  globalBox2195 globalEscape1132

theorem globalCoverNode04380 : (⟨(-1171 / 1024), (-585 / 512), (3 / 16), (97 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (193 / 1024) globalCoverNode04378 globalCoverNode04379

theorem globalCoverNode04381 : (⟨(-293 / 256), (-585 / 512), (3 / 16), (97 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1171 / 1024) globalCoverNode04377 globalCoverNode04380

theorem globalCoverNode04382 : (⟨(-293 / 256), (-1171 / 1024), (97 / 512), (49 / 256)⟩ : Rectangle).Covered :=
  globalBox2196 globalEscape1133

theorem globalCoverNode04383 : (⟨(-1171 / 1024), (-585 / 512), (97 / 512), (49 / 256)⟩ : Rectangle).Covered :=
  globalBox2197 globalEscape1134

theorem globalCoverNode04384 : (⟨(-293 / 256), (-585 / 512), (97 / 512), (49 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1171 / 1024) globalCoverNode04382 globalCoverNode04383

theorem globalCoverNode04385 : (⟨(-293 / 256), (-585 / 512), (3 / 16), (49 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (97 / 512) globalCoverNode04381 globalCoverNode04384

theorem globalCoverNode04386 : (⟨(-585 / 512), (-73 / 64), (3 / 16), (97 / 512)⟩ : Rectangle).Covered :=
  globalBox2198 globalRepelling0997

theorem globalCoverNode04387 : (⟨(-585 / 512), (-1169 / 1024), (97 / 512), (49 / 256)⟩ : Rectangle).Covered :=
  globalBox2199 globalEscape1135

theorem globalCoverNode04388 : (⟨(-1169 / 1024), (-73 / 64), (97 / 512), (49 / 256)⟩ : Rectangle).Covered :=
  globalBox2200 globalEscape1136

theorem globalCoverNode04389 : (⟨(-585 / 512), (-73 / 64), (97 / 512), (49 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1169 / 1024) globalCoverNode04387 globalCoverNode04388

theorem globalCoverNode04390 : (⟨(-585 / 512), (-73 / 64), (3 / 16), (49 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (97 / 512) globalCoverNode04386 globalCoverNode04389

theorem globalCoverNode04391 : (⟨(-293 / 256), (-73 / 64), (3 / 16), (49 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-585 / 512) globalCoverNode04385 globalCoverNode04390

theorem globalCoverNode04392 : (⟨(-293 / 256), (-585 / 512), (49 / 256), (99 / 512)⟩ : Rectangle).Covered :=
  globalBox2201 globalEscape1137

theorem globalCoverNode04393 : (⟨(-293 / 256), (-585 / 512), (99 / 512), (25 / 128)⟩ : Rectangle).Covered :=
  globalBox2202 globalEscape1138

theorem globalCoverNode04394 : (⟨(-293 / 256), (-585 / 512), (49 / 256), (25 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (99 / 512) globalCoverNode04392 globalCoverNode04393

theorem globalCoverNode04395 : (⟨(-585 / 512), (-73 / 64), (49 / 256), (99 / 512)⟩ : Rectangle).Covered :=
  globalBox2203 globalEscape1139

theorem globalCoverNode04396 : (⟨(-585 / 512), (-73 / 64), (99 / 512), (25 / 128)⟩ : Rectangle).Covered :=
  globalBox2204 globalEscape1140

theorem globalCoverNode04397 : (⟨(-585 / 512), (-73 / 64), (49 / 256), (25 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (99 / 512) globalCoverNode04395 globalCoverNode04396

theorem globalCoverNode04398 : (⟨(-293 / 256), (-73 / 64), (49 / 256), (25 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-585 / 512) globalCoverNode04394 globalCoverNode04397

theorem globalCoverNode04399 : (⟨(-293 / 256), (-73 / 64), (3 / 16), (25 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (49 / 256) globalCoverNode04391 globalCoverNode04398

theorem globalCoverNode04400 : (⟨(-147 / 128), (-73 / 64), (3 / 16), (25 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-293 / 256) globalCoverNode04374 globalCoverNode04399

theorem globalCoverNode04401 : (⟨(-147 / 128), (-587 / 512), (25 / 128), (51 / 256)⟩ : Rectangle).Covered :=
  globalBox2205 globalEscape1141

theorem globalCoverNode04402 : (⟨(-587 / 512), (-293 / 256), (25 / 128), (51 / 256)⟩ : Rectangle).Covered :=
  globalBox2206 globalEscape1142

theorem globalCoverNode04403 : (⟨(-147 / 128), (-293 / 256), (25 / 128), (51 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-587 / 512) globalCoverNode04401 globalCoverNode04402

theorem globalCoverNode04404 : (⟨(-147 / 128), (-293 / 256), (51 / 256), (13 / 64)⟩ : Rectangle).Covered :=
  globalBox2207 globalRepelling0998

theorem globalCoverNode04405 : (⟨(-147 / 128), (-293 / 256), (25 / 128), (13 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (51 / 256) globalCoverNode04403 globalCoverNode04404

theorem globalCoverNode04406 : (⟨(-293 / 256), (-585 / 512), (25 / 128), (51 / 256)⟩ : Rectangle).Covered :=
  globalBox2208 globalEscape1143

theorem globalCoverNode04407 : (⟨(-585 / 512), (-73 / 64), (25 / 128), (51 / 256)⟩ : Rectangle).Covered :=
  globalBox2209 globalEscape1144

theorem globalCoverNode04408 : (⟨(-293 / 256), (-73 / 64), (25 / 128), (51 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-585 / 512) globalCoverNode04406 globalCoverNode04407

theorem globalCoverNode04409 : (⟨(-293 / 256), (-585 / 512), (51 / 256), (13 / 64)⟩ : Rectangle).Covered :=
  globalBox2210 globalEscape1145

theorem globalCoverNode04410 : (⟨(-585 / 512), (-73 / 64), (51 / 256), (13 / 64)⟩ : Rectangle).Covered :=
  globalBox2211 globalEscape1146

theorem globalCoverNode04411 : (⟨(-293 / 256), (-73 / 64), (51 / 256), (13 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-585 / 512) globalCoverNode04409 globalCoverNode04410

theorem globalCoverNode04412 : (⟨(-293 / 256), (-73 / 64), (25 / 128), (13 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (51 / 256) globalCoverNode04408 globalCoverNode04411

theorem globalCoverNode04413 : (⟨(-147 / 128), (-73 / 64), (25 / 128), (13 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-293 / 256) globalCoverNode04405 globalCoverNode04412

theorem globalCoverNode04414 : (⟨(-147 / 128), (-73 / 64), (3 / 16), (13 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (25 / 128) globalCoverNode04400 globalCoverNode04413

theorem globalCoverNode04415 : (⟨(-37 / 32), (-73 / 64), (3 / 16), (13 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-147 / 128) globalCoverNode04343 globalCoverNode04414

theorem globalCoverNode04416 : (⟨(-37 / 32), (-147 / 128), (13 / 64), (27 / 128)⟩ : Rectangle).Covered :=
  globalBox2212 globalRepelling0999

theorem globalCoverNode04417 : (⟨(-37 / 32), (-147 / 128), (27 / 128), (7 / 32)⟩ : Rectangle).Covered :=
  globalBox2213 globalRepelling1000

theorem globalCoverNode04418 : (⟨(-37 / 32), (-147 / 128), (13 / 64), (7 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (27 / 128) globalCoverNode04416 globalCoverNode04417

theorem globalCoverNode04419 : (⟨(-147 / 128), (-293 / 256), (13 / 64), (53 / 256)⟩ : Rectangle).Covered :=
  globalBox2214 globalRepelling1001

theorem globalCoverNode04420 : (⟨(-147 / 128), (-293 / 256), (53 / 256), (27 / 128)⟩ : Rectangle).Covered :=
  globalBox2215 globalEscape1147

theorem globalCoverNode04421 : (⟨(-147 / 128), (-293 / 256), (13 / 64), (27 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (53 / 256) globalCoverNode04419 globalCoverNode04420

theorem globalCoverNode04422 : (⟨(-293 / 256), (-73 / 64), (13 / 64), (53 / 256)⟩ : Rectangle).Covered :=
  globalBox2216 globalEscape1148

theorem globalCoverNode04423 : (⟨(-293 / 256), (-73 / 64), (53 / 256), (27 / 128)⟩ : Rectangle).Covered :=
  globalBox2217 globalEscape1149

theorem globalCoverNode04424 : (⟨(-293 / 256), (-73 / 64), (13 / 64), (27 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (53 / 256) globalCoverNode04422 globalCoverNode04423

theorem globalCoverNode04425 : (⟨(-147 / 128), (-73 / 64), (13 / 64), (27 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-293 / 256) globalCoverNode04421 globalCoverNode04424

theorem globalCoverNode04426 : (⟨(-147 / 128), (-73 / 64), (27 / 128), (7 / 32)⟩ : Rectangle).Covered :=
  globalBox2218 globalRepelling1002

theorem globalCoverNode04427 : (⟨(-147 / 128), (-73 / 64), (13 / 64), (7 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (27 / 128) globalCoverNode04425 globalCoverNode04426

theorem globalCoverNode04428 : (⟨(-37 / 32), (-73 / 64), (13 / 64), (7 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-147 / 128) globalCoverNode04418 globalCoverNode04427

theorem globalCoverNode04429 : (⟨(-37 / 32), (-73 / 64), (3 / 16), (7 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (13 / 64) globalCoverNode04415 globalCoverNode04428

theorem globalCoverNode04430 : (⟨(-73 / 64), (-583 / 512), (3 / 16), (97 / 512)⟩ : Rectangle).Covered :=
  globalBox2219 globalRepelling1003

theorem globalCoverNode04431 : (⟨(-73 / 64), (-583 / 512), (97 / 512), (49 / 256)⟩ : Rectangle).Covered :=
  globalBox2220 globalRepelling1004

theorem globalCoverNode04432 : (⟨(-73 / 64), (-583 / 512), (3 / 16), (49 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (97 / 512) globalCoverNode04430 globalCoverNode04431

theorem globalCoverNode04433 : (⟨(-583 / 512), (-291 / 256), (3 / 16), (97 / 512)⟩ : Rectangle).Covered :=
  globalBox2221 globalRepelling1005

theorem globalCoverNode04434 : (⟨(-583 / 512), (-291 / 256), (97 / 512), (49 / 256)⟩ : Rectangle).Covered :=
  globalBox2222 globalRepelling1006

theorem globalCoverNode04435 : (⟨(-583 / 512), (-291 / 256), (3 / 16), (49 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (97 / 512) globalCoverNode04433 globalCoverNode04434

theorem globalCoverNode04436 : (⟨(-73 / 64), (-291 / 256), (3 / 16), (49 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-583 / 512) globalCoverNode04432 globalCoverNode04435

theorem globalCoverNode04437 : (⟨(-73 / 64), (-583 / 512), (49 / 256), (99 / 512)⟩ : Rectangle).Covered :=
  globalBox2223 globalEscape1150

theorem globalCoverNode04438 : (⟨(-73 / 64), (-583 / 512), (99 / 512), (25 / 128)⟩ : Rectangle).Covered :=
  globalBox2224 globalEscape1151

theorem globalCoverNode04439 : (⟨(-73 / 64), (-583 / 512), (49 / 256), (25 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (99 / 512) globalCoverNode04437 globalCoverNode04438

theorem globalCoverNode04440 : (⟨(-583 / 512), (-291 / 256), (49 / 256), (99 / 512)⟩ : Rectangle).Covered :=
  globalBox2225 globalEscape1152

theorem globalCoverNode04441 : (⟨(-583 / 512), (-291 / 256), (99 / 512), (25 / 128)⟩ : Rectangle).Covered :=
  globalBox2226 globalEscape1153

theorem globalCoverNode04442 : (⟨(-583 / 512), (-291 / 256), (49 / 256), (25 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (99 / 512) globalCoverNode04440 globalCoverNode04441

theorem globalCoverNode04443 : (⟨(-73 / 64), (-291 / 256), (49 / 256), (25 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-583 / 512) globalCoverNode04439 globalCoverNode04442

theorem globalCoverNode04444 : (⟨(-73 / 64), (-291 / 256), (3 / 16), (25 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (49 / 256) globalCoverNode04436 globalCoverNode04443

theorem globalCoverNode04445 : (⟨(-291 / 256), (-145 / 128), (3 / 16), (49 / 256)⟩ : Rectangle).Covered :=
  globalBox2227 globalRepelling1007

theorem globalCoverNode04446 : (⟨(-291 / 256), (-581 / 512), (49 / 256), (99 / 512)⟩ : Rectangle).Covered :=
  globalBox2228 globalEscape1154

theorem globalCoverNode04447 : (⟨(-291 / 256), (-581 / 512), (99 / 512), (25 / 128)⟩ : Rectangle).Covered :=
  globalBox2229 globalEscape1155

theorem globalCoverNode04448 : (⟨(-291 / 256), (-581 / 512), (49 / 256), (25 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (99 / 512) globalCoverNode04446 globalCoverNode04447

theorem globalCoverNode04449 : (⟨(-581 / 512), (-145 / 128), (49 / 256), (99 / 512)⟩ : Rectangle).Covered :=
  globalBox2230 globalRepelling1008

theorem globalCoverNode04450 : (⟨(-581 / 512), (-145 / 128), (99 / 512), (25 / 128)⟩ : Rectangle).Covered :=
  globalBox2231 globalEscape1156

theorem globalCoverNode04451 : (⟨(-581 / 512), (-145 / 128), (49 / 256), (25 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (99 / 512) globalCoverNode04449 globalCoverNode04450

theorem globalCoverNode04452 : (⟨(-291 / 256), (-145 / 128), (49 / 256), (25 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-581 / 512) globalCoverNode04448 globalCoverNode04451

theorem globalCoverNode04453 : (⟨(-291 / 256), (-145 / 128), (3 / 16), (25 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (49 / 256) globalCoverNode04445 globalCoverNode04452

theorem globalCoverNode04454 : (⟨(-73 / 64), (-145 / 128), (3 / 16), (25 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-291 / 256) globalCoverNode04444 globalCoverNode04453

theorem globalCoverNode04455 : (⟨(-73 / 64), (-583 / 512), (25 / 128), (51 / 256)⟩ : Rectangle).Covered :=
  globalBox2232 globalEscape1157

theorem globalCoverNode04456 : (⟨(-583 / 512), (-291 / 256), (25 / 128), (51 / 256)⟩ : Rectangle).Covered :=
  globalBox2233 globalEscape1158

theorem globalCoverNode04457 : (⟨(-73 / 64), (-291 / 256), (25 / 128), (51 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-583 / 512) globalCoverNode04455 globalCoverNode04456

theorem globalCoverNode04458 : (⟨(-73 / 64), (-291 / 256), (51 / 256), (13 / 64)⟩ : Rectangle).Covered :=
  globalBox2234 globalEscape1159

theorem globalCoverNode04459 : (⟨(-73 / 64), (-291 / 256), (25 / 128), (13 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (51 / 256) globalCoverNode04457 globalCoverNode04458

theorem globalCoverNode04460 : (⟨(-291 / 256), (-581 / 512), (25 / 128), (51 / 256)⟩ : Rectangle).Covered :=
  globalBox2235 globalEscape1160

theorem globalCoverNode04461 : (⟨(-581 / 512), (-145 / 128), (25 / 128), (51 / 256)⟩ : Rectangle).Covered :=
  globalBox2236 globalEscape1161

theorem globalCoverNode04462 : (⟨(-291 / 256), (-145 / 128), (25 / 128), (51 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-581 / 512) globalCoverNode04460 globalCoverNode04461

theorem globalCoverNode04463 : (⟨(-291 / 256), (-145 / 128), (51 / 256), (13 / 64)⟩ : Rectangle).Covered :=
  globalBox2237 globalEscape1162

theorem globalCoverNode04464 : (⟨(-291 / 256), (-145 / 128), (25 / 128), (13 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (51 / 256) globalCoverNode04462 globalCoverNode04463

theorem globalCoverNode04465 : (⟨(-73 / 64), (-145 / 128), (25 / 128), (13 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-291 / 256) globalCoverNode04459 globalCoverNode04464

theorem globalCoverNode04466 : (⟨(-73 / 64), (-145 / 128), (3 / 16), (13 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (25 / 128) globalCoverNode04454 globalCoverNode04465

theorem globalCoverNode04467 : (⟨(-145 / 128), (-289 / 256), (3 / 16), (49 / 256)⟩ : Rectangle).Covered :=
  globalBox2238 globalRepelling1009

theorem globalCoverNode04468 : (⟨(-145 / 128), (-289 / 256), (49 / 256), (25 / 128)⟩ : Rectangle).Covered :=
  globalBox2239 globalRepelling1010

theorem globalCoverNode04469 : (⟨(-145 / 128), (-289 / 256), (3 / 16), (25 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (49 / 256) globalCoverNode04467 globalCoverNode04468

theorem globalCoverNode04470 : (⟨(-289 / 256), (-9 / 8), (3 / 16), (49 / 256)⟩ : Rectangle).Covered :=
  globalBox2240 globalRepelling1011

theorem globalCoverNode04471 : (⟨(-289 / 256), (-9 / 8), (49 / 256), (25 / 128)⟩ : Rectangle).Covered :=
  globalBox2241 globalRepelling1012

theorem globalCoverNode04472 : (⟨(-289 / 256), (-9 / 8), (3 / 16), (25 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (49 / 256) globalCoverNode04470 globalCoverNode04471

theorem globalCoverNode04473 : (⟨(-145 / 128), (-9 / 8), (3 / 16), (25 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-289 / 256) globalCoverNode04469 globalCoverNode04472

theorem globalCoverNode04474 : (⟨(-145 / 128), (-579 / 512), (25 / 128), (51 / 256)⟩ : Rectangle).Covered :=
  globalBox2242 globalEscape1163

theorem globalCoverNode04475 : (⟨(-579 / 512), (-289 / 256), (25 / 128), (51 / 256)⟩ : Rectangle).Covered :=
  globalBox2243 globalEscape1164

theorem globalCoverNode04476 : (⟨(-145 / 128), (-289 / 256), (25 / 128), (51 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-579 / 512) globalCoverNode04474 globalCoverNode04475

theorem globalCoverNode04477 : (⟨(-145 / 128), (-579 / 512), (51 / 256), (13 / 64)⟩ : Rectangle).Covered :=
  globalBox2244 globalEscape1165

theorem globalCoverNode04478 : (⟨(-579 / 512), (-289 / 256), (51 / 256), (13 / 64)⟩ : Rectangle).Covered :=
  globalBox2245 globalEscape1166

theorem globalCoverNode04479 : (⟨(-145 / 128), (-289 / 256), (51 / 256), (13 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-579 / 512) globalCoverNode04477 globalCoverNode04478

theorem globalCoverNode04480 : (⟨(-145 / 128), (-289 / 256), (25 / 128), (13 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (51 / 256) globalCoverNode04476 globalCoverNode04479

theorem globalCoverNode04481 : (⟨(-289 / 256), (-9 / 8), (25 / 128), (51 / 256)⟩ : Rectangle).Covered :=
  globalBox2246 globalRepelling1013

theorem globalCoverNode04482 : (⟨(-289 / 256), (-577 / 512), (51 / 256), (13 / 64)⟩ : Rectangle).Covered :=
  globalBox2247 globalEscape1167

theorem globalCoverNode04483 : (⟨(-577 / 512), (-9 / 8), (51 / 256), (13 / 64)⟩ : Rectangle).Covered :=
  globalBox2248 globalEscape1168

theorem globalCoverNode04484 : (⟨(-289 / 256), (-9 / 8), (51 / 256), (13 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-577 / 512) globalCoverNode04482 globalCoverNode04483

theorem globalCoverNode04485 : (⟨(-289 / 256), (-9 / 8), (25 / 128), (13 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (51 / 256) globalCoverNode04481 globalCoverNode04484

theorem globalCoverNode04486 : (⟨(-145 / 128), (-9 / 8), (25 / 128), (13 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-289 / 256) globalCoverNode04480 globalCoverNode04485

theorem globalCoverNode04487 : (⟨(-145 / 128), (-9 / 8), (3 / 16), (13 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (25 / 128) globalCoverNode04473 globalCoverNode04486

theorem globalCoverNode04488 : (⟨(-73 / 64), (-9 / 8), (3 / 16), (13 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-145 / 128) globalCoverNode04466 globalCoverNode04487

theorem globalCoverNode04489 : (⟨(-73 / 64), (-291 / 256), (13 / 64), (53 / 256)⟩ : Rectangle).Covered :=
  globalBox2249 globalEscape1169

theorem globalCoverNode04490 : (⟨(-73 / 64), (-291 / 256), (53 / 256), (27 / 128)⟩ : Rectangle).Covered :=
  globalBox2250 globalEscape1170

theorem globalCoverNode04491 : (⟨(-73 / 64), (-291 / 256), (13 / 64), (27 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (53 / 256) globalCoverNode04489 globalCoverNode04490

theorem globalCoverNode04492 : (⟨(-291 / 256), (-145 / 128), (13 / 64), (53 / 256)⟩ : Rectangle).Covered :=
  globalBox2251 globalEscape1171

theorem globalCoverNode04493 : (⟨(-291 / 256), (-145 / 128), (53 / 256), (27 / 128)⟩ : Rectangle).Covered :=
  globalBox2252 globalEscape1172

theorem globalCoverNode04494 : (⟨(-291 / 256), (-145 / 128), (13 / 64), (27 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (53 / 256) globalCoverNode04492 globalCoverNode04493

theorem globalCoverNode04495 : (⟨(-73 / 64), (-145 / 128), (13 / 64), (27 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-291 / 256) globalCoverNode04491 globalCoverNode04494

theorem globalCoverNode04496 : (⟨(-73 / 64), (-145 / 128), (27 / 128), (7 / 32)⟩ : Rectangle).Covered :=
  globalBox2253 globalRepelling1014

theorem globalCoverNode04497 : (⟨(-73 / 64), (-145 / 128), (13 / 64), (7 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (27 / 128) globalCoverNode04495 globalCoverNode04496

theorem globalCoverNode04498 : (⟨(-145 / 128), (-289 / 256), (13 / 64), (53 / 256)⟩ : Rectangle).Covered :=
  globalBox2254 globalEscape1173

theorem globalCoverNode04499 : (⟨(-145 / 128), (-289 / 256), (53 / 256), (27 / 128)⟩ : Rectangle).Covered :=
  globalBox2255 globalEscape1174

theorem globalCoverNode04500 : (⟨(-145 / 128), (-289 / 256), (13 / 64), (27 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (53 / 256) globalCoverNode04498 globalCoverNode04499

theorem globalCoverNode04501 : (⟨(-289 / 256), (-9 / 8), (13 / 64), (53 / 256)⟩ : Rectangle).Covered :=
  globalBox2256 globalEscape1175

theorem globalCoverNode04502 : (⟨(-289 / 256), (-9 / 8), (53 / 256), (27 / 128)⟩ : Rectangle).Covered :=
  globalBox2257 globalEscape1176

theorem globalCoverNode04503 : (⟨(-289 / 256), (-9 / 8), (13 / 64), (27 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (53 / 256) globalCoverNode04501 globalCoverNode04502

theorem globalCoverNode04504 : (⟨(-145 / 128), (-9 / 8), (13 / 64), (27 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-289 / 256) globalCoverNode04500 globalCoverNode04503

theorem globalCoverNode04505 : (⟨(-145 / 128), (-289 / 256), (27 / 128), (7 / 32)⟩ : Rectangle).Covered :=
  globalBox2258 globalEscape1177

theorem globalCoverNode04506 : (⟨(-289 / 256), (-9 / 8), (27 / 128), (7 / 32)⟩ : Rectangle).Covered :=
  globalBox2259 globalEscape1178

theorem globalCoverNode04507 : (⟨(-145 / 128), (-9 / 8), (27 / 128), (7 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-289 / 256) globalCoverNode04505 globalCoverNode04506

theorem globalCoverNode04508 : (⟨(-145 / 128), (-9 / 8), (13 / 64), (7 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (27 / 128) globalCoverNode04504 globalCoverNode04507

theorem globalCoverNode04509 : (⟨(-73 / 64), (-9 / 8), (13 / 64), (7 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-145 / 128) globalCoverNode04497 globalCoverNode04508

theorem globalCoverNode04510 : (⟨(-73 / 64), (-9 / 8), (3 / 16), (7 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (13 / 64) globalCoverNode04488 globalCoverNode04509

theorem globalCoverNode04511 : (⟨(-37 / 32), (-9 / 8), (3 / 16), (7 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-73 / 64) globalCoverNode04429 globalCoverNode04510

theorem globalCoverNode04512 : (⟨(-37 / 32), (-73 / 64), (7 / 32), (15 / 64)⟩ : Rectangle).Covered :=
  globalBox2260 globalRepelling1015

theorem globalCoverNode04513 : (⟨(-37 / 32), (-73 / 64), (15 / 64), (1 / 4)⟩ : Rectangle).Covered :=
  globalBox2261 globalRepelling1016

theorem globalCoverNode04514 : (⟨(-37 / 32), (-73 / 64), (7 / 32), (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (15 / 64) globalCoverNode04512 globalCoverNode04513

theorem globalCoverNode04515 : (⟨(-73 / 64), (-145 / 128), (7 / 32), (29 / 128)⟩ : Rectangle).Covered :=
  globalBox2262 globalRepelling1017

theorem globalCoverNode04516 : (⟨(-73 / 64), (-145 / 128), (29 / 128), (15 / 64)⟩ : Rectangle).Covered :=
  globalBox2263 globalEscape1179

theorem globalCoverNode04517 : (⟨(-73 / 64), (-145 / 128), (7 / 32), (15 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (29 / 128) globalCoverNode04515 globalCoverNode04516

theorem globalCoverNode04518 : (⟨(-145 / 128), (-9 / 8), (7 / 32), (29 / 128)⟩ : Rectangle).Covered :=
  globalBox2264 globalEscape1180

theorem globalCoverNode04519 : (⟨(-145 / 128), (-9 / 8), (29 / 128), (15 / 64)⟩ : Rectangle).Covered :=
  globalBox2265 globalEscape1181

theorem globalCoverNode04520 : (⟨(-145 / 128), (-9 / 8), (7 / 32), (15 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (29 / 128) globalCoverNode04518 globalCoverNode04519

theorem globalCoverNode04521 : (⟨(-73 / 64), (-9 / 8), (7 / 32), (15 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-145 / 128) globalCoverNode04517 globalCoverNode04520

theorem globalCoverNode04522 : (⟨(-73 / 64), (-9 / 8), (15 / 64), (1 / 4)⟩ : Rectangle).Covered :=
  globalBox2266 globalRepelling1018

theorem globalCoverNode04523 : (⟨(-73 / 64), (-9 / 8), (7 / 32), (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (15 / 64) globalCoverNode04521 globalCoverNode04522

theorem globalCoverNode04524 : (⟨(-37 / 32), (-9 / 8), (7 / 32), (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-73 / 64) globalCoverNode04514 globalCoverNode04523

theorem globalCoverNode04525 : (⟨(-37 / 32), (-9 / 8), (3 / 16), (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7 / 32) globalCoverNode04511 globalCoverNode04524

theorem globalCoverNode04526 : (⟨(-19 / 16), (-9 / 8), (3 / 16), (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-37 / 32) globalCoverNode04296 globalCoverNode04525

theorem globalCoverNode04527 : (⟨(-19 / 16), (-9 / 8), (1 / 8), (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 16) globalCoverNode04269 globalCoverNode04526

theorem globalCoverNode04528 : (⟨(-5 / 4), (-9 / 8), (1 / 8), (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-19 / 16) globalCoverNode02834 globalCoverNode04527

theorem globalCoverNode04529 : (⟨(-5 / 4), (-9 / 8), 0, (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 8) globalCoverNode02515 globalCoverNode04528

theorem globalCoverNode04530 : (⟨(-9 / 8), (-17 / 16), 0, (1 / 16)⟩ : Rectangle).Covered :=
  globalBox2267 globalRepelling1019

theorem globalCoverNode04531 : (⟨(-9 / 8), (-17 / 16), (1 / 16), (1 / 8)⟩ : Rectangle).Covered :=
  globalBox2268 globalRepelling1020

theorem globalCoverNode04532 : (⟨(-9 / 8), (-17 / 16), 0, (1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 16) globalCoverNode04530 globalCoverNode04531

theorem globalCoverNode04533 : (⟨(-17 / 16), -1, 0, (1 / 16)⟩ : Rectangle).Covered :=
  globalBox2269 globalRepelling1021

theorem globalCoverNode04534 : (⟨(-17 / 16), -1, (1 / 16), (1 / 8)⟩ : Rectangle).Covered :=
  globalBox2270 globalRepelling1022

theorem globalCoverNode04535 : (⟨(-17 / 16), -1, 0, (1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 16) globalCoverNode04533 globalCoverNode04534

theorem globalCoverNode04536 : (⟨(-9 / 8), -1, 0, (1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-17 / 16) globalCoverNode04532 globalCoverNode04535

theorem globalCoverNode04537 : (⟨(-9 / 8), (-35 / 32), (1 / 8), (5 / 32)⟩ : Rectangle).Covered :=
  globalBox2271 globalRepelling1023

theorem globalCoverNode04538 : (⟨(-9 / 8), (-71 / 64), (5 / 32), (11 / 64)⟩ : Rectangle).Covered :=
  globalBox2272 globalRepelling1024

theorem globalCoverNode04539 : (⟨(-9 / 8), (-143 / 128), (11 / 64), (23 / 128)⟩ : Rectangle).Covered :=
  globalBox2273 globalRepelling1025

theorem globalCoverNode04540 : (⟨(-9 / 8), (-143 / 128), (23 / 128), (3 / 16)⟩ : Rectangle).Covered :=
  globalBox2274 globalRepelling1026

theorem globalCoverNode04541 : (⟨(-9 / 8), (-143 / 128), (11 / 64), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (23 / 128) globalCoverNode04539 globalCoverNode04540

theorem globalCoverNode04542 : (⟨(-143 / 128), (-71 / 64), (11 / 64), (23 / 128)⟩ : Rectangle).Covered :=
  globalBox2275 globalRepelling1027

theorem globalCoverNode04543 : (⟨(-143 / 128), (-71 / 64), (23 / 128), (3 / 16)⟩ : Rectangle).Covered :=
  globalBox2276 globalRepelling1028

theorem globalCoverNode04544 : (⟨(-143 / 128), (-71 / 64), (11 / 64), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (23 / 128) globalCoverNode04542 globalCoverNode04543

theorem globalCoverNode04545 : (⟨(-9 / 8), (-71 / 64), (11 / 64), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-143 / 128) globalCoverNode04541 globalCoverNode04544

theorem globalCoverNode04546 : (⟨(-9 / 8), (-71 / 64), (5 / 32), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (11 / 64) globalCoverNode04538 globalCoverNode04545

theorem globalCoverNode04547 : (⟨(-71 / 64), (-35 / 32), (5 / 32), (11 / 64)⟩ : Rectangle).Covered :=
  globalBox2277 globalRepelling1029

theorem globalCoverNode04548 : (⟨(-71 / 64), (-35 / 32), (11 / 64), (3 / 16)⟩ : Rectangle).Covered :=
  globalBox2278 globalRepelling1030

theorem globalCoverNode04549 : (⟨(-71 / 64), (-35 / 32), (5 / 32), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (11 / 64) globalCoverNode04547 globalCoverNode04548

theorem globalCoverNode04550 : (⟨(-9 / 8), (-35 / 32), (5 / 32), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-71 / 64) globalCoverNode04546 globalCoverNode04549

theorem globalCoverNode04551 : (⟨(-9 / 8), (-35 / 32), (1 / 8), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (5 / 32) globalCoverNode04537 globalCoverNode04550

theorem globalCoverNode04552 : (⟨(-35 / 32), (-17 / 16), (1 / 8), (5 / 32)⟩ : Rectangle).Covered :=
  globalBox2279 globalRepelling1031

theorem globalCoverNode04553 : (⟨(-35 / 32), (-17 / 16), (5 / 32), (3 / 16)⟩ : Rectangle).Covered :=
  globalBox2280 globalRepelling1032

theorem globalCoverNode04554 : (⟨(-35 / 32), (-17 / 16), (1 / 8), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (5 / 32) globalCoverNode04552 globalCoverNode04553

theorem globalCoverNode04555 : (⟨(-9 / 8), (-17 / 16), (1 / 8), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-35 / 32) globalCoverNode04551 globalCoverNode04554

theorem globalCoverNode04556 : (⟨(-9 / 8), (-143 / 128), (3 / 16), (25 / 128)⟩ : Rectangle).Covered :=
  globalBox2281 globalRepelling1033

theorem globalCoverNode04557 : (⟨(-9 / 8), (-287 / 256), (25 / 128), (51 / 256)⟩ : Rectangle).Covered :=
  globalBox2282 globalRepelling1034

theorem globalCoverNode04558 : (⟨(-9 / 8), (-287 / 256), (51 / 256), (13 / 64)⟩ : Rectangle).Covered :=
  globalBox2283 globalRepelling1035

theorem globalCoverNode04559 : (⟨(-9 / 8), (-287 / 256), (25 / 128), (13 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (51 / 256) globalCoverNode04557 globalCoverNode04558

theorem globalCoverNode04560 : (⟨(-287 / 256), (-143 / 128), (25 / 128), (51 / 256)⟩ : Rectangle).Covered :=
  globalBox2284 globalRepelling1036

theorem globalCoverNode04561 : (⟨(-287 / 256), (-143 / 128), (51 / 256), (13 / 64)⟩ : Rectangle).Covered :=
  globalBox2285 globalEscape1182

theorem globalCoverNode04562 : (⟨(-287 / 256), (-143 / 128), (25 / 128), (13 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (51 / 256) globalCoverNode04560 globalCoverNode04561

theorem globalCoverNode04563 : (⟨(-9 / 8), (-143 / 128), (25 / 128), (13 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-287 / 256) globalCoverNode04559 globalCoverNode04562

theorem globalCoverNode04564 : (⟨(-9 / 8), (-143 / 128), (3 / 16), (13 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (25 / 128) globalCoverNode04556 globalCoverNode04563

theorem globalCoverNode04565 : (⟨(-143 / 128), (-71 / 64), (3 / 16), (25 / 128)⟩ : Rectangle).Covered :=
  globalBox2286 globalRepelling1037

theorem globalCoverNode04566 : (⟨(-143 / 128), (-71 / 64), (25 / 128), (13 / 64)⟩ : Rectangle).Covered :=
  globalBox2287 globalRepelling1038

theorem globalCoverNode04567 : (⟨(-143 / 128), (-71 / 64), (3 / 16), (13 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (25 / 128) globalCoverNode04565 globalCoverNode04566

theorem globalCoverNode04568 : (⟨(-9 / 8), (-71 / 64), (3 / 16), (13 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-143 / 128) globalCoverNode04564 globalCoverNode04567

theorem globalCoverNode04569 : (⟨(-9 / 8), (-287 / 256), (13 / 64), (53 / 256)⟩ : Rectangle).Covered :=
  globalBox2288 globalEscape1183

theorem globalCoverNode04570 : (⟨(-9 / 8), (-287 / 256), (53 / 256), (27 / 128)⟩ : Rectangle).Covered :=
  globalBox2289 globalEscape1184

theorem globalCoverNode04571 : (⟨(-9 / 8), (-287 / 256), (13 / 64), (27 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (53 / 256) globalCoverNode04569 globalCoverNode04570

theorem globalCoverNode04572 : (⟨(-287 / 256), (-143 / 128), (13 / 64), (53 / 256)⟩ : Rectangle).Covered :=
  globalBox2290 globalEscape1185

theorem globalCoverNode04573 : (⟨(-287 / 256), (-143 / 128), (53 / 256), (27 / 128)⟩ : Rectangle).Covered :=
  globalBox2291 globalEscape1186

theorem globalCoverNode04574 : (⟨(-287 / 256), (-143 / 128), (13 / 64), (27 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (53 / 256) globalCoverNode04572 globalCoverNode04573

theorem globalCoverNode04575 : (⟨(-9 / 8), (-143 / 128), (13 / 64), (27 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-287 / 256) globalCoverNode04571 globalCoverNode04574

theorem globalCoverNode04576 : (⟨(-9 / 8), (-287 / 256), (27 / 128), (7 / 32)⟩ : Rectangle).Covered :=
  globalBox2292 globalEscape1187

theorem globalCoverNode04577 : (⟨(-287 / 256), (-143 / 128), (27 / 128), (7 / 32)⟩ : Rectangle).Covered :=
  globalBox2293 globalEscape1188

theorem globalCoverNode04578 : (⟨(-9 / 8), (-143 / 128), (27 / 128), (7 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-287 / 256) globalCoverNode04576 globalCoverNode04577

theorem globalCoverNode04579 : (⟨(-9 / 8), (-143 / 128), (13 / 64), (7 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (27 / 128) globalCoverNode04575 globalCoverNode04578

theorem globalCoverNode04580 : (⟨(-143 / 128), (-285 / 256), (13 / 64), (53 / 256)⟩ : Rectangle).Covered :=
  globalBox2294 globalEscape1189

theorem globalCoverNode04581 : (⟨(-143 / 128), (-285 / 256), (53 / 256), (27 / 128)⟩ : Rectangle).Covered :=
  globalBox2295 globalEscape1190

theorem globalCoverNode04582 : (⟨(-143 / 128), (-285 / 256), (13 / 64), (27 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (53 / 256) globalCoverNode04580 globalCoverNode04581

theorem globalCoverNode04583 : (⟨(-285 / 256), (-71 / 64), (13 / 64), (27 / 128)⟩ : Rectangle).Covered :=
  globalBox2296 globalEscape1191

theorem globalCoverNode04584 : (⟨(-143 / 128), (-71 / 64), (13 / 64), (27 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-285 / 256) globalCoverNode04582 globalCoverNode04583

theorem globalCoverNode04585 : (⟨(-143 / 128), (-285 / 256), (27 / 128), (7 / 32)⟩ : Rectangle).Covered :=
  globalBox2297 globalEscape1192

theorem globalCoverNode04586 : (⟨(-285 / 256), (-71 / 64), (27 / 128), (7 / 32)⟩ : Rectangle).Covered :=
  globalBox2298 globalEscape1193

theorem globalCoverNode04587 : (⟨(-143 / 128), (-71 / 64), (27 / 128), (7 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-285 / 256) globalCoverNode04585 globalCoverNode04586

theorem globalCoverNode04588 : (⟨(-143 / 128), (-71 / 64), (13 / 64), (7 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (27 / 128) globalCoverNode04584 globalCoverNode04587

theorem globalCoverNode04589 : (⟨(-9 / 8), (-71 / 64), (13 / 64), (7 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-143 / 128) globalCoverNode04579 globalCoverNode04588

theorem globalCoverNode04590 : (⟨(-9 / 8), (-71 / 64), (3 / 16), (7 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (13 / 64) globalCoverNode04568 globalCoverNode04589

theorem globalCoverNode04591 : (⟨(-71 / 64), (-35 / 32), (3 / 16), (13 / 64)⟩ : Rectangle).Covered :=
  globalBox2299 globalRepelling1039

theorem globalCoverNode04592 : (⟨(-71 / 64), (-283 / 256), (13 / 64), (27 / 128)⟩ : Rectangle).Covered :=
  globalBox2300 globalEscape1194

theorem globalCoverNode04593 : (⟨(-283 / 256), (-141 / 128), (13 / 64), (27 / 128)⟩ : Rectangle).Covered :=
  globalBox2301 globalEscape1195

theorem globalCoverNode04594 : (⟨(-71 / 64), (-141 / 128), (13 / 64), (27 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-283 / 256) globalCoverNode04592 globalCoverNode04593

theorem globalCoverNode04595 : (⟨(-71 / 64), (-141 / 128), (27 / 128), (7 / 32)⟩ : Rectangle).Covered :=
  globalBox2302 globalEscape1196

theorem globalCoverNode04596 : (⟨(-71 / 64), (-141 / 128), (13 / 64), (7 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (27 / 128) globalCoverNode04594 globalCoverNode04595

theorem globalCoverNode04597 : (⟨(-141 / 128), (-35 / 32), (13 / 64), (27 / 128)⟩ : Rectangle).Covered :=
  globalBox2303 globalRepelling1040

theorem globalCoverNode04598 : (⟨(-141 / 128), (-35 / 32), (27 / 128), (7 / 32)⟩ : Rectangle).Covered :=
  globalBox2304 globalEscape1197

theorem globalCoverNode04599 : (⟨(-141 / 128), (-35 / 32), (13 / 64), (7 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (27 / 128) globalCoverNode04597 globalCoverNode04598

theorem globalCoverNode04600 : (⟨(-71 / 64), (-35 / 32), (13 / 64), (7 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-141 / 128) globalCoverNode04596 globalCoverNode04599

theorem globalCoverNode04601 : (⟨(-71 / 64), (-35 / 32), (3 / 16), (7 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (13 / 64) globalCoverNode04591 globalCoverNode04600

theorem globalCoverNode04602 : (⟨(-9 / 8), (-35 / 32), (3 / 16), (7 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-71 / 64) globalCoverNode04590 globalCoverNode04601

theorem globalCoverNode04603 : (⟨(-9 / 8), (-143 / 128), (7 / 32), (29 / 128)⟩ : Rectangle).Covered :=
  globalBox2305 globalEscape1198

theorem globalCoverNode04604 : (⟨(-9 / 8), (-143 / 128), (29 / 128), (15 / 64)⟩ : Rectangle).Covered :=
  globalBox2306 globalEscape1199

theorem globalCoverNode04605 : (⟨(-9 / 8), (-143 / 128), (7 / 32), (15 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (29 / 128) globalCoverNode04603 globalCoverNode04604

theorem globalCoverNode04606 : (⟨(-143 / 128), (-71 / 64), (7 / 32), (29 / 128)⟩ : Rectangle).Covered :=
  globalBox2307 globalEscape1200

theorem globalCoverNode04607 : (⟨(-143 / 128), (-71 / 64), (29 / 128), (15 / 64)⟩ : Rectangle).Covered :=
  globalBox2308 globalEscape1201

end Submission.Obl.characteristic_ray_cover_second_quadrant.GlobalParameterCover
