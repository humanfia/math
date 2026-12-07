import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_second_quadrant.GlobalCoverGlue008

open Submission.Obl.relative_characteristic_wake
open Submission.Obl.localized_attachment_neutral_data

namespace Submission.Obl.characteristic_ray_cover_second_quadrant.GlobalParameterCover

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalCoverNode02304 : (⟨(-11 / 8), (-87 / 64), (1 / 8), (9 / 64)⟩ : Rectangle).Covered :=
  globalBox1154 globalRepelling0575

theorem globalCoverNode02305 : (⟨(-11 / 8), (-87 / 64), (9 / 64), (5 / 32)⟩ : Rectangle).Covered :=
  globalBox1155 globalRepelling0576

theorem globalCoverNode02306 : (⟨(-11 / 8), (-87 / 64), (1 / 8), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (9 / 64) globalCoverNode02304 globalCoverNode02305

theorem globalCoverNode02307 : (⟨(-87 / 64), (-43 / 32), (1 / 8), (9 / 64)⟩ : Rectangle).Covered :=
  globalBox1156 globalRepelling0577

theorem globalCoverNode02308 : (⟨(-87 / 64), (-43 / 32), (9 / 64), (5 / 32)⟩ : Rectangle).Covered :=
  globalBox1157 globalRepelling0578

theorem globalCoverNode02309 : (⟨(-87 / 64), (-43 / 32), (1 / 8), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (9 / 64) globalCoverNode02307 globalCoverNode02308

theorem globalCoverNode02310 : (⟨(-11 / 8), (-43 / 32), (1 / 8), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-87 / 64) globalCoverNode02306 globalCoverNode02309

theorem globalCoverNode02311 : (⟨(-11 / 8), (-87 / 64), (5 / 32), (11 / 64)⟩ : Rectangle).Covered :=
  globalBox1158 globalEscape0542

theorem globalCoverNode02312 : (⟨(-11 / 8), (-87 / 64), (11 / 64), (3 / 16)⟩ : Rectangle).Covered :=
  globalBox1159 globalEscape0543

theorem globalCoverNode02313 : (⟨(-11 / 8), (-87 / 64), (5 / 32), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (11 / 64) globalCoverNode02311 globalCoverNode02312

theorem globalCoverNode02314 : (⟨(-87 / 64), (-43 / 32), (5 / 32), (11 / 64)⟩ : Rectangle).Covered :=
  globalBox1160 globalEscape0544

theorem globalCoverNode02315 : (⟨(-87 / 64), (-43 / 32), (11 / 64), (3 / 16)⟩ : Rectangle).Covered :=
  globalBox1161 globalEscape0545

theorem globalCoverNode02316 : (⟨(-87 / 64), (-43 / 32), (5 / 32), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (11 / 64) globalCoverNode02314 globalCoverNode02315

theorem globalCoverNode02317 : (⟨(-11 / 8), (-43 / 32), (5 / 32), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-87 / 64) globalCoverNode02313 globalCoverNode02316

theorem globalCoverNode02318 : (⟨(-11 / 8), (-43 / 32), (1 / 8), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (5 / 32) globalCoverNode02310 globalCoverNode02317

theorem globalCoverNode02319 : (⟨(-43 / 32), (-85 / 64), (1 / 8), (9 / 64)⟩ : Rectangle).Covered :=
  globalBox1162 globalRepelling0579

theorem globalCoverNode02320 : (⟨(-43 / 32), (-85 / 64), (9 / 64), (5 / 32)⟩ : Rectangle).Covered :=
  globalBox1163 globalRepelling0580

theorem globalCoverNode02321 : (⟨(-43 / 32), (-85 / 64), (1 / 8), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (9 / 64) globalCoverNode02319 globalCoverNode02320

theorem globalCoverNode02322 : (⟨(-85 / 64), (-21 / 16), (1 / 8), (9 / 64)⟩ : Rectangle).Covered :=
  globalBox1164 globalRepelling0581

theorem globalCoverNode02323 : (⟨(-85 / 64), (-169 / 128), (9 / 64), (19 / 128)⟩ : Rectangle).Covered :=
  globalBox1165 globalEscape0546

theorem globalCoverNode02324 : (⟨(-85 / 64), (-169 / 128), (19 / 128), (5 / 32)⟩ : Rectangle).Covered :=
  globalBox1166 globalEscape0547

theorem globalCoverNode02325 : (⟨(-85 / 64), (-169 / 128), (9 / 64), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (19 / 128) globalCoverNode02323 globalCoverNode02324

theorem globalCoverNode02326 : (⟨(-169 / 128), (-21 / 16), (9 / 64), (19 / 128)⟩ : Rectangle).Covered :=
  globalBox1167 globalEscape0548

theorem globalCoverNode02327 : (⟨(-169 / 128), (-21 / 16), (19 / 128), (5 / 32)⟩ : Rectangle).Covered :=
  globalBox1168 globalEscape0549

theorem globalCoverNode02328 : (⟨(-169 / 128), (-21 / 16), (9 / 64), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (19 / 128) globalCoverNode02326 globalCoverNode02327

theorem globalCoverNode02329 : (⟨(-85 / 64), (-21 / 16), (9 / 64), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-169 / 128) globalCoverNode02325 globalCoverNode02328

theorem globalCoverNode02330 : (⟨(-85 / 64), (-21 / 16), (1 / 8), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (9 / 64) globalCoverNode02322 globalCoverNode02329

theorem globalCoverNode02331 : (⟨(-43 / 32), (-21 / 16), (1 / 8), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-85 / 64) globalCoverNode02321 globalCoverNode02330

theorem globalCoverNode02332 : (⟨(-43 / 32), (-171 / 128), (5 / 32), (11 / 64)⟩ : Rectangle).Covered :=
  globalBox1169 globalEscape0550

theorem globalCoverNode02333 : (⟨(-171 / 128), (-85 / 64), (5 / 32), (11 / 64)⟩ : Rectangle).Covered :=
  globalBox1170 globalEscape0551

theorem globalCoverNode02334 : (⟨(-43 / 32), (-85 / 64), (5 / 32), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-171 / 128) globalCoverNode02332 globalCoverNode02333

theorem globalCoverNode02335 : (⟨(-43 / 32), (-85 / 64), (11 / 64), (3 / 16)⟩ : Rectangle).Covered :=
  globalBox1171 globalEscape0552

theorem globalCoverNode02336 : (⟨(-43 / 32), (-85 / 64), (5 / 32), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (11 / 64) globalCoverNode02334 globalCoverNode02335

theorem globalCoverNode02337 : (⟨(-85 / 64), (-169 / 128), (5 / 32), (11 / 64)⟩ : Rectangle).Covered :=
  globalBox1172 globalEscape0553

theorem globalCoverNode02338 : (⟨(-169 / 128), (-21 / 16), (5 / 32), (11 / 64)⟩ : Rectangle).Covered :=
  globalBox1173 globalEscape0554

theorem globalCoverNode02339 : (⟨(-85 / 64), (-21 / 16), (5 / 32), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-169 / 128) globalCoverNode02337 globalCoverNode02338

theorem globalCoverNode02340 : (⟨(-85 / 64), (-169 / 128), (11 / 64), (3 / 16)⟩ : Rectangle).Covered :=
  globalBox1174 globalEscape0555

theorem globalCoverNode02341 : (⟨(-169 / 128), (-21 / 16), (11 / 64), (3 / 16)⟩ : Rectangle).Covered :=
  globalBox1175 globalEscape0556

theorem globalCoverNode02342 : (⟨(-85 / 64), (-21 / 16), (11 / 64), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-169 / 128) globalCoverNode02340 globalCoverNode02341

theorem globalCoverNode02343 : (⟨(-85 / 64), (-21 / 16), (5 / 32), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (11 / 64) globalCoverNode02339 globalCoverNode02342

theorem globalCoverNode02344 : (⟨(-43 / 32), (-21 / 16), (5 / 32), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-85 / 64) globalCoverNode02336 globalCoverNode02343

theorem globalCoverNode02345 : (⟨(-43 / 32), (-21 / 16), (1 / 8), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (5 / 32) globalCoverNode02331 globalCoverNode02344

theorem globalCoverNode02346 : (⟨(-11 / 8), (-21 / 16), (1 / 8), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-43 / 32) globalCoverNode02318 globalCoverNode02345

theorem globalCoverNode02347 : (⟨(-11 / 8), (-87 / 64), (3 / 16), (7 / 32)⟩ : Rectangle).Covered :=
  globalBox1176 globalEscape0557

theorem globalCoverNode02348 : (⟨(-87 / 64), (-43 / 32), (3 / 16), (13 / 64)⟩ : Rectangle).Covered :=
  globalBox1177 globalEscape0558

theorem globalCoverNode02349 : (⟨(-87 / 64), (-43 / 32), (13 / 64), (7 / 32)⟩ : Rectangle).Covered :=
  globalBox1178 globalEscape0559

theorem globalCoverNode02350 : (⟨(-87 / 64), (-43 / 32), (3 / 16), (7 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (13 / 64) globalCoverNode02348 globalCoverNode02349

theorem globalCoverNode02351 : (⟨(-11 / 8), (-43 / 32), (3 / 16), (7 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-87 / 64) globalCoverNode02347 globalCoverNode02350

theorem globalCoverNode02352 : (⟨(-11 / 8), (-43 / 32), (7 / 32), (1 / 4)⟩ : Rectangle).Covered :=
  globalBox1179 globalEscape0560

theorem globalCoverNode02353 : (⟨(-11 / 8), (-43 / 32), (3 / 16), (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7 / 32) globalCoverNode02351 globalCoverNode02352

theorem globalCoverNode02354 : (⟨(-43 / 32), (-85 / 64), (3 / 16), (13 / 64)⟩ : Rectangle).Covered :=
  globalBox1180 globalEscape0561

theorem globalCoverNode02355 : (⟨(-43 / 32), (-85 / 64), (13 / 64), (7 / 32)⟩ : Rectangle).Covered :=
  globalBox1181 globalEscape0562

theorem globalCoverNode02356 : (⟨(-43 / 32), (-85 / 64), (3 / 16), (7 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (13 / 64) globalCoverNode02354 globalCoverNode02355

theorem globalCoverNode02357 : (⟨(-85 / 64), (-21 / 16), (3 / 16), (13 / 64)⟩ : Rectangle).Covered :=
  globalBox1182 globalEscape0563

theorem globalCoverNode02358 : (⟨(-85 / 64), (-21 / 16), (13 / 64), (7 / 32)⟩ : Rectangle).Covered :=
  globalBox1183 globalEscape0564

theorem globalCoverNode02359 : (⟨(-85 / 64), (-21 / 16), (3 / 16), (7 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (13 / 64) globalCoverNode02357 globalCoverNode02358

theorem globalCoverNode02360 : (⟨(-43 / 32), (-21 / 16), (3 / 16), (7 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-85 / 64) globalCoverNode02356 globalCoverNode02359

theorem globalCoverNode02361 : (⟨(-43 / 32), (-21 / 16), (7 / 32), (1 / 4)⟩ : Rectangle).Covered :=
  globalBox1184 globalRepelling0582

theorem globalCoverNode02362 : (⟨(-43 / 32), (-21 / 16), (3 / 16), (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7 / 32) globalCoverNode02360 globalCoverNode02361

theorem globalCoverNode02363 : (⟨(-11 / 8), (-21 / 16), (3 / 16), (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-43 / 32) globalCoverNode02353 globalCoverNode02362

theorem globalCoverNode02364 : (⟨(-11 / 8), (-21 / 16), (1 / 8), (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 16) globalCoverNode02346 globalCoverNode02363

theorem globalCoverNode02365 : (⟨(-21 / 16), (-83 / 64), (1 / 8), (9 / 64)⟩ : Rectangle).Covered :=
  globalBox1185 globalRepelling0583

theorem globalCoverNode02366 : (⟨(-21 / 16), (-167 / 128), (9 / 64), (19 / 128)⟩ : Rectangle).Covered :=
  globalBox1186 globalEscape0565

theorem globalCoverNode02367 : (⟨(-21 / 16), (-167 / 128), (19 / 128), (5 / 32)⟩ : Rectangle).Covered :=
  globalBox1187 globalEscape0566

theorem globalCoverNode02368 : (⟨(-21 / 16), (-167 / 128), (9 / 64), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (19 / 128) globalCoverNode02366 globalCoverNode02367

theorem globalCoverNode02369 : (⟨(-167 / 128), (-83 / 64), (9 / 64), (19 / 128)⟩ : Rectangle).Covered :=
  globalBox1188 globalEscape0567

theorem globalCoverNode02370 : (⟨(-167 / 128), (-83 / 64), (19 / 128), (5 / 32)⟩ : Rectangle).Covered :=
  globalBox1189 globalEscape0568

theorem globalCoverNode02371 : (⟨(-167 / 128), (-83 / 64), (9 / 64), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (19 / 128) globalCoverNode02369 globalCoverNode02370

theorem globalCoverNode02372 : (⟨(-21 / 16), (-83 / 64), (9 / 64), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-167 / 128) globalCoverNode02368 globalCoverNode02371

theorem globalCoverNode02373 : (⟨(-21 / 16), (-83 / 64), (1 / 8), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (9 / 64) globalCoverNode02365 globalCoverNode02372

theorem globalCoverNode02374 : (⟨(-83 / 64), (-41 / 32), (1 / 8), (9 / 64)⟩ : Rectangle).Covered :=
  globalBox1190 globalRepelling0584

theorem globalCoverNode02375 : (⟨(-83 / 64), (-165 / 128), (9 / 64), (19 / 128)⟩ : Rectangle).Covered :=
  globalBox1191 globalEscape0569

theorem globalCoverNode02376 : (⟨(-83 / 64), (-165 / 128), (19 / 128), (5 / 32)⟩ : Rectangle).Covered :=
  globalBox1192 globalEscape0570

theorem globalCoverNode02377 : (⟨(-83 / 64), (-165 / 128), (9 / 64), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (19 / 128) globalCoverNode02375 globalCoverNode02376

theorem globalCoverNode02378 : (⟨(-165 / 128), (-41 / 32), (9 / 64), (19 / 128)⟩ : Rectangle).Covered :=
  globalBox1193 globalEscape0571

theorem globalCoverNode02379 : (⟨(-165 / 128), (-41 / 32), (19 / 128), (5 / 32)⟩ : Rectangle).Covered :=
  globalBox1194 globalEscape0572

theorem globalCoverNode02380 : (⟨(-165 / 128), (-41 / 32), (9 / 64), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (19 / 128) globalCoverNode02378 globalCoverNode02379

theorem globalCoverNode02381 : (⟨(-83 / 64), (-41 / 32), (9 / 64), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-165 / 128) globalCoverNode02377 globalCoverNode02380

theorem globalCoverNode02382 : (⟨(-83 / 64), (-41 / 32), (1 / 8), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (9 / 64) globalCoverNode02374 globalCoverNode02381

theorem globalCoverNode02383 : (⟨(-21 / 16), (-41 / 32), (1 / 8), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-83 / 64) globalCoverNode02373 globalCoverNode02382

theorem globalCoverNode02384 : (⟨(-21 / 16), (-167 / 128), (5 / 32), (11 / 64)⟩ : Rectangle).Covered :=
  globalBox1195 globalEscape0573

theorem globalCoverNode02385 : (⟨(-167 / 128), (-83 / 64), (5 / 32), (21 / 128)⟩ : Rectangle).Covered :=
  globalBox1196 globalEscape0574

theorem globalCoverNode02386 : (⟨(-167 / 128), (-83 / 64), (21 / 128), (11 / 64)⟩ : Rectangle).Covered :=
  globalBox1197 globalEscape0575

theorem globalCoverNode02387 : (⟨(-167 / 128), (-83 / 64), (5 / 32), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (21 / 128) globalCoverNode02385 globalCoverNode02386

theorem globalCoverNode02388 : (⟨(-21 / 16), (-83 / 64), (5 / 32), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-167 / 128) globalCoverNode02384 globalCoverNode02387

theorem globalCoverNode02389 : (⟨(-21 / 16), (-167 / 128), (11 / 64), (3 / 16)⟩ : Rectangle).Covered :=
  globalBox1198 globalEscape0576

theorem globalCoverNode02390 : (⟨(-167 / 128), (-83 / 64), (11 / 64), (3 / 16)⟩ : Rectangle).Covered :=
  globalBox1199 globalEscape0577

theorem globalCoverNode02391 : (⟨(-21 / 16), (-83 / 64), (11 / 64), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-167 / 128) globalCoverNode02389 globalCoverNode02390

theorem globalCoverNode02392 : (⟨(-21 / 16), (-83 / 64), (5 / 32), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (11 / 64) globalCoverNode02388 globalCoverNode02391

theorem globalCoverNode02393 : (⟨(-83 / 64), (-165 / 128), (5 / 32), (21 / 128)⟩ : Rectangle).Covered :=
  globalBox1200 globalEscape0578

theorem globalCoverNode02394 : (⟨(-83 / 64), (-165 / 128), (21 / 128), (11 / 64)⟩ : Rectangle).Covered :=
  globalBox1201 globalEscape0579

theorem globalCoverNode02395 : (⟨(-83 / 64), (-165 / 128), (5 / 32), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (21 / 128) globalCoverNode02393 globalCoverNode02394

theorem globalCoverNode02396 : (⟨(-165 / 128), (-41 / 32), (5 / 32), (21 / 128)⟩ : Rectangle).Covered :=
  globalBox1202 globalEscape0580

theorem globalCoverNode02397 : (⟨(-165 / 128), (-41 / 32), (21 / 128), (11 / 64)⟩ : Rectangle).Covered :=
  globalBox1203 globalEscape0581

theorem globalCoverNode02398 : (⟨(-165 / 128), (-41 / 32), (5 / 32), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (21 / 128) globalCoverNode02396 globalCoverNode02397

theorem globalCoverNode02399 : (⟨(-83 / 64), (-41 / 32), (5 / 32), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-165 / 128) globalCoverNode02395 globalCoverNode02398

theorem globalCoverNode02400 : (⟨(-83 / 64), (-165 / 128), (11 / 64), (3 / 16)⟩ : Rectangle).Covered :=
  globalBox1204 globalEscape0582

theorem globalCoverNode02401 : (⟨(-165 / 128), (-41 / 32), (11 / 64), (23 / 128)⟩ : Rectangle).Covered :=
  globalBox1205 globalEscape0583

theorem globalCoverNode02402 : (⟨(-165 / 128), (-41 / 32), (23 / 128), (3 / 16)⟩ : Rectangle).Covered :=
  globalBox1206 globalEscape0584

theorem globalCoverNode02403 : (⟨(-165 / 128), (-41 / 32), (11 / 64), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (23 / 128) globalCoverNode02401 globalCoverNode02402

theorem globalCoverNode02404 : (⟨(-83 / 64), (-41 / 32), (11 / 64), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-165 / 128) globalCoverNode02400 globalCoverNode02403

theorem globalCoverNode02405 : (⟨(-83 / 64), (-41 / 32), (5 / 32), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (11 / 64) globalCoverNode02399 globalCoverNode02404

theorem globalCoverNode02406 : (⟨(-21 / 16), (-41 / 32), (5 / 32), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-83 / 64) globalCoverNode02392 globalCoverNode02405

theorem globalCoverNode02407 : (⟨(-21 / 16), (-41 / 32), (1 / 8), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (5 / 32) globalCoverNode02383 globalCoverNode02406

theorem globalCoverNode02408 : (⟨(-41 / 32), (-81 / 64), (1 / 8), (9 / 64)⟩ : Rectangle).Covered :=
  globalBox1207 globalRepelling0585

theorem globalCoverNode02409 : (⟨(-41 / 32), (-163 / 128), (9 / 64), (19 / 128)⟩ : Rectangle).Covered :=
  globalBox1208 globalEscape0585

theorem globalCoverNode02410 : (⟨(-41 / 32), (-163 / 128), (19 / 128), (5 / 32)⟩ : Rectangle).Covered :=
  globalBox1209 globalEscape0586

theorem globalCoverNode02411 : (⟨(-41 / 32), (-163 / 128), (9 / 64), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (19 / 128) globalCoverNode02409 globalCoverNode02410

theorem globalCoverNode02412 : (⟨(-163 / 128), (-81 / 64), (9 / 64), (19 / 128)⟩ : Rectangle).Covered :=
  globalBox1210 globalEscape0587

theorem globalCoverNode02413 : (⟨(-163 / 128), (-81 / 64), (19 / 128), (5 / 32)⟩ : Rectangle).Covered :=
  globalBox1211 globalEscape0588

theorem globalCoverNode02414 : (⟨(-163 / 128), (-81 / 64), (9 / 64), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (19 / 128) globalCoverNode02412 globalCoverNode02413

theorem globalCoverNode02415 : (⟨(-41 / 32), (-81 / 64), (9 / 64), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-163 / 128) globalCoverNode02411 globalCoverNode02414

theorem globalCoverNode02416 : (⟨(-41 / 32), (-81 / 64), (1 / 8), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (9 / 64) globalCoverNode02408 globalCoverNode02415

theorem globalCoverNode02417 : (⟨(-81 / 64), (-5 / 4), (1 / 8), (9 / 64)⟩ : Rectangle).Covered :=
  globalBox1212 globalRepelling0586

theorem globalCoverNode02418 : (⟨(-81 / 64), (-161 / 128), (9 / 64), (19 / 128)⟩ : Rectangle).Covered :=
  globalBox1213 globalRepelling0587

theorem globalCoverNode02419 : (⟨(-81 / 64), (-323 / 256), (19 / 128), (5 / 32)⟩ : Rectangle).Covered :=
  globalBox1214 globalEscape0589

theorem globalCoverNode02420 : (⟨(-323 / 256), (-161 / 128), (19 / 128), (5 / 32)⟩ : Rectangle).Covered :=
  globalBox1215 globalEscape0590

theorem globalCoverNode02421 : (⟨(-81 / 64), (-161 / 128), (19 / 128), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-323 / 256) globalCoverNode02419 globalCoverNode02420

theorem globalCoverNode02422 : (⟨(-81 / 64), (-161 / 128), (9 / 64), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (19 / 128) globalCoverNode02418 globalCoverNode02421

theorem globalCoverNode02423 : (⟨(-161 / 128), (-5 / 4), (9 / 64), (19 / 128)⟩ : Rectangle).Covered :=
  globalBox1216 globalRepelling0588

theorem globalCoverNode02424 : (⟨(-161 / 128), (-321 / 256), (19 / 128), (5 / 32)⟩ : Rectangle).Covered :=
  globalBox1217 globalEscape0591

theorem globalCoverNode02425 : (⟨(-321 / 256), (-5 / 4), (19 / 128), (5 / 32)⟩ : Rectangle).Covered :=
  globalBox1218 globalEscape0592

theorem globalCoverNode02426 : (⟨(-161 / 128), (-5 / 4), (19 / 128), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-321 / 256) globalCoverNode02424 globalCoverNode02425

theorem globalCoverNode02427 : (⟨(-161 / 128), (-5 / 4), (9 / 64), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (19 / 128) globalCoverNode02423 globalCoverNode02426

theorem globalCoverNode02428 : (⟨(-81 / 64), (-5 / 4), (9 / 64), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-161 / 128) globalCoverNode02422 globalCoverNode02427

theorem globalCoverNode02429 : (⟨(-81 / 64), (-5 / 4), (1 / 8), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (9 / 64) globalCoverNode02417 globalCoverNode02428

theorem globalCoverNode02430 : (⟨(-41 / 32), (-5 / 4), (1 / 8), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-81 / 64) globalCoverNode02416 globalCoverNode02429

theorem globalCoverNode02431 : (⟨(-41 / 32), (-163 / 128), (5 / 32), (21 / 128)⟩ : Rectangle).Covered :=
  globalBox1219 globalEscape0593

theorem globalCoverNode02432 : (⟨(-41 / 32), (-163 / 128), (21 / 128), (11 / 64)⟩ : Rectangle).Covered :=
  globalBox1220 globalEscape0594

theorem globalCoverNode02433 : (⟨(-41 / 32), (-163 / 128), (5 / 32), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (21 / 128) globalCoverNode02431 globalCoverNode02432

theorem globalCoverNode02434 : (⟨(-163 / 128), (-81 / 64), (5 / 32), (21 / 128)⟩ : Rectangle).Covered :=
  globalBox1221 globalEscape0595

theorem globalCoverNode02435 : (⟨(-163 / 128), (-81 / 64), (21 / 128), (11 / 64)⟩ : Rectangle).Covered :=
  globalBox1222 globalEscape0596

theorem globalCoverNode02436 : (⟨(-163 / 128), (-81 / 64), (5 / 32), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (21 / 128) globalCoverNode02434 globalCoverNode02435

theorem globalCoverNode02437 : (⟨(-41 / 32), (-81 / 64), (5 / 32), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-163 / 128) globalCoverNode02433 globalCoverNode02436

theorem globalCoverNode02438 : (⟨(-41 / 32), (-81 / 64), (11 / 64), (3 / 16)⟩ : Rectangle).Covered :=
  globalBox1223 globalRepelling0589

theorem globalCoverNode02439 : (⟨(-41 / 32), (-81 / 64), (5 / 32), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (11 / 64) globalCoverNode02437 globalCoverNode02438

theorem globalCoverNode02440 : (⟨(-81 / 64), (-323 / 256), (5 / 32), (21 / 128)⟩ : Rectangle).Covered :=
  globalBox1224 globalEscape0597

theorem globalCoverNode02441 : (⟨(-323 / 256), (-161 / 128), (5 / 32), (21 / 128)⟩ : Rectangle).Covered :=
  globalBox1225 globalEscape0598

theorem globalCoverNode02442 : (⟨(-81 / 64), (-161 / 128), (5 / 32), (21 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-323 / 256) globalCoverNode02440 globalCoverNode02441

theorem globalCoverNode02443 : (⟨(-81 / 64), (-161 / 128), (21 / 128), (11 / 64)⟩ : Rectangle).Covered :=
  globalBox1226 globalRepelling0590

theorem globalCoverNode02444 : (⟨(-81 / 64), (-161 / 128), (5 / 32), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (21 / 128) globalCoverNode02442 globalCoverNode02443

theorem globalCoverNode02445 : (⟨(-161 / 128), (-321 / 256), (5 / 32), (21 / 128)⟩ : Rectangle).Covered :=
  globalBox1227 globalEscape0599

theorem globalCoverNode02446 : (⟨(-321 / 256), (-5 / 4), (5 / 32), (41 / 256)⟩ : Rectangle).Covered :=
  globalBox1228 globalEscape0600

theorem globalCoverNode02447 : (⟨(-321 / 256), (-5 / 4), (41 / 256), (21 / 128)⟩ : Rectangle).Covered :=
  globalBox1229 globalEscape0601

theorem globalCoverNode02448 : (⟨(-321 / 256), (-5 / 4), (5 / 32), (21 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (41 / 256) globalCoverNode02446 globalCoverNode02447

theorem globalCoverNode02449 : (⟨(-161 / 128), (-5 / 4), (5 / 32), (21 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-321 / 256) globalCoverNode02445 globalCoverNode02448

theorem globalCoverNode02450 : (⟨(-161 / 128), (-5 / 4), (21 / 128), (11 / 64)⟩ : Rectangle).Covered :=
  globalBox1230 globalRepelling0591

theorem globalCoverNode02451 : (⟨(-161 / 128), (-5 / 4), (5 / 32), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (21 / 128) globalCoverNode02449 globalCoverNode02450

theorem globalCoverNode02452 : (⟨(-81 / 64), (-5 / 4), (5 / 32), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-161 / 128) globalCoverNode02444 globalCoverNode02451

theorem globalCoverNode02453 : (⟨(-81 / 64), (-5 / 4), (11 / 64), (3 / 16)⟩ : Rectangle).Covered :=
  globalBox1231 globalRepelling0592

theorem globalCoverNode02454 : (⟨(-81 / 64), (-5 / 4), (5 / 32), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (11 / 64) globalCoverNode02452 globalCoverNode02453

theorem globalCoverNode02455 : (⟨(-41 / 32), (-5 / 4), (5 / 32), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-81 / 64) globalCoverNode02439 globalCoverNode02454

theorem globalCoverNode02456 : (⟨(-41 / 32), (-5 / 4), (1 / 8), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (5 / 32) globalCoverNode02430 globalCoverNode02455

theorem globalCoverNode02457 : (⟨(-21 / 16), (-5 / 4), (1 / 8), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-41 / 32) globalCoverNode02407 globalCoverNode02456

theorem globalCoverNode02458 : (⟨(-21 / 16), (-83 / 64), (3 / 16), (13 / 64)⟩ : Rectangle).Covered :=
  globalBox1232 globalRepelling0593

theorem globalCoverNode02459 : (⟨(-21 / 16), (-83 / 64), (13 / 64), (7 / 32)⟩ : Rectangle).Covered :=
  globalBox1233 globalEscape0602

theorem globalCoverNode02460 : (⟨(-21 / 16), (-83 / 64), (3 / 16), (7 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (13 / 64) globalCoverNode02458 globalCoverNode02459

theorem globalCoverNode02461 : (⟨(-83 / 64), (-41 / 32), (3 / 16), (13 / 64)⟩ : Rectangle).Covered :=
  globalBox1234 globalRepelling0594

theorem globalCoverNode02462 : (⟨(-83 / 64), (-41 / 32), (13 / 64), (7 / 32)⟩ : Rectangle).Covered :=
  globalBox1235 globalRepelling0595

theorem globalCoverNode02463 : (⟨(-83 / 64), (-41 / 32), (3 / 16), (7 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (13 / 64) globalCoverNode02461 globalCoverNode02462

theorem globalCoverNode02464 : (⟨(-21 / 16), (-41 / 32), (3 / 16), (7 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-83 / 64) globalCoverNode02460 globalCoverNode02463

theorem globalCoverNode02465 : (⟨(-21 / 16), (-41 / 32), (7 / 32), (1 / 4)⟩ : Rectangle).Covered :=
  globalBox1236 globalRepelling0596

theorem globalCoverNode02466 : (⟨(-21 / 16), (-41 / 32), (3 / 16), (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7 / 32) globalCoverNode02464 globalCoverNode02465

theorem globalCoverNode02467 : (⟨(-41 / 32), (-5 / 4), (3 / 16), (7 / 32)⟩ : Rectangle).Covered :=
  globalBox1237 globalRepelling0597

theorem globalCoverNode02468 : (⟨(-41 / 32), (-5 / 4), (7 / 32), (1 / 4)⟩ : Rectangle).Covered :=
  globalBox1238 globalRepelling0598

theorem globalCoverNode02469 : (⟨(-41 / 32), (-5 / 4), (3 / 16), (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7 / 32) globalCoverNode02467 globalCoverNode02468

theorem globalCoverNode02470 : (⟨(-21 / 16), (-5 / 4), (3 / 16), (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-41 / 32) globalCoverNode02466 globalCoverNode02469

theorem globalCoverNode02471 : (⟨(-21 / 16), (-5 / 4), (1 / 8), (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 16) globalCoverNode02457 globalCoverNode02470

theorem globalCoverNode02472 : (⟨(-11 / 8), (-5 / 4), (1 / 8), (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-21 / 16) globalCoverNode02364 globalCoverNode02471

theorem globalCoverNode02473 : (⟨(-11 / 8), (-5 / 4), 0, (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 8) globalCoverNode02303 globalCoverNode02472

theorem globalCoverNode02474 : (⟨(-3 / 2), (-5 / 4), 0, (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-11 / 8) globalCoverNode02284 globalCoverNode02473

theorem globalCoverNode02475 : (⟨(-3 / 2), (-23 / 16), (1 / 4), (5 / 16)⟩ : Rectangle).Covered :=
  globalBox1239 globalEscape0603

theorem globalCoverNode02476 : (⟨(-3 / 2), (-23 / 16), (5 / 16), (3 / 8)⟩ : Rectangle).Covered :=
  globalBox1240 globalEscape0604

theorem globalCoverNode02477 : (⟨(-3 / 2), (-23 / 16), (1 / 4), (3 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (5 / 16) globalCoverNode02475 globalCoverNode02476

theorem globalCoverNode02478 : (⟨(-23 / 16), (-11 / 8), (1 / 4), (5 / 16)⟩ : Rectangle).Covered :=
  globalBox1241 globalEscape0605

theorem globalCoverNode02479 : (⟨(-23 / 16), (-11 / 8), (5 / 16), (3 / 8)⟩ : Rectangle).Covered :=
  globalBox1242 globalEscape0606

theorem globalCoverNode02480 : (⟨(-23 / 16), (-11 / 8), (1 / 4), (3 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (5 / 16) globalCoverNode02478 globalCoverNode02479

theorem globalCoverNode02481 : (⟨(-3 / 2), (-11 / 8), (1 / 4), (3 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-23 / 16) globalCoverNode02477 globalCoverNode02480

theorem globalCoverNode02482 : (⟨(-3 / 2), (-11 / 8), (3 / 8), (1 / 2)⟩ : Rectangle).Covered :=
  globalBox1243 globalEscape0607

theorem globalCoverNode02483 : (⟨(-3 / 2), (-11 / 8), (1 / 4), (1 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 8) globalCoverNode02481 globalCoverNode02482

theorem globalCoverNode02484 : (⟨(-11 / 8), (-43 / 32), (1 / 4), (5 / 16)⟩ : Rectangle).Covered :=
  globalBox1244 globalEscape0608

theorem globalCoverNode02485 : (⟨(-43 / 32), (-21 / 16), (1 / 4), (5 / 16)⟩ : Rectangle).Covered :=
  globalBox1245 globalEscape0609

theorem globalCoverNode02486 : (⟨(-11 / 8), (-21 / 16), (1 / 4), (5 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-43 / 32) globalCoverNode02484 globalCoverNode02485

theorem globalCoverNode02487 : (⟨(-11 / 8), (-21 / 16), (5 / 16), (3 / 8)⟩ : Rectangle).Covered :=
  globalBox1246 globalEscape0610

theorem globalCoverNode02488 : (⟨(-11 / 8), (-21 / 16), (1 / 4), (3 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (5 / 16) globalCoverNode02486 globalCoverNode02487

theorem globalCoverNode02489 : (⟨(-21 / 16), (-5 / 4), (1 / 4), (5 / 16)⟩ : Rectangle).Covered :=
  globalBox1247 globalRepelling0599

theorem globalCoverNode02490 : (⟨(-21 / 16), (-5 / 4), (5 / 16), (3 / 8)⟩ : Rectangle).Covered :=
  globalBox1248 globalEscape0611

theorem globalCoverNode02491 : (⟨(-21 / 16), (-5 / 4), (1 / 4), (3 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (5 / 16) globalCoverNode02489 globalCoverNode02490

theorem globalCoverNode02492 : (⟨(-11 / 8), (-5 / 4), (1 / 4), (3 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-21 / 16) globalCoverNode02488 globalCoverNode02491

theorem globalCoverNode02493 : (⟨(-11 / 8), (-5 / 4), (3 / 8), (1 / 2)⟩ : Rectangle).Covered :=
  globalBox1249 globalEscape0612

theorem globalCoverNode02494 : (⟨(-11 / 8), (-5 / 4), (1 / 4), (1 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 8) globalCoverNode02492 globalCoverNode02493

theorem globalCoverNode02495 : (⟨(-3 / 2), (-5 / 4), (1 / 4), (1 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-11 / 8) globalCoverNode02483 globalCoverNode02494

theorem globalCoverNode02496 : (⟨(-3 / 2), (-5 / 4), 0, (1 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 4) globalCoverNode02474 globalCoverNode02495

theorem globalCoverNode02497 : (⟨(-5 / 4), (-19 / 16), 0, (1 / 16)⟩ : Rectangle).Covered :=
  globalBox1250 globalRepelling0600

theorem globalCoverNode02498 : (⟨(-5 / 4), (-39 / 32), (1 / 16), (3 / 32)⟩ : Rectangle).Covered :=
  globalBox1251 globalRepelling0601

theorem globalCoverNode02499 : (⟨(-5 / 4), (-39 / 32), (3 / 32), (1 / 8)⟩ : Rectangle).Covered :=
  globalBox1252 globalRepelling0602

theorem globalCoverNode02500 : (⟨(-5 / 4), (-39 / 32), (1 / 16), (1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 32) globalCoverNode02498 globalCoverNode02499

theorem globalCoverNode02501 : (⟨(-39 / 32), (-19 / 16), (1 / 16), (3 / 32)⟩ : Rectangle).Covered :=
  globalBox1253 globalRepelling0603

theorem globalCoverNode02502 : (⟨(-39 / 32), (-19 / 16), (3 / 32), (1 / 8)⟩ : Rectangle).Covered :=
  globalBox1254 globalRepelling0604

theorem globalCoverNode02503 : (⟨(-39 / 32), (-19 / 16), (1 / 16), (1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 32) globalCoverNode02501 globalCoverNode02502

theorem globalCoverNode02504 : (⟨(-5 / 4), (-19 / 16), (1 / 16), (1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-39 / 32) globalCoverNode02500 globalCoverNode02503

theorem globalCoverNode02505 : (⟨(-5 / 4), (-19 / 16), 0, (1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 16) globalCoverNode02497 globalCoverNode02504

theorem globalCoverNode02506 : (⟨(-19 / 16), (-9 / 8), 0, (1 / 16)⟩ : Rectangle).Covered :=
  globalBox1255 globalRepelling0605

theorem globalCoverNode02507 : (⟨(-19 / 16), (-37 / 32), (1 / 16), (3 / 32)⟩ : Rectangle).Covered :=
  globalBox1256 globalRepelling0606

theorem globalCoverNode02508 : (⟨(-19 / 16), (-37 / 32), (3 / 32), (1 / 8)⟩ : Rectangle).Covered :=
  globalBox1257 globalRepelling0607

theorem globalCoverNode02509 : (⟨(-19 / 16), (-37 / 32), (1 / 16), (1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 32) globalCoverNode02507 globalCoverNode02508

theorem globalCoverNode02510 : (⟨(-37 / 32), (-9 / 8), (1 / 16), (3 / 32)⟩ : Rectangle).Covered :=
  globalBox1258 globalRepelling0608

theorem globalCoverNode02511 : (⟨(-37 / 32), (-9 / 8), (3 / 32), (1 / 8)⟩ : Rectangle).Covered :=
  globalBox1259 globalRepelling0609

theorem globalCoverNode02512 : (⟨(-37 / 32), (-9 / 8), (1 / 16), (1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 32) globalCoverNode02510 globalCoverNode02511

theorem globalCoverNode02513 : (⟨(-19 / 16), (-9 / 8), (1 / 16), (1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-37 / 32) globalCoverNode02509 globalCoverNode02512

theorem globalCoverNode02514 : (⟨(-19 / 16), (-9 / 8), 0, (1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 16) globalCoverNode02506 globalCoverNode02513

theorem globalCoverNode02515 : (⟨(-5 / 4), (-9 / 8), 0, (1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-19 / 16) globalCoverNode02505 globalCoverNode02514

theorem globalCoverNode02516 : (⟨(-5 / 4), (-79 / 64), (1 / 8), (9 / 64)⟩ : Rectangle).Covered :=
  globalBox1260 globalRepelling0610

theorem globalCoverNode02517 : (⟨(-5 / 4), (-159 / 128), (9 / 64), (19 / 128)⟩ : Rectangle).Covered :=
  globalBox1261 globalRepelling0611

theorem globalCoverNode02518 : (⟨(-5 / 4), (-319 / 256), (19 / 128), (5 / 32)⟩ : Rectangle).Covered :=
  globalBox1262 globalEscape0613

theorem globalCoverNode02519 : (⟨(-319 / 256), (-159 / 128), (19 / 128), (5 / 32)⟩ : Rectangle).Covered :=
  globalBox1263 globalEscape0614

theorem globalCoverNode02520 : (⟨(-5 / 4), (-159 / 128), (19 / 128), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-319 / 256) globalCoverNode02518 globalCoverNode02519

theorem globalCoverNode02521 : (⟨(-5 / 4), (-159 / 128), (9 / 64), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (19 / 128) globalCoverNode02517 globalCoverNode02520

theorem globalCoverNode02522 : (⟨(-159 / 128), (-79 / 64), (9 / 64), (19 / 128)⟩ : Rectangle).Covered :=
  globalBox1264 globalRepelling0612

theorem globalCoverNode02523 : (⟨(-159 / 128), (-317 / 256), (19 / 128), (5 / 32)⟩ : Rectangle).Covered :=
  globalBox1265 globalEscape0615

theorem globalCoverNode02524 : (⟨(-317 / 256), (-79 / 64), (19 / 128), (39 / 256)⟩ : Rectangle).Covered :=
  globalBox1266 globalEscape0616

theorem globalCoverNode02525 : (⟨(-317 / 256), (-79 / 64), (39 / 256), (5 / 32)⟩ : Rectangle).Covered :=
  globalBox1267 globalEscape0617

theorem globalCoverNode02526 : (⟨(-317 / 256), (-79 / 64), (19 / 128), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (39 / 256) globalCoverNode02524 globalCoverNode02525

theorem globalCoverNode02527 : (⟨(-159 / 128), (-79 / 64), (19 / 128), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-317 / 256) globalCoverNode02523 globalCoverNode02526

theorem globalCoverNode02528 : (⟨(-159 / 128), (-79 / 64), (9 / 64), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (19 / 128) globalCoverNode02522 globalCoverNode02527

theorem globalCoverNode02529 : (⟨(-5 / 4), (-79 / 64), (9 / 64), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-159 / 128) globalCoverNode02521 globalCoverNode02528

theorem globalCoverNode02530 : (⟨(-5 / 4), (-79 / 64), (1 / 8), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (9 / 64) globalCoverNode02516 globalCoverNode02529

theorem globalCoverNode02531 : (⟨(-79 / 64), (-39 / 32), (1 / 8), (9 / 64)⟩ : Rectangle).Covered :=
  globalBox1268 globalRepelling0613

theorem globalCoverNode02532 : (⟨(-79 / 64), (-157 / 128), (9 / 64), (19 / 128)⟩ : Rectangle).Covered :=
  globalBox1269 globalRepelling0614

theorem globalCoverNode02533 : (⟨(-79 / 64), (-315 / 256), (19 / 128), (39 / 256)⟩ : Rectangle).Covered :=
  globalBox1270 globalEscape0618

theorem globalCoverNode02534 : (⟨(-79 / 64), (-315 / 256), (39 / 256), (5 / 32)⟩ : Rectangle).Covered :=
  globalBox1271 globalEscape0619

theorem globalCoverNode02535 : (⟨(-79 / 64), (-315 / 256), (19 / 128), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (39 / 256) globalCoverNode02533 globalCoverNode02534

theorem globalCoverNode02536 : (⟨(-315 / 256), (-157 / 128), (19 / 128), (39 / 256)⟩ : Rectangle).Covered :=
  globalBox1272 globalEscape0620

theorem globalCoverNode02537 : (⟨(-315 / 256), (-157 / 128), (39 / 256), (5 / 32)⟩ : Rectangle).Covered :=
  globalBox1273 globalEscape0621

theorem globalCoverNode02538 : (⟨(-315 / 256), (-157 / 128), (19 / 128), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (39 / 256) globalCoverNode02536 globalCoverNode02537

theorem globalCoverNode02539 : (⟨(-79 / 64), (-157 / 128), (19 / 128), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-315 / 256) globalCoverNode02535 globalCoverNode02538

theorem globalCoverNode02540 : (⟨(-79 / 64), (-157 / 128), (9 / 64), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (19 / 128) globalCoverNode02532 globalCoverNode02539

theorem globalCoverNode02541 : (⟨(-157 / 128), (-39 / 32), (9 / 64), (19 / 128)⟩ : Rectangle).Covered :=
  globalBox1274 globalRepelling0615

theorem globalCoverNode02542 : (⟨(-157 / 128), (-313 / 256), (19 / 128), (39 / 256)⟩ : Rectangle).Covered :=
  globalBox1275 globalEscape0622

theorem globalCoverNode02543 : (⟨(-157 / 128), (-313 / 256), (39 / 256), (5 / 32)⟩ : Rectangle).Covered :=
  globalBox1276 globalEscape0623

theorem globalCoverNode02544 : (⟨(-157 / 128), (-313 / 256), (19 / 128), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (39 / 256) globalCoverNode02542 globalCoverNode02543

theorem globalCoverNode02545 : (⟨(-313 / 256), (-39 / 32), (19 / 128), (39 / 256)⟩ : Rectangle).Covered :=
  globalBox1277 globalEscape0624

theorem globalCoverNode02546 : (⟨(-313 / 256), (-39 / 32), (39 / 256), (5 / 32)⟩ : Rectangle).Covered :=
  globalBox1278 globalEscape0625

theorem globalCoverNode02547 : (⟨(-313 / 256), (-39 / 32), (19 / 128), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (39 / 256) globalCoverNode02545 globalCoverNode02546

theorem globalCoverNode02548 : (⟨(-157 / 128), (-39 / 32), (19 / 128), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-313 / 256) globalCoverNode02544 globalCoverNode02547

theorem globalCoverNode02549 : (⟨(-157 / 128), (-39 / 32), (9 / 64), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (19 / 128) globalCoverNode02541 globalCoverNode02548

theorem globalCoverNode02550 : (⟨(-79 / 64), (-39 / 32), (9 / 64), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-157 / 128) globalCoverNode02540 globalCoverNode02549

theorem globalCoverNode02551 : (⟨(-79 / 64), (-39 / 32), (1 / 8), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (9 / 64) globalCoverNode02531 globalCoverNode02550

theorem globalCoverNode02552 : (⟨(-5 / 4), (-39 / 32), (1 / 8), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-79 / 64) globalCoverNode02530 globalCoverNode02551

theorem globalCoverNode02553 : (⟨(-5 / 4), (-319 / 256), (5 / 32), (41 / 256)⟩ : Rectangle).Covered :=
  globalBox1279 globalEscape0626

theorem globalCoverNode02554 : (⟨(-5 / 4), (-319 / 256), (41 / 256), (21 / 128)⟩ : Rectangle).Covered :=
  globalBox1280 globalEscape0627

theorem globalCoverNode02555 : (⟨(-5 / 4), (-319 / 256), (5 / 32), (21 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (41 / 256) globalCoverNode02553 globalCoverNode02554

theorem globalCoverNode02556 : (⟨(-319 / 256), (-159 / 128), (5 / 32), (41 / 256)⟩ : Rectangle).Covered :=
  globalBox1281 globalEscape0628

theorem globalCoverNode02557 : (⟨(-319 / 256), (-159 / 128), (41 / 256), (21 / 128)⟩ : Rectangle).Covered :=
  globalBox1282 globalEscape0629

theorem globalCoverNode02558 : (⟨(-319 / 256), (-159 / 128), (5 / 32), (21 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (41 / 256) globalCoverNode02556 globalCoverNode02557

theorem globalCoverNode02559 : (⟨(-5 / 4), (-159 / 128), (5 / 32), (21 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-319 / 256) globalCoverNode02555 globalCoverNode02558

end Submission.Obl.characteristic_ray_cover_second_quadrant.GlobalParameterCover
