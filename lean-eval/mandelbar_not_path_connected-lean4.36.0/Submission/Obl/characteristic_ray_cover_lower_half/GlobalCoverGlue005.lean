import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalBoxBatch005
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalBoxBatch006
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalCoverGlue000
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalCoverGlue001
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalCoverGlue002
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalCoverGlue004
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalEscapeBatch002
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalRepellingBatch0040
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalRepellingBatch0041
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalRepellingBatch0042
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalRepellingBatch0043
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalRepellingBatch0044
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalRepellingBatch0045
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalRepellingBatch0046
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalRepellingBatch0047
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalRepellingBatch0048
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalRepellingBatch0049
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalRepellingBatch0050

open Submission.Obl.attachment_periodic_access_height

namespace Submission.Obl.characteristic_ray_cover_lower_half.GlobalParameterCover

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalCoverNode01280 : (⟨(-3311 / 2048), (-1655 / 1024), (-5 / 256), (-39 / 2048)⟩ : Rectangle).Covered :=
  globalBox0646 globalEscape0294

theorem globalCoverNode01281 : (⟨(-3311 / 2048), (-1655 / 1024), (-39 / 2048), (-19 / 1024)⟩ : Rectangle).Covered :=
  globalBox0647 globalRepelling0326

theorem globalCoverNode01282 : (⟨(-3311 / 2048), (-1655 / 1024), (-5 / 256), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-39 / 2048) globalCoverNode01280 globalCoverNode01281

theorem globalCoverNode01283 : (⟨(-207 / 128), (-1655 / 1024), (-5 / 256), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-3311 / 2048) globalCoverNode01279 globalCoverNode01282

theorem globalCoverNode01284 : (⟨(-207 / 128), (-1655 / 1024), (-19 / 1024), (-9 / 512)⟩ : Rectangle).Covered :=
  globalBox0648 globalRepelling0327

theorem globalCoverNode01285 : (⟨(-207 / 128), (-1655 / 1024), (-5 / 256), (-9 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-19 / 1024) globalCoverNode01283 globalCoverNode01284

theorem globalCoverNode01286 : (⟨(-1655 / 1024), (-827 / 512), (-5 / 256), (-19 / 1024)⟩ : Rectangle).Covered :=
  globalBox0649 globalRepelling0328

theorem globalCoverNode01287 : (⟨(-1655 / 1024), (-827 / 512), (-19 / 1024), (-9 / 512)⟩ : Rectangle).Covered :=
  globalBox0650 globalRepelling0329

theorem globalCoverNode01288 : (⟨(-1655 / 1024), (-827 / 512), (-5 / 256), (-9 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-19 / 1024) globalCoverNode01286 globalCoverNode01287

theorem globalCoverNode01289 : (⟨(-207 / 128), (-827 / 512), (-5 / 256), (-9 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1655 / 1024) globalCoverNode01285 globalCoverNode01288

theorem globalCoverNode01290 : (⟨(-207 / 128), (-827 / 512), (-9 / 512), (-1 / 64)⟩ : Rectangle).Covered :=
  globalBox0651 globalRepelling0330

theorem globalCoverNode01291 : (⟨(-207 / 128), (-827 / 512), (-5 / 256), (-1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-9 / 512) globalCoverNode01289 globalCoverNode01290

theorem globalCoverNode01292 : (⟨(-827 / 512), (-1653 / 1024), (-5 / 256), (-19 / 1024)⟩ : Rectangle).Covered :=
  globalBox0652 globalRepelling0331

theorem globalCoverNode01293 : (⟨(-827 / 512), (-1653 / 1024), (-19 / 1024), (-9 / 512)⟩ : Rectangle).Covered :=
  globalBox0653 globalRepelling0332

theorem globalCoverNode01294 : (⟨(-827 / 512), (-1653 / 1024), (-5 / 256), (-9 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-19 / 1024) globalCoverNode01292 globalCoverNode01293

theorem globalCoverNode01295 : (⟨(-1653 / 1024), (-413 / 256), (-5 / 256), (-19 / 1024)⟩ : Rectangle).Covered :=
  globalBox0654 globalRepelling0333

theorem globalCoverNode01296 : (⟨(-1653 / 1024), (-413 / 256), (-19 / 1024), (-9 / 512)⟩ : Rectangle).Covered :=
  globalBox0655 globalRepelling0334

theorem globalCoverNode01297 : (⟨(-1653 / 1024), (-413 / 256), (-5 / 256), (-9 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-19 / 1024) globalCoverNode01295 globalCoverNode01296

theorem globalCoverNode01298 : (⟨(-827 / 512), (-413 / 256), (-5 / 256), (-9 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1653 / 1024) globalCoverNode01294 globalCoverNode01297

theorem globalCoverNode01299 : (⟨(-827 / 512), (-413 / 256), (-9 / 512), (-1 / 64)⟩ : Rectangle).Covered :=
  globalBox0656 globalRepelling0335

theorem globalCoverNode01300 : (⟨(-827 / 512), (-413 / 256), (-5 / 256), (-1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-9 / 512) globalCoverNode01298 globalCoverNode01299

theorem globalCoverNode01301 : (⟨(-207 / 128), (-413 / 256), (-5 / 256), (-1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-827 / 512) globalCoverNode01291 globalCoverNode01300

theorem globalCoverNode01302 : (⟨(-207 / 128), (-413 / 256), (-3 / 128), (-1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-5 / 256) globalCoverNode01276 globalCoverNode01301

theorem globalCoverNode01303 : (⟨(-413 / 256), (-1651 / 1024), (-3 / 128), (-23 / 1024)⟩ : Rectangle).Covered :=
  globalBox0657 globalEscape0295

theorem globalCoverNode01304 : (⟨(-413 / 256), (-1651 / 1024), (-23 / 1024), (-11 / 512)⟩ : Rectangle).Covered :=
  globalBox0658 globalEscape0296

theorem globalCoverNode01305 : (⟨(-413 / 256), (-1651 / 1024), (-3 / 128), (-11 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-23 / 1024) globalCoverNode01303 globalCoverNode01304

theorem globalCoverNode01306 : (⟨(-1651 / 1024), (-825 / 512), (-3 / 128), (-23 / 1024)⟩ : Rectangle).Covered :=
  globalBox0659 globalEscape0297

theorem globalCoverNode01307 : (⟨(-1651 / 1024), (-825 / 512), (-23 / 1024), (-11 / 512)⟩ : Rectangle).Covered :=
  globalBox0660 globalEscape0298

theorem globalCoverNode01308 : (⟨(-1651 / 1024), (-825 / 512), (-3 / 128), (-11 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-23 / 1024) globalCoverNode01306 globalCoverNode01307

theorem globalCoverNode01309 : (⟨(-413 / 256), (-825 / 512), (-3 / 128), (-11 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1651 / 1024) globalCoverNode01305 globalCoverNode01308

theorem globalCoverNode01310 : (⟨(-413 / 256), (-1651 / 1024), (-11 / 512), (-21 / 1024)⟩ : Rectangle).Covered :=
  globalBox0661 globalEscape0299

theorem globalCoverNode01311 : (⟨(-413 / 256), (-1651 / 1024), (-21 / 1024), (-5 / 256)⟩ : Rectangle).Covered :=
  globalBox0662 globalEscape0300

theorem globalCoverNode01312 : (⟨(-413 / 256), (-1651 / 1024), (-11 / 512), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-21 / 1024) globalCoverNode01310 globalCoverNode01311

theorem globalCoverNode01313 : (⟨(-1651 / 1024), (-825 / 512), (-11 / 512), (-21 / 1024)⟩ : Rectangle).Covered :=
  globalBox0663 globalEscape0301

theorem globalCoverNode01314 : (⟨(-1651 / 1024), (-825 / 512), (-21 / 1024), (-5 / 256)⟩ : Rectangle).Covered :=
  globalBox0664 globalEscape0302

theorem globalCoverNode01315 : (⟨(-1651 / 1024), (-825 / 512), (-11 / 512), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-21 / 1024) globalCoverNode01313 globalCoverNode01314

theorem globalCoverNode01316 : (⟨(-413 / 256), (-825 / 512), (-11 / 512), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1651 / 1024) globalCoverNode01312 globalCoverNode01315

theorem globalCoverNode01317 : (⟨(-413 / 256), (-825 / 512), (-3 / 128), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-11 / 512) globalCoverNode01309 globalCoverNode01316

theorem globalCoverNode01318 : (⟨(-825 / 512), (-1649 / 1024), (-3 / 128), (-11 / 512)⟩ : Rectangle).Covered :=
  globalBox0665 globalEscape0303

theorem globalCoverNode01319 : (⟨(-1649 / 1024), (-103 / 64), (-3 / 128), (-11 / 512)⟩ : Rectangle).Covered :=
  globalBox0666 globalEscape0304

theorem globalCoverNode01320 : (⟨(-825 / 512), (-103 / 64), (-3 / 128), (-11 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1649 / 1024) globalCoverNode01318 globalCoverNode01319

theorem globalCoverNode01321 : (⟨(-825 / 512), (-103 / 64), (-11 / 512), (-5 / 256)⟩ : Rectangle).Covered :=
  globalBox0667 globalRepelling0336

theorem globalCoverNode01322 : (⟨(-825 / 512), (-103 / 64), (-3 / 128), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-11 / 512) globalCoverNode01320 globalCoverNode01321

theorem globalCoverNode01323 : (⟨(-413 / 256), (-103 / 64), (-3 / 128), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-825 / 512) globalCoverNode01317 globalCoverNode01322

theorem globalCoverNode01324 : (⟨(-413 / 256), (-825 / 512), (-5 / 256), (-9 / 512)⟩ : Rectangle).Covered :=
  globalBox0668 globalRepelling0337

theorem globalCoverNode01325 : (⟨(-413 / 256), (-825 / 512), (-9 / 512), (-1 / 64)⟩ : Rectangle).Covered :=
  globalBox0669 globalRepelling0338

theorem globalCoverNode01326 : (⟨(-413 / 256), (-825 / 512), (-5 / 256), (-1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-9 / 512) globalCoverNode01324 globalCoverNode01325

theorem globalCoverNode01327 : (⟨(-825 / 512), (-103 / 64), (-5 / 256), (-9 / 512)⟩ : Rectangle).Covered :=
  globalBox0670 globalRepelling0339

theorem globalCoverNode01328 : (⟨(-825 / 512), (-103 / 64), (-9 / 512), (-1 / 64)⟩ : Rectangle).Covered :=
  globalBox0671 globalRepelling0340

theorem globalCoverNode01329 : (⟨(-825 / 512), (-103 / 64), (-5 / 256), (-1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-9 / 512) globalCoverNode01327 globalCoverNode01328

theorem globalCoverNode01330 : (⟨(-413 / 256), (-103 / 64), (-5 / 256), (-1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-825 / 512) globalCoverNode01326 globalCoverNode01329

theorem globalCoverNode01331 : (⟨(-413 / 256), (-103 / 64), (-3 / 128), (-1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-5 / 256) globalCoverNode01323 globalCoverNode01330

theorem globalCoverNode01332 : (⟨(-207 / 128), (-103 / 64), (-3 / 128), (-1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-413 / 256) globalCoverNode01302 globalCoverNode01331

theorem globalCoverNode01333 : (⟨(-207 / 128), (-103 / 64), (-1 / 32), (-1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-3 / 128) globalCoverNode01203 globalCoverNode01332

theorem globalCoverNode01334 : (⟨(-13 / 8), (-103 / 64), (-1 / 32), (-1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-207 / 128) globalCoverNode01156 globalCoverNode01333

theorem globalCoverNode01335 : (⟨(-13 / 8), (-831 / 512), (-1 / 64), (-7 / 512)⟩ : Rectangle).Covered :=
  globalBox0672 globalRepelling0341

theorem globalCoverNode01336 : (⟨(-13 / 8), (-831 / 512), (-7 / 512), (-3 / 256)⟩ : Rectangle).Covered :=
  globalBox0673 globalRepelling0342

theorem globalCoverNode01337 : (⟨(-13 / 8), (-831 / 512), (-1 / 64), (-3 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-7 / 512) globalCoverNode01335 globalCoverNode01336

theorem globalCoverNode01338 : (⟨(-831 / 512), (-415 / 256), (-1 / 64), (-7 / 512)⟩ : Rectangle).Covered :=
  globalBox0674 globalRepelling0343

theorem globalCoverNode01339 : (⟨(-831 / 512), (-415 / 256), (-7 / 512), (-3 / 256)⟩ : Rectangle).Covered :=
  globalBox0675 globalRepelling0344

theorem globalCoverNode01340 : (⟨(-831 / 512), (-415 / 256), (-1 / 64), (-3 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-7 / 512) globalCoverNode01338 globalCoverNode01339

theorem globalCoverNode01341 : (⟨(-13 / 8), (-415 / 256), (-1 / 64), (-3 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-831 / 512) globalCoverNode01337 globalCoverNode01340

theorem globalCoverNode01342 : (⟨(-13 / 8), (-415 / 256), (-3 / 256), (-1 / 128)⟩ : Rectangle).Covered :=
  globalBox0676 globalRepelling0345

theorem globalCoverNode01343 : (⟨(-13 / 8), (-415 / 256), (-1 / 64), (-1 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-3 / 256) globalCoverNode01341 globalCoverNode01342

theorem globalCoverNode01344 : (⟨(-415 / 256), (-207 / 128), (-1 / 64), (-3 / 256)⟩ : Rectangle).Covered :=
  globalBox0677 globalRepelling0346

theorem globalCoverNode01345 : (⟨(-415 / 256), (-207 / 128), (-3 / 256), (-1 / 128)⟩ : Rectangle).Covered :=
  globalBox0678 globalRepelling0347

theorem globalCoverNode01346 : (⟨(-415 / 256), (-207 / 128), (-1 / 64), (-1 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-3 / 256) globalCoverNode01344 globalCoverNode01345

theorem globalCoverNode01347 : (⟨(-13 / 8), (-207 / 128), (-1 / 64), (-1 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-415 / 256) globalCoverNode01343 globalCoverNode01346

theorem globalCoverNode01348 : (⟨(-13 / 8), (-207 / 128), (-1 / 128), 0⟩ : Rectangle).Covered :=
  globalBox0679 globalRepelling0348

theorem globalCoverNode01349 : (⟨(-13 / 8), (-207 / 128), (-1 / 64), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 128) globalCoverNode01347 globalCoverNode01348

theorem globalCoverNode01350 : (⟨(-207 / 128), (-413 / 256), (-1 / 64), (-3 / 256)⟩ : Rectangle).Covered :=
  globalBox0680 globalRepelling0349

theorem globalCoverNode01351 : (⟨(-207 / 128), (-413 / 256), (-3 / 256), (-1 / 128)⟩ : Rectangle).Covered :=
  globalBox0681 globalRepelling0350

theorem globalCoverNode01352 : (⟨(-207 / 128), (-413 / 256), (-1 / 64), (-1 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-3 / 256) globalCoverNode01350 globalCoverNode01351

theorem globalCoverNode01353 : (⟨(-413 / 256), (-103 / 64), (-1 / 64), (-3 / 256)⟩ : Rectangle).Covered :=
  globalBox0682 globalRepelling0351

theorem globalCoverNode01354 : (⟨(-413 / 256), (-103 / 64), (-3 / 256), (-1 / 128)⟩ : Rectangle).Covered :=
  globalBox0683 globalRepelling0352

theorem globalCoverNode01355 : (⟨(-413 / 256), (-103 / 64), (-1 / 64), (-1 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-3 / 256) globalCoverNode01353 globalCoverNode01354

theorem globalCoverNode01356 : (⟨(-207 / 128), (-103 / 64), (-1 / 64), (-1 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-413 / 256) globalCoverNode01352 globalCoverNode01355

theorem globalCoverNode01357 : (⟨(-207 / 128), (-103 / 64), (-1 / 128), 0⟩ : Rectangle).Covered :=
  globalBox0684 globalRepelling0353

theorem globalCoverNode01358 : (⟨(-207 / 128), (-103 / 64), (-1 / 64), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 128) globalCoverNode01356 globalCoverNode01357

theorem globalCoverNode01359 : (⟨(-13 / 8), (-103 / 64), (-1 / 64), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-207 / 128) globalCoverNode01349 globalCoverNode01358

theorem globalCoverNode01360 : (⟨(-13 / 8), (-103 / 64), (-1 / 32), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 64) globalCoverNode01334 globalCoverNode01359

theorem globalCoverNode01361 : (⟨(-103 / 64), (-823 / 512), (-1 / 32), (-15 / 512)⟩ : Rectangle).Covered :=
  globalBox0685 globalEscape0305

theorem globalCoverNode01362 : (⟨(-103 / 64), (-823 / 512), (-15 / 512), (-7 / 256)⟩ : Rectangle).Covered :=
  globalBox0686 globalEscape0306

theorem globalCoverNode01363 : (⟨(-103 / 64), (-823 / 512), (-1 / 32), (-7 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-15 / 512) globalCoverNode01361 globalCoverNode01362

theorem globalCoverNode01364 : (⟨(-823 / 512), (-411 / 256), (-1 / 32), (-15 / 512)⟩ : Rectangle).Covered :=
  globalBox0687 globalEscape0307

theorem globalCoverNode01365 : (⟨(-823 / 512), (-411 / 256), (-15 / 512), (-7 / 256)⟩ : Rectangle).Covered :=
  globalBox0688 globalEscape0308

theorem globalCoverNode01366 : (⟨(-823 / 512), (-411 / 256), (-1 / 32), (-7 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-15 / 512) globalCoverNode01364 globalCoverNode01365

theorem globalCoverNode01367 : (⟨(-103 / 64), (-411 / 256), (-1 / 32), (-7 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-823 / 512) globalCoverNode01363 globalCoverNode01366

theorem globalCoverNode01368 : (⟨(-103 / 64), (-823 / 512), (-7 / 256), (-13 / 512)⟩ : Rectangle).Covered :=
  globalBox0689 globalEscape0309

theorem globalCoverNode01369 : (⟨(-103 / 64), (-823 / 512), (-13 / 512), (-3 / 128)⟩ : Rectangle).Covered :=
  globalBox0690 globalEscape0310

theorem globalCoverNode01370 : (⟨(-103 / 64), (-823 / 512), (-7 / 256), (-3 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-13 / 512) globalCoverNode01368 globalCoverNode01369

theorem globalCoverNode01371 : (⟨(-823 / 512), (-411 / 256), (-7 / 256), (-13 / 512)⟩ : Rectangle).Covered :=
  globalBox0691 globalEscape0311

theorem globalCoverNode01372 : (⟨(-823 / 512), (-411 / 256), (-13 / 512), (-3 / 128)⟩ : Rectangle).Covered :=
  globalBox0692 globalEscape0312

theorem globalCoverNode01373 : (⟨(-823 / 512), (-411 / 256), (-7 / 256), (-3 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-13 / 512) globalCoverNode01371 globalCoverNode01372

theorem globalCoverNode01374 : (⟨(-103 / 64), (-411 / 256), (-7 / 256), (-3 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-823 / 512) globalCoverNode01370 globalCoverNode01373

theorem globalCoverNode01375 : (⟨(-103 / 64), (-411 / 256), (-1 / 32), (-3 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-7 / 256) globalCoverNode01367 globalCoverNode01374

theorem globalCoverNode01376 : (⟨(-411 / 256), (-821 / 512), (-1 / 32), (-15 / 512)⟩ : Rectangle).Covered :=
  globalBox0693 globalEscape0313

theorem globalCoverNode01377 : (⟨(-411 / 256), (-821 / 512), (-15 / 512), (-7 / 256)⟩ : Rectangle).Covered :=
  globalBox0694 globalEscape0314

theorem globalCoverNode01378 : (⟨(-411 / 256), (-821 / 512), (-1 / 32), (-7 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-15 / 512) globalCoverNode01376 globalCoverNode01377

theorem globalCoverNode01379 : (⟨(-821 / 512), (-205 / 128), (-1 / 32), (-15 / 512)⟩ : Rectangle).Covered :=
  globalBox0695 globalEscape0315

theorem globalCoverNode01380 : (⟨(-821 / 512), (-205 / 128), (-15 / 512), (-7 / 256)⟩ : Rectangle).Covered :=
  globalBox0696 globalEscape0316

theorem globalCoverNode01381 : (⟨(-821 / 512), (-205 / 128), (-1 / 32), (-7 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-15 / 512) globalCoverNode01379 globalCoverNode01380

theorem globalCoverNode01382 : (⟨(-411 / 256), (-205 / 128), (-1 / 32), (-7 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-821 / 512) globalCoverNode01378 globalCoverNode01381

theorem globalCoverNode01383 : (⟨(-411 / 256), (-821 / 512), (-7 / 256), (-13 / 512)⟩ : Rectangle).Covered :=
  globalBox0697 globalEscape0317

theorem globalCoverNode01384 : (⟨(-411 / 256), (-821 / 512), (-13 / 512), (-3 / 128)⟩ : Rectangle).Covered :=
  globalBox0698 globalEscape0318

theorem globalCoverNode01385 : (⟨(-411 / 256), (-821 / 512), (-7 / 256), (-3 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-13 / 512) globalCoverNode01383 globalCoverNode01384

theorem globalCoverNode01386 : (⟨(-821 / 512), (-205 / 128), (-7 / 256), (-13 / 512)⟩ : Rectangle).Covered :=
  globalBox0699 globalEscape0319

theorem globalCoverNode01387 : (⟨(-821 / 512), (-205 / 128), (-13 / 512), (-3 / 128)⟩ : Rectangle).Covered :=
  globalBox0700 globalEscape0320

theorem globalCoverNode01388 : (⟨(-821 / 512), (-205 / 128), (-7 / 256), (-3 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-13 / 512) globalCoverNode01386 globalCoverNode01387

theorem globalCoverNode01389 : (⟨(-411 / 256), (-205 / 128), (-7 / 256), (-3 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-821 / 512) globalCoverNode01385 globalCoverNode01388

theorem globalCoverNode01390 : (⟨(-411 / 256), (-205 / 128), (-1 / 32), (-3 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-7 / 256) globalCoverNode01382 globalCoverNode01389

theorem globalCoverNode01391 : (⟨(-103 / 64), (-205 / 128), (-1 / 32), (-3 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-411 / 256) globalCoverNode01375 globalCoverNode01390

theorem globalCoverNode01392 : (⟨(-103 / 64), (-1647 / 1024), (-3 / 128), (-11 / 512)⟩ : Rectangle).Covered :=
  globalBox0701 globalEscape0321

theorem globalCoverNode01393 : (⟨(-1647 / 1024), (-823 / 512), (-3 / 128), (-11 / 512)⟩ : Rectangle).Covered :=
  globalBox0702 globalEscape0322

theorem globalCoverNode01394 : (⟨(-103 / 64), (-823 / 512), (-3 / 128), (-11 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1647 / 1024) globalCoverNode01392 globalCoverNode01393

theorem globalCoverNode01395 : (⟨(-103 / 64), (-823 / 512), (-11 / 512), (-5 / 256)⟩ : Rectangle).Covered :=
  globalBox0703 globalRepelling0354

theorem globalCoverNode01396 : (⟨(-103 / 64), (-823 / 512), (-3 / 128), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-11 / 512) globalCoverNode01394 globalCoverNode01395

theorem globalCoverNode01397 : (⟨(-823 / 512), (-411 / 256), (-3 / 128), (-11 / 512)⟩ : Rectangle).Covered :=
  globalBox0704 globalEscape0323

theorem globalCoverNode01398 : (⟨(-823 / 512), (-411 / 256), (-11 / 512), (-5 / 256)⟩ : Rectangle).Covered :=
  globalBox0705 globalRepelling0355

theorem globalCoverNode01399 : (⟨(-823 / 512), (-411 / 256), (-3 / 128), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-11 / 512) globalCoverNode01397 globalCoverNode01398

theorem globalCoverNode01400 : (⟨(-103 / 64), (-411 / 256), (-3 / 128), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-823 / 512) globalCoverNode01396 globalCoverNode01399

theorem globalCoverNode01401 : (⟨(-103 / 64), (-411 / 256), (-5 / 256), (-1 / 64)⟩ : Rectangle).Covered :=
  globalBox0706 globalRepelling0356

theorem globalCoverNode01402 : (⟨(-103 / 64), (-411 / 256), (-3 / 128), (-1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-5 / 256) globalCoverNode01400 globalCoverNode01401

theorem globalCoverNode01403 : (⟨(-411 / 256), (-205 / 128), (-3 / 128), (-5 / 256)⟩ : Rectangle).Covered :=
  globalBox0707 globalRepelling0357

theorem globalCoverNode01404 : (⟨(-411 / 256), (-205 / 128), (-5 / 256), (-1 / 64)⟩ : Rectangle).Covered :=
  globalBox0708 globalRepelling0358

theorem globalCoverNode01405 : (⟨(-411 / 256), (-205 / 128), (-3 / 128), (-1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-5 / 256) globalCoverNode01403 globalCoverNode01404

theorem globalCoverNode01406 : (⟨(-103 / 64), (-205 / 128), (-3 / 128), (-1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-411 / 256) globalCoverNode01402 globalCoverNode01405

theorem globalCoverNode01407 : (⟨(-103 / 64), (-205 / 128), (-1 / 32), (-1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-3 / 128) globalCoverNode01391 globalCoverNode01406

theorem globalCoverNode01408 : (⟨(-205 / 128), (-819 / 512), (-1 / 32), (-15 / 512)⟩ : Rectangle).Covered :=
  globalBox0709 globalEscape0324

theorem globalCoverNode01409 : (⟨(-205 / 128), (-819 / 512), (-15 / 512), (-7 / 256)⟩ : Rectangle).Covered :=
  globalBox0710 globalEscape0325

theorem globalCoverNode01410 : (⟨(-205 / 128), (-819 / 512), (-1 / 32), (-7 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-15 / 512) globalCoverNode01408 globalCoverNode01409

theorem globalCoverNode01411 : (⟨(-819 / 512), (-409 / 256), (-1 / 32), (-7 / 256)⟩ : Rectangle).Covered :=
  globalBox0711 globalEscape0326

theorem globalCoverNode01412 : (⟨(-205 / 128), (-409 / 256), (-1 / 32), (-7 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-819 / 512) globalCoverNode01410 globalCoverNode01411

theorem globalCoverNode01413 : (⟨(-205 / 128), (-409 / 256), (-7 / 256), (-3 / 128)⟩ : Rectangle).Covered :=
  globalBox0712 globalRepelling0359

theorem globalCoverNode01414 : (⟨(-205 / 128), (-409 / 256), (-1 / 32), (-3 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-7 / 256) globalCoverNode01412 globalCoverNode01413

theorem globalCoverNode01415 : (⟨(-409 / 256), (-51 / 32), (-1 / 32), (-7 / 256)⟩ : Rectangle).Covered :=
  globalBox0713 globalRepelling0360

theorem globalCoverNode01416 : (⟨(-409 / 256), (-51 / 32), (-7 / 256), (-3 / 128)⟩ : Rectangle).Covered :=
  globalBox0714 globalRepelling0361

theorem globalCoverNode01417 : (⟨(-409 / 256), (-51 / 32), (-1 / 32), (-3 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-7 / 256) globalCoverNode01415 globalCoverNode01416

theorem globalCoverNode01418 : (⟨(-205 / 128), (-51 / 32), (-1 / 32), (-3 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-409 / 256) globalCoverNode01414 globalCoverNode01417

theorem globalCoverNode01419 : (⟨(-205 / 128), (-51 / 32), (-3 / 128), (-1 / 64)⟩ : Rectangle).Covered :=
  globalBox0715 globalRepelling0362

theorem globalCoverNode01420 : (⟨(-205 / 128), (-51 / 32), (-1 / 32), (-1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-3 / 128) globalCoverNode01418 globalCoverNode01419

theorem globalCoverNode01421 : (⟨(-103 / 64), (-51 / 32), (-1 / 32), (-1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-205 / 128) globalCoverNode01407 globalCoverNode01420

theorem globalCoverNode01422 : (⟨(-103 / 64), (-205 / 128), (-1 / 64), (-1 / 128)⟩ : Rectangle).Covered :=
  globalBox0716 globalRepelling0363

theorem globalCoverNode01423 : (⟨(-103 / 64), (-205 / 128), (-1 / 128), 0⟩ : Rectangle).Covered :=
  globalBox0717 globalRepelling0364

theorem globalCoverNode01424 : (⟨(-103 / 64), (-205 / 128), (-1 / 64), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 128) globalCoverNode01422 globalCoverNode01423

theorem globalCoverNode01425 : (⟨(-205 / 128), (-51 / 32), (-1 / 64), (-1 / 128)⟩ : Rectangle).Covered :=
  globalBox0718 globalRepelling0365

theorem globalCoverNode01426 : (⟨(-205 / 128), (-51 / 32), (-1 / 128), 0⟩ : Rectangle).Covered :=
  globalBox0719 globalRepelling0366

theorem globalCoverNode01427 : (⟨(-205 / 128), (-51 / 32), (-1 / 64), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 128) globalCoverNode01425 globalCoverNode01426

theorem globalCoverNode01428 : (⟨(-103 / 64), (-51 / 32), (-1 / 64), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-205 / 128) globalCoverNode01424 globalCoverNode01427

theorem globalCoverNode01429 : (⟨(-103 / 64), (-51 / 32), (-1 / 32), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 64) globalCoverNode01421 globalCoverNode01428

theorem globalCoverNode01430 : (⟨(-13 / 8), (-51 / 32), (-1 / 32), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-103 / 64) globalCoverNode01360 globalCoverNode01429

theorem globalCoverNode01431 : (⟨(-13 / 8), (-51 / 32), (-1 / 16), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 32) globalCoverNode00521 globalCoverNode01430

theorem globalCoverNode01432 : (⟨(-51 / 32), (-203 / 128), (-1 / 16), (-7 / 128)⟩ : Rectangle).Covered :=
  globalBox0720 globalEscape0327

theorem globalCoverNode01433 : (⟨(-51 / 32), (-203 / 128), (-7 / 128), (-3 / 64)⟩ : Rectangle).Covered :=
  globalBox0721 globalEscape0328

theorem globalCoverNode01434 : (⟨(-51 / 32), (-203 / 128), (-1 / 16), (-3 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-7 / 128) globalCoverNode01432 globalCoverNode01433

theorem globalCoverNode01435 : (⟨(-203 / 128), (-101 / 64), (-1 / 16), (-7 / 128)⟩ : Rectangle).Covered :=
  globalBox0722 globalEscape0329

theorem globalCoverNode01436 : (⟨(-203 / 128), (-101 / 64), (-7 / 128), (-3 / 64)⟩ : Rectangle).Covered :=
  globalBox0723 globalRepelling0367

theorem globalCoverNode01437 : (⟨(-203 / 128), (-101 / 64), (-1 / 16), (-3 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-7 / 128) globalCoverNode01435 globalCoverNode01436

theorem globalCoverNode01438 : (⟨(-51 / 32), (-101 / 64), (-1 / 16), (-3 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-203 / 128) globalCoverNode01434 globalCoverNode01437

theorem globalCoverNode01439 : (⟨(-51 / 32), (-407 / 256), (-3 / 64), (-5 / 128)⟩ : Rectangle).Covered :=
  globalBox0724 globalEscape0330

theorem globalCoverNode01440 : (⟨(-407 / 256), (-203 / 128), (-3 / 64), (-11 / 256)⟩ : Rectangle).Covered :=
  globalBox0725 globalEscape0331

theorem globalCoverNode01441 : (⟨(-407 / 256), (-203 / 128), (-11 / 256), (-5 / 128)⟩ : Rectangle).Covered :=
  globalBox0726 globalEscape0332

theorem globalCoverNode01442 : (⟨(-407 / 256), (-203 / 128), (-3 / 64), (-5 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-11 / 256) globalCoverNode01440 globalCoverNode01441

theorem globalCoverNode01443 : (⟨(-51 / 32), (-203 / 128), (-3 / 64), (-5 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-407 / 256) globalCoverNode01439 globalCoverNode01442

theorem globalCoverNode01444 : (⟨(-51 / 32), (-407 / 256), (-5 / 128), (-9 / 256)⟩ : Rectangle).Covered :=
  globalBox0727 globalEscape0333

theorem globalCoverNode01445 : (⟨(-51 / 32), (-407 / 256), (-9 / 256), (-1 / 32)⟩ : Rectangle).Covered :=
  globalBox0728 globalEscape0334

theorem globalCoverNode01446 : (⟨(-51 / 32), (-407 / 256), (-5 / 128), (-1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-9 / 256) globalCoverNode01444 globalCoverNode01445

theorem globalCoverNode01447 : (⟨(-407 / 256), (-203 / 128), (-5 / 128), (-9 / 256)⟩ : Rectangle).Covered :=
  globalBox0729 globalEscape0335

theorem globalCoverNode01448 : (⟨(-407 / 256), (-203 / 128), (-9 / 256), (-1 / 32)⟩ : Rectangle).Covered :=
  globalBox0730 globalEscape0336

theorem globalCoverNode01449 : (⟨(-407 / 256), (-203 / 128), (-5 / 128), (-1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-9 / 256) globalCoverNode01447 globalCoverNode01448

theorem globalCoverNode01450 : (⟨(-51 / 32), (-203 / 128), (-5 / 128), (-1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-407 / 256) globalCoverNode01446 globalCoverNode01449

theorem globalCoverNode01451 : (⟨(-51 / 32), (-203 / 128), (-3 / 64), (-1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-5 / 128) globalCoverNode01443 globalCoverNode01450

theorem globalCoverNode01452 : (⟨(-203 / 128), (-101 / 64), (-3 / 64), (-5 / 128)⟩ : Rectangle).Covered :=
  globalBox0731 globalRepelling0368

theorem globalCoverNode01453 : (⟨(-203 / 128), (-101 / 64), (-5 / 128), (-1 / 32)⟩ : Rectangle).Covered :=
  globalBox0732 globalRepelling0369

theorem globalCoverNode01454 : (⟨(-203 / 128), (-101 / 64), (-3 / 64), (-1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-5 / 128) globalCoverNode01452 globalCoverNode01453

theorem globalCoverNode01455 : (⟨(-51 / 32), (-101 / 64), (-3 / 64), (-1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-203 / 128) globalCoverNode01451 globalCoverNode01454

theorem globalCoverNode01456 : (⟨(-51 / 32), (-101 / 64), (-1 / 16), (-1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-3 / 64) globalCoverNode01438 globalCoverNode01455

theorem globalCoverNode01457 : (⟨(-101 / 64), (-25 / 16), (-1 / 16), (-3 / 64)⟩ : Rectangle).Covered :=
  globalBox0733 globalRepelling0370

theorem globalCoverNode01458 : (⟨(-101 / 64), (-25 / 16), (-3 / 64), (-1 / 32)⟩ : Rectangle).Covered :=
  globalBox0734 globalRepelling0371

theorem globalCoverNode01459 : (⟨(-101 / 64), (-25 / 16), (-1 / 16), (-1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-3 / 64) globalCoverNode01457 globalCoverNode01458

theorem globalCoverNode01460 : (⟨(-51 / 32), (-25 / 16), (-1 / 16), (-1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-101 / 64) globalCoverNode01456 globalCoverNode01459

theorem globalCoverNode01461 : (⟨(-51 / 32), (-203 / 128), (-1 / 32), (-3 / 128)⟩ : Rectangle).Covered :=
  globalBox0735 globalRepelling0372

theorem globalCoverNode01462 : (⟨(-51 / 32), (-203 / 128), (-3 / 128), (-1 / 64)⟩ : Rectangle).Covered :=
  globalBox0736 globalRepelling0373

theorem globalCoverNode01463 : (⟨(-51 / 32), (-203 / 128), (-1 / 32), (-1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-3 / 128) globalCoverNode01461 globalCoverNode01462

theorem globalCoverNode01464 : (⟨(-203 / 128), (-101 / 64), (-1 / 32), (-3 / 128)⟩ : Rectangle).Covered :=
  globalBox0737 globalRepelling0374

theorem globalCoverNode01465 : (⟨(-203 / 128), (-101 / 64), (-3 / 128), (-1 / 64)⟩ : Rectangle).Covered :=
  globalBox0738 globalRepelling0375

theorem globalCoverNode01466 : (⟨(-203 / 128), (-101 / 64), (-1 / 32), (-1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-3 / 128) globalCoverNode01464 globalCoverNode01465

theorem globalCoverNode01467 : (⟨(-51 / 32), (-101 / 64), (-1 / 32), (-1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-203 / 128) globalCoverNode01463 globalCoverNode01466

theorem globalCoverNode01468 : (⟨(-51 / 32), (-101 / 64), (-1 / 64), 0⟩ : Rectangle).Covered :=
  globalBox0739 globalRepelling0376

theorem globalCoverNode01469 : (⟨(-51 / 32), (-101 / 64), (-1 / 32), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 64) globalCoverNode01467 globalCoverNode01468

theorem globalCoverNode01470 : (⟨(-101 / 64), (-25 / 16), (-1 / 32), (-1 / 64)⟩ : Rectangle).Covered :=
  globalBox0740 globalRepelling0377

theorem globalCoverNode01471 : (⟨(-101 / 64), (-25 / 16), (-1 / 64), 0⟩ : Rectangle).Covered :=
  globalBox0741 globalRepelling0378

theorem globalCoverNode01472 : (⟨(-101 / 64), (-25 / 16), (-1 / 32), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 64) globalCoverNode01470 globalCoverNode01471

theorem globalCoverNode01473 : (⟨(-51 / 32), (-25 / 16), (-1 / 32), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-101 / 64) globalCoverNode01469 globalCoverNode01472

theorem globalCoverNode01474 : (⟨(-51 / 32), (-25 / 16), (-1 / 16), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 32) globalCoverNode01460 globalCoverNode01473

theorem globalCoverNode01475 : (⟨(-13 / 8), (-25 / 16), (-1 / 16), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-51 / 32) globalCoverNode01431 globalCoverNode01474

theorem globalCoverNode01476 : (⟨(-13 / 8), (-25 / 16), (-1 / 8), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 16) globalCoverNode00454 globalCoverNode01475

theorem globalCoverNode01477 : (⟨(-25 / 16), (-49 / 32), (-1 / 8), (-3 / 32)⟩ : Rectangle).Covered :=
  globalBox0742 globalRepelling0379

theorem globalCoverNode01478 : (⟨(-25 / 16), (-99 / 64), (-3 / 32), (-5 / 64)⟩ : Rectangle).Covered :=
  globalBox0743 globalRepelling0380

theorem globalCoverNode01479 : (⟨(-25 / 16), (-99 / 64), (-5 / 64), (-1 / 16)⟩ : Rectangle).Covered :=
  globalBox0744 globalRepelling0381

theorem globalCoverNode01480 : (⟨(-25 / 16), (-99 / 64), (-3 / 32), (-1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-5 / 64) globalCoverNode01478 globalCoverNode01479

theorem globalCoverNode01481 : (⟨(-99 / 64), (-49 / 32), (-3 / 32), (-5 / 64)⟩ : Rectangle).Covered :=
  globalBox0745 globalRepelling0382

theorem globalCoverNode01482 : (⟨(-99 / 64), (-49 / 32), (-5 / 64), (-1 / 16)⟩ : Rectangle).Covered :=
  globalBox0746 globalRepelling0383

theorem globalCoverNode01483 : (⟨(-99 / 64), (-49 / 32), (-3 / 32), (-1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-5 / 64) globalCoverNode01481 globalCoverNode01482

theorem globalCoverNode01484 : (⟨(-25 / 16), (-49 / 32), (-3 / 32), (-1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-99 / 64) globalCoverNode01480 globalCoverNode01483

theorem globalCoverNode01485 : (⟨(-25 / 16), (-49 / 32), (-1 / 8), (-1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-3 / 32) globalCoverNode01477 globalCoverNode01484

theorem globalCoverNode01486 : (⟨(-49 / 32), (-3 / 2), (-1 / 8), (-3 / 32)⟩ : Rectangle).Covered :=
  globalBox0747 globalRepelling0384

theorem globalCoverNode01487 : (⟨(-49 / 32), (-3 / 2), (-3 / 32), (-1 / 16)⟩ : Rectangle).Covered :=
  globalBox0748 globalRepelling0385

theorem globalCoverNode01488 : (⟨(-49 / 32), (-3 / 2), (-1 / 8), (-1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-3 / 32) globalCoverNode01486 globalCoverNode01487

theorem globalCoverNode01489 : (⟨(-25 / 16), (-3 / 2), (-1 / 8), (-1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-49 / 32) globalCoverNode01485 globalCoverNode01488

theorem globalCoverNode01490 : (⟨(-25 / 16), (-99 / 64), (-1 / 16), (-3 / 64)⟩ : Rectangle).Covered :=
  globalBox0749 globalRepelling0386

theorem globalCoverNode01491 : (⟨(-25 / 16), (-99 / 64), (-3 / 64), (-1 / 32)⟩ : Rectangle).Covered :=
  globalBox0750 globalRepelling0387

theorem globalCoverNode01492 : (⟨(-25 / 16), (-99 / 64), (-1 / 16), (-1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-3 / 64) globalCoverNode01490 globalCoverNode01491

theorem globalCoverNode01493 : (⟨(-99 / 64), (-49 / 32), (-1 / 16), (-3 / 64)⟩ : Rectangle).Covered :=
  globalBox0751 globalRepelling0388

theorem globalCoverNode01494 : (⟨(-99 / 64), (-49 / 32), (-3 / 64), (-1 / 32)⟩ : Rectangle).Covered :=
  globalBox0752 globalRepelling0389

theorem globalCoverNode01495 : (⟨(-99 / 64), (-49 / 32), (-1 / 16), (-1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-3 / 64) globalCoverNode01493 globalCoverNode01494

theorem globalCoverNode01496 : (⟨(-25 / 16), (-49 / 32), (-1 / 16), (-1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-99 / 64) globalCoverNode01492 globalCoverNode01495

theorem globalCoverNode01497 : (⟨(-25 / 16), (-49 / 32), (-1 / 32), 0⟩ : Rectangle).Covered :=
  globalBox0753 globalRepelling0390

theorem globalCoverNode01498 : (⟨(-25 / 16), (-49 / 32), (-1 / 16), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 32) globalCoverNode01496 globalCoverNode01497

theorem globalCoverNode01499 : (⟨(-49 / 32), (-3 / 2), (-1 / 16), (-1 / 32)⟩ : Rectangle).Covered :=
  globalBox0754 globalRepelling0391

theorem globalCoverNode01500 : (⟨(-49 / 32), (-3 / 2), (-1 / 32), 0⟩ : Rectangle).Covered :=
  globalBox0755 globalRepelling0392

theorem globalCoverNode01501 : (⟨(-49 / 32), (-3 / 2), (-1 / 16), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 32) globalCoverNode01499 globalCoverNode01500

theorem globalCoverNode01502 : (⟨(-25 / 16), (-3 / 2), (-1 / 16), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-49 / 32) globalCoverNode01498 globalCoverNode01501

theorem globalCoverNode01503 : (⟨(-25 / 16), (-3 / 2), (-1 / 8), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 16) globalCoverNode01489 globalCoverNode01502

theorem globalCoverNode01504 : (⟨(-13 / 8), (-3 / 2), (-1 / 8), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-25 / 16) globalCoverNode01476 globalCoverNode01503

theorem globalCoverNode01505 : (⟨(-13 / 8), (-3 / 2), (-1 / 4), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 8) globalCoverNode00417 globalCoverNode01504

theorem globalCoverNode01506 : (⟨(-7 / 4), (-3 / 2), (-1 / 4), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-13 / 8) globalCoverNode00394 globalCoverNode01505

theorem globalCoverNode01507 : (⟨(-7 / 4), (-3 / 2), (-1 / 2), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 4) globalCoverNode00233 globalCoverNode01506

theorem globalCoverNode01508 : (⟨-2, (-3 / 2), (-1 / 2), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-7 / 4) globalCoverNode00224 globalCoverNode01507

theorem globalCoverNode01509 : (⟨-2, (-3 / 2), -1, 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 2) globalCoverNode00007 globalCoverNode01508

theorem globalCoverNode01510 : (⟨(-3 / 2), (-5 / 4), -1, (-3 / 4)⟩ : Rectangle).Covered :=
  globalBox0756 globalEscape0337

theorem globalCoverNode01511 : (⟨(-3 / 2), (-5 / 4), (-3 / 4), (-1 / 2)⟩ : Rectangle).Covered :=
  globalBox0757 globalEscape0338

theorem globalCoverNode01512 : (⟨(-3 / 2), (-5 / 4), -1, (-1 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-3 / 4) globalCoverNode01510 globalCoverNode01511

theorem globalCoverNode01513 : (⟨(-5 / 4), -1, -1, (-3 / 4)⟩ : Rectangle).Covered :=
  globalBox0758 globalEscape0339

theorem globalCoverNode01514 : (⟨(-5 / 4), -1, (-3 / 4), (-1 / 2)⟩ : Rectangle).Covered :=
  globalBox0759 globalEscape0340

theorem globalCoverNode01515 : (⟨(-5 / 4), -1, -1, (-1 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-3 / 4) globalCoverNode01513 globalCoverNode01514

theorem globalCoverNode01516 : (⟨(-3 / 2), -1, -1, (-1 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-5 / 4) globalCoverNode01512 globalCoverNode01515

theorem globalCoverNode01517 : (⟨(-3 / 2), (-5 / 4), (-1 / 2), (-1 / 4)⟩ : Rectangle).Covered :=
  globalBox0760 globalRepelling0393

theorem globalCoverNode01518 : (⟨(-3 / 2), (-23 / 16), (-1 / 4), (-3 / 16)⟩ : Rectangle).Covered :=
  globalBox0761 globalRepelling0394

theorem globalCoverNode01519 : (⟨(-3 / 2), (-23 / 16), (-3 / 16), (-1 / 8)⟩ : Rectangle).Covered :=
  globalBox0762 globalRepelling0395

theorem globalCoverNode01520 : (⟨(-3 / 2), (-23 / 16), (-1 / 4), (-1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-3 / 16) globalCoverNode01518 globalCoverNode01519

theorem globalCoverNode01521 : (⟨(-23 / 16), (-11 / 8), (-1 / 4), (-3 / 16)⟩ : Rectangle).Covered :=
  globalBox0763 globalRepelling0396

theorem globalCoverNode01522 : (⟨(-23 / 16), (-11 / 8), (-3 / 16), (-1 / 8)⟩ : Rectangle).Covered :=
  globalBox0764 globalRepelling0397

theorem globalCoverNode01523 : (⟨(-23 / 16), (-11 / 8), (-1 / 4), (-1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-3 / 16) globalCoverNode01521 globalCoverNode01522

theorem globalCoverNode01524 : (⟨(-3 / 2), (-11 / 8), (-1 / 4), (-1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-23 / 16) globalCoverNode01520 globalCoverNode01523

theorem globalCoverNode01525 : (⟨(-3 / 2), (-23 / 16), (-1 / 8), (-1 / 16)⟩ : Rectangle).Covered :=
  globalBox0765 globalRepelling0398

theorem globalCoverNode01526 : (⟨(-3 / 2), (-23 / 16), (-1 / 16), 0⟩ : Rectangle).Covered :=
  globalBox0766 globalRepelling0399

theorem globalCoverNode01527 : (⟨(-3 / 2), (-23 / 16), (-1 / 8), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 16) globalCoverNode01525 globalCoverNode01526

theorem globalCoverNode01528 : (⟨(-23 / 16), (-11 / 8), (-1 / 8), (-1 / 16)⟩ : Rectangle).Covered :=
  globalBox0767 globalRepelling0400

theorem globalCoverNode01529 : (⟨(-23 / 16), (-11 / 8), (-1 / 16), 0⟩ : Rectangle).Covered :=
  globalBox0768 globalRepelling0401

theorem globalCoverNode01530 : (⟨(-23 / 16), (-11 / 8), (-1 / 8), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 16) globalCoverNode01528 globalCoverNode01529

theorem globalCoverNode01531 : (⟨(-3 / 2), (-11 / 8), (-1 / 8), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-23 / 16) globalCoverNode01527 globalCoverNode01530

theorem globalCoverNode01532 : (⟨(-3 / 2), (-11 / 8), (-1 / 4), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 8) globalCoverNode01524 globalCoverNode01531

theorem globalCoverNode01533 : (⟨(-11 / 8), (-5 / 4), (-1 / 4), (-1 / 8)⟩ : Rectangle).Covered :=
  globalBox0769 globalRepelling0402

theorem globalCoverNode01534 : (⟨(-11 / 8), (-21 / 16), (-1 / 8), (-1 / 16)⟩ : Rectangle).Covered :=
  globalBox0770 globalRepelling0403

theorem globalCoverNode01535 : (⟨(-11 / 8), (-21 / 16), (-1 / 16), 0⟩ : Rectangle).Covered :=
  globalBox0771 globalRepelling0404

end Submission.Obl.characteristic_ray_cover_lower_half.GlobalParameterCover
