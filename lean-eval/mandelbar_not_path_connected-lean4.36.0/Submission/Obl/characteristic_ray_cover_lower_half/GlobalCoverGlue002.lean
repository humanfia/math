import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalBoxBatch002
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalBoxBatch003
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalCoverGlue001
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalEscapeBatch000
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalNotCommonCertificates
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalRepellingBatch0019
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalRepellingBatch0020
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalRepellingBatch0021
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalRepellingBatch0022
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalRepellingBatch0023
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalRepellingBatch0024
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalRepellingBatch0025
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalRepellingBatch0026
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalRepellingBatch0027
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalRepellingBatch0028
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalRepellingBatch0029
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalRepellingBatch0030

open Submission.Obl.attachment_periodic_access_height

namespace Submission.Obl.characteristic_ray_cover_lower_half.GlobalParameterCover

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalCoverNode00512 : (⟨(-205 / 128), (-409 / 256), (-9 / 256), (-1 / 32)⟩ : Rectangle).Covered :=
  globalBox0262 globalEscape0098

theorem globalCoverNode00513 : (⟨(-205 / 128), (-409 / 256), (-5 / 128), (-1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-9 / 256) globalCoverNode00511 globalCoverNode00512

theorem globalCoverNode00514 : (⟨(-409 / 256), (-51 / 32), (-5 / 128), (-9 / 256)⟩ : Rectangle).Covered :=
  globalBox0263 globalEscape0099

theorem globalCoverNode00515 : (⟨(-409 / 256), (-51 / 32), (-9 / 256), (-1 / 32)⟩ : Rectangle).Covered :=
  globalBox0264 globalEscape0100

theorem globalCoverNode00516 : (⟨(-409 / 256), (-51 / 32), (-5 / 128), (-1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-9 / 256) globalCoverNode00514 globalCoverNode00515

theorem globalCoverNode00517 : (⟨(-205 / 128), (-51 / 32), (-5 / 128), (-1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-409 / 256) globalCoverNode00513 globalCoverNode00516

theorem globalCoverNode00518 : (⟨(-205 / 128), (-51 / 32), (-3 / 64), (-1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-5 / 128) globalCoverNode00510 globalCoverNode00517

theorem globalCoverNode00519 : (⟨(-103 / 64), (-51 / 32), (-3 / 64), (-1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-205 / 128) globalCoverNode00507 globalCoverNode00518

theorem globalCoverNode00520 : (⟨(-103 / 64), (-51 / 32), (-1 / 16), (-1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-3 / 64) globalCoverNode00492 globalCoverNode00519

theorem globalCoverNode00521 : (⟨(-13 / 8), (-51 / 32), (-1 / 16), (-1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-103 / 64) globalCoverNode00485 globalCoverNode00520

theorem globalCoverNode00522 : (⟨(-13 / 8), (-415 / 256), (-1 / 32), (-7 / 256)⟩ : Rectangle).Covered :=
  globalBox0265 globalRepelling0156

theorem globalCoverNode00523 : (⟨(-13 / 8), (-415 / 256), (-7 / 256), (-3 / 128)⟩ : Rectangle).Covered :=
  globalBox0266 globalRepelling0157

theorem globalCoverNode00524 : (⟨(-13 / 8), (-415 / 256), (-1 / 32), (-3 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-7 / 256) globalCoverNode00522 globalCoverNode00523

theorem globalCoverNode00525 : (⟨(-415 / 256), (-207 / 128), (-1 / 32), (-7 / 256)⟩ : Rectangle).Covered :=
  globalBox0267 globalRepelling0158

theorem globalCoverNode00526 : (⟨(-415 / 256), (-207 / 128), (-7 / 256), (-3 / 128)⟩ : Rectangle).Covered :=
  globalBox0268 globalRepelling0159

theorem globalCoverNode00527 : (⟨(-415 / 256), (-207 / 128), (-1 / 32), (-3 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-7 / 256) globalCoverNode00525 globalCoverNode00526

theorem globalCoverNode00528 : (⟨(-13 / 8), (-207 / 128), (-1 / 32), (-3 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-415 / 256) globalCoverNode00524 globalCoverNode00527

theorem globalCoverNode00529 : (⟨(-13 / 8), (-831 / 512), (-3 / 128), (-11 / 512)⟩ : Rectangle).Covered :=
  globalBox0269 globalRepelling0160

theorem globalCoverNode00530 : (⟨(-13 / 8), (-1663 / 1024), (-11 / 512), (-21 / 1024)⟩ : Rectangle).Covered :=
  globalBox0270 globalRepelling0161

theorem globalCoverNode00531 : (⟨(-13 / 8), (-1663 / 1024), (-21 / 1024), (-5 / 256)⟩ : Rectangle).Covered :=
  globalBox0271 globalRepelling0162

theorem globalCoverNode00532 : (⟨(-13 / 8), (-1663 / 1024), (-11 / 512), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-21 / 1024) globalCoverNode00530 globalCoverNode00531

theorem globalCoverNode00533 : (⟨(-1663 / 1024), (-831 / 512), (-11 / 512), (-21 / 1024)⟩ : Rectangle).Covered :=
  globalBox0272 globalRepelling0163

theorem globalCoverNode00534 : (⟨(-1663 / 1024), (-831 / 512), (-21 / 1024), (-5 / 256)⟩ : Rectangle).Covered :=
  globalBox0273 globalRepelling0164

theorem globalCoverNode00535 : (⟨(-1663 / 1024), (-831 / 512), (-11 / 512), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-21 / 1024) globalCoverNode00533 globalCoverNode00534

theorem globalCoverNode00536 : (⟨(-13 / 8), (-831 / 512), (-11 / 512), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1663 / 1024) globalCoverNode00532 globalCoverNode00535

theorem globalCoverNode00537 : (⟨(-13 / 8), (-831 / 512), (-3 / 128), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-11 / 512) globalCoverNode00529 globalCoverNode00536

theorem globalCoverNode00538 : (⟨(-831 / 512), (-415 / 256), (-3 / 128), (-11 / 512)⟩ : Rectangle).Covered :=
  globalBox0274 globalRepelling0165

theorem globalCoverNode00539 : (⟨(-831 / 512), (-1661 / 1024), (-11 / 512), (-21 / 1024)⟩ : Rectangle).Covered :=
  globalBox0275 globalRepelling0166

theorem globalCoverNode00540 : (⟨(-831 / 512), (-3323 / 2048), (-21 / 1024), (-41 / 2048)⟩ : Rectangle).Covered :=
  globalBox0276 globalRepelling0167

theorem globalCoverNode00541 : (⟨(-831 / 512), (-3323 / 2048), (-41 / 2048), (-5 / 256)⟩ : Rectangle).Covered :=
  globalBox0277 globalRepelling0168

theorem globalCoverNode00542 : (⟨(-831 / 512), (-3323 / 2048), (-21 / 1024), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-41 / 2048) globalCoverNode00540 globalCoverNode00541

theorem globalCoverNode00543 : (⟨(-3323 / 2048), (-1661 / 1024), (-21 / 1024), (-41 / 2048)⟩ : Rectangle).Covered :=
  globalBox0278 globalRepelling0169

theorem globalCoverNode00544 : (⟨(-3323 / 2048), (-1661 / 1024), (-41 / 2048), (-5 / 256)⟩ : Rectangle).Covered :=
  globalBox0279 globalRepelling0170

theorem globalCoverNode00545 : (⟨(-3323 / 2048), (-1661 / 1024), (-21 / 1024), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-41 / 2048) globalCoverNode00543 globalCoverNode00544

theorem globalCoverNode00546 : (⟨(-831 / 512), (-1661 / 1024), (-21 / 1024), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-3323 / 2048) globalCoverNode00542 globalCoverNode00545

theorem globalCoverNode00547 : (⟨(-831 / 512), (-1661 / 1024), (-11 / 512), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-21 / 1024) globalCoverNode00539 globalCoverNode00546

theorem globalCoverNode00548 : (⟨(-1661 / 1024), (-415 / 256), (-11 / 512), (-21 / 1024)⟩ : Rectangle).Covered :=
  globalBox0280 globalRepelling0171

theorem globalCoverNode00549 : (⟨(-1661 / 1024), (-3321 / 2048), (-21 / 1024), (-41 / 2048)⟩ : Rectangle).Covered :=
  globalBox0281 globalRepelling0172

theorem globalCoverNode00550 : (⟨(-1661 / 1024), (-3321 / 2048), (-41 / 2048), (-5 / 256)⟩ : Rectangle).Covered :=
  globalBox0282 globalRepelling0173

theorem globalCoverNode00551 : (⟨(-1661 / 1024), (-3321 / 2048), (-21 / 1024), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-41 / 2048) globalCoverNode00549 globalCoverNode00550

theorem globalCoverNode00552 : (⟨(-3321 / 2048), (-415 / 256), (-21 / 1024), (-41 / 2048)⟩ : Rectangle).Covered :=
  globalBox0283 globalRepelling0174

theorem globalCoverNode00553 : (⟨(-3321 / 2048), (-415 / 256), (-41 / 2048), (-5 / 256)⟩ : Rectangle).Covered :=
  globalBox0284 globalRepelling0175

theorem globalCoverNode00554 : (⟨(-3321 / 2048), (-415 / 256), (-21 / 1024), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-41 / 2048) globalCoverNode00552 globalCoverNode00553

theorem globalCoverNode00555 : (⟨(-1661 / 1024), (-415 / 256), (-21 / 1024), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-3321 / 2048) globalCoverNode00551 globalCoverNode00554

theorem globalCoverNode00556 : (⟨(-1661 / 1024), (-415 / 256), (-11 / 512), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-21 / 1024) globalCoverNode00548 globalCoverNode00555

theorem globalCoverNode00557 : (⟨(-831 / 512), (-415 / 256), (-11 / 512), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1661 / 1024) globalCoverNode00547 globalCoverNode00556

theorem globalCoverNode00558 : (⟨(-831 / 512), (-415 / 256), (-3 / 128), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-11 / 512) globalCoverNode00538 globalCoverNode00557

theorem globalCoverNode00559 : (⟨(-13 / 8), (-415 / 256), (-3 / 128), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-831 / 512) globalCoverNode00537 globalCoverNode00558

theorem globalCoverNode00560 : (⟨(-13 / 8), (-1663 / 1024), (-5 / 256), (-19 / 1024)⟩ : Rectangle).Covered :=
  globalBox0285 globalRepelling0176

theorem globalCoverNode00561 : (⟨(-13 / 8), (-1663 / 1024), (-19 / 1024), (-9 / 512)⟩ : Rectangle).Covered :=
  globalBox0286 globalRepelling0177

theorem globalCoverNode00562 : (⟨(-13 / 8), (-1663 / 1024), (-5 / 256), (-9 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-19 / 1024) globalCoverNode00560 globalCoverNode00561

theorem globalCoverNode00563 : (⟨(-1663 / 1024), (-3325 / 2048), (-5 / 256), (-39 / 2048)⟩ : Rectangle).Covered :=
  globalBox0287 globalRepelling0178

theorem globalCoverNode00564 : (⟨(-1663 / 1024), (-3325 / 2048), (-39 / 2048), (-19 / 1024)⟩ : Rectangle).Covered :=
  globalBox0288 globalRepelling0179

theorem globalCoverNode00565 : (⟨(-1663 / 1024), (-3325 / 2048), (-5 / 256), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-39 / 2048) globalCoverNode00563 globalCoverNode00564

theorem globalCoverNode00566 : (⟨(-3325 / 2048), (-831 / 512), (-5 / 256), (-39 / 2048)⟩ : Rectangle).Covered :=
  globalBox0289 globalRepelling0180

theorem globalCoverNode00567 : (⟨(-3325 / 2048), (-6649 / 4096), (-39 / 2048), (-77 / 4096)⟩ : Rectangle).Covered :=
  globalBox0290 globalRepelling0181

theorem globalCoverNode00568 : (⟨(-3325 / 2048), (-6649 / 4096), (-77 / 4096), (-19 / 1024)⟩ : Rectangle).Covered :=
  globalBox0291 globalRepelling0182

theorem globalCoverNode00569 : (⟨(-3325 / 2048), (-6649 / 4096), (-39 / 2048), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-77 / 4096) globalCoverNode00567 globalCoverNode00568

theorem globalCoverNode00570 : (⟨(-6649 / 4096), (-831 / 512), (-39 / 2048), (-77 / 4096)⟩ : Rectangle).Covered :=
  globalBox0292 globalRepelling0183

theorem globalCoverNode00571 : (⟨(-6649 / 4096), (-831 / 512), (-77 / 4096), (-19 / 1024)⟩ : Rectangle).Covered :=
  globalBox0293 globalRepelling0184

theorem globalCoverNode00572 : (⟨(-6649 / 4096), (-831 / 512), (-39 / 2048), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-77 / 4096) globalCoverNode00570 globalCoverNode00571

theorem globalCoverNode00573 : (⟨(-3325 / 2048), (-831 / 512), (-39 / 2048), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-6649 / 4096) globalCoverNode00569 globalCoverNode00572

theorem globalCoverNode00574 : (⟨(-3325 / 2048), (-831 / 512), (-5 / 256), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-39 / 2048) globalCoverNode00566 globalCoverNode00573

theorem globalCoverNode00575 : (⟨(-1663 / 1024), (-831 / 512), (-5 / 256), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-3325 / 2048) globalCoverNode00565 globalCoverNode00574

theorem globalCoverNode00576 : (⟨(-1663 / 1024), (-3325 / 2048), (-19 / 1024), (-37 / 2048)⟩ : Rectangle).Covered :=
  globalBox0294 globalRepelling0185

theorem globalCoverNode00577 : (⟨(-1663 / 1024), (-3325 / 2048), (-37 / 2048), (-9 / 512)⟩ : Rectangle).Covered :=
  globalBox0295 globalRepelling0186

theorem globalCoverNode00578 : (⟨(-1663 / 1024), (-3325 / 2048), (-19 / 1024), (-9 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-37 / 2048) globalCoverNode00576 globalCoverNode00577

theorem globalCoverNode00579 : (⟨(-3325 / 2048), (-831 / 512), (-19 / 1024), (-37 / 2048)⟩ : Rectangle).Covered :=
  globalBox0296 globalRepelling0187

theorem globalCoverNode00580 : (⟨(-3325 / 2048), (-831 / 512), (-37 / 2048), (-9 / 512)⟩ : Rectangle).Covered :=
  globalBox0297 globalRepelling0188

theorem globalCoverNode00581 : (⟨(-3325 / 2048), (-831 / 512), (-19 / 1024), (-9 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-37 / 2048) globalCoverNode00579 globalCoverNode00580

theorem globalCoverNode00582 : (⟨(-1663 / 1024), (-831 / 512), (-19 / 1024), (-9 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-3325 / 2048) globalCoverNode00578 globalCoverNode00581

theorem globalCoverNode00583 : (⟨(-1663 / 1024), (-831 / 512), (-5 / 256), (-9 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-19 / 1024) globalCoverNode00575 globalCoverNode00582

theorem globalCoverNode00584 : (⟨(-13 / 8), (-831 / 512), (-5 / 256), (-9 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1663 / 1024) globalCoverNode00562 globalCoverNode00583

theorem globalCoverNode00585 : (⟨(-13 / 8), (-1663 / 1024), (-9 / 512), (-17 / 1024)⟩ : Rectangle).Covered :=
  globalBox0298 globalRepelling0189

theorem globalCoverNode00586 : (⟨(-13 / 8), (-1663 / 1024), (-17 / 1024), (-1 / 64)⟩ : Rectangle).Covered :=
  globalBox0299 globalRepelling0190

theorem globalCoverNode00587 : (⟨(-13 / 8), (-1663 / 1024), (-9 / 512), (-1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-17 / 1024) globalCoverNode00585 globalCoverNode00586

theorem globalCoverNode00588 : (⟨(-1663 / 1024), (-831 / 512), (-9 / 512), (-17 / 1024)⟩ : Rectangle).Covered :=
  globalBox0300 globalRepelling0191

theorem globalCoverNode00589 : (⟨(-1663 / 1024), (-831 / 512), (-17 / 1024), (-1 / 64)⟩ : Rectangle).Covered :=
  globalBox0301 globalRepelling0192

theorem globalCoverNode00590 : (⟨(-1663 / 1024), (-831 / 512), (-9 / 512), (-1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-17 / 1024) globalCoverNode00588 globalCoverNode00589

theorem globalCoverNode00591 : (⟨(-13 / 8), (-831 / 512), (-9 / 512), (-1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1663 / 1024) globalCoverNode00587 globalCoverNode00590

theorem globalCoverNode00592 : (⟨(-13 / 8), (-831 / 512), (-5 / 256), (-1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-9 / 512) globalCoverNode00584 globalCoverNode00591

theorem globalCoverNode00593 : (⟨(-831 / 512), (-6647 / 4096), (-5 / 256), (-79 / 4096)⟩ : Rectangle).Covered :=
  globalBox0302 globalRepelling0193

theorem globalCoverNode00594 : (⟨(-831 / 512), (-6647 / 4096), (-79 / 4096), (-39 / 2048)⟩ : Rectangle).Covered :=
  globalBox0303 globalRepelling0194

theorem globalCoverNode00595 : (⟨(-831 / 512), (-6647 / 4096), (-5 / 256), (-39 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-79 / 4096) globalCoverNode00593 globalCoverNode00594

theorem globalCoverNode00596 : (⟨(-6647 / 4096), (-3323 / 2048), (-5 / 256), (-79 / 4096)⟩ : Rectangle).Covered :=
  globalBox0304 globalRepelling0195

theorem globalCoverNode00597 : (⟨(-6647 / 4096), (-3323 / 2048), (-79 / 4096), (-39 / 2048)⟩ : Rectangle).Covered :=
  globalBox0305 globalRepelling0196

theorem globalCoverNode00598 : (⟨(-6647 / 4096), (-3323 / 2048), (-5 / 256), (-39 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-79 / 4096) globalCoverNode00596 globalCoverNode00597

theorem globalCoverNode00599 : (⟨(-831 / 512), (-3323 / 2048), (-5 / 256), (-39 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-6647 / 4096) globalCoverNode00595 globalCoverNode00598

theorem globalCoverNode00600 : (⟨(-831 / 512), (-6647 / 4096), (-39 / 2048), (-77 / 4096)⟩ : Rectangle).Covered :=
  globalBox0306 globalRepelling0197

theorem globalCoverNode00601 : (⟨(-831 / 512), (-6647 / 4096), (-77 / 4096), (-19 / 1024)⟩ : Rectangle).Covered :=
  globalBox0307 globalRepelling0198

theorem globalCoverNode00602 : (⟨(-831 / 512), (-6647 / 4096), (-39 / 2048), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-77 / 4096) globalCoverNode00600 globalCoverNode00601

theorem globalCoverNode00603 : (⟨(-6647 / 4096), (-13293 / 8192), (-39 / 2048), (-155 / 8192)⟩ : Rectangle).Covered :=
  globalBox0308 globalRepelling0199

theorem globalCoverNode00604 : (⟨(-6647 / 4096), (-13293 / 8192), (-155 / 8192), (-77 / 4096)⟩ : Rectangle).Covered :=
  globalBox0309 globalRepelling0200

theorem globalCoverNode00605 : (⟨(-6647 / 4096), (-13293 / 8192), (-39 / 2048), (-77 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-155 / 8192) globalCoverNode00603 globalCoverNode00604

theorem globalCoverNode00606 : (⟨(-13293 / 8192), (-3323 / 2048), (-39 / 2048), (-155 / 8192)⟩ : Rectangle).Covered :=
  globalBox0310 globalRepelling0201

theorem globalCoverNode00607 : (⟨(-13293 / 8192), (-3323 / 2048), (-155 / 8192), (-77 / 4096)⟩ : Rectangle).Covered :=
  globalBox0311 globalRepelling0202

theorem globalCoverNode00608 : (⟨(-13293 / 8192), (-3323 / 2048), (-39 / 2048), (-77 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-155 / 8192) globalCoverNode00606 globalCoverNode00607

theorem globalCoverNode00609 : (⟨(-6647 / 4096), (-3323 / 2048), (-39 / 2048), (-77 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-13293 / 8192) globalCoverNode00605 globalCoverNode00608

theorem globalCoverNode00610 : (⟨(-6647 / 4096), (-13293 / 8192), (-77 / 4096), (-153 / 8192)⟩ : Rectangle).Covered :=
  globalBox0312 globalRepelling0203

theorem globalCoverNode00611 : (⟨(-6647 / 4096), (-13293 / 8192), (-153 / 8192), (-19 / 1024)⟩ : Rectangle).Covered :=
  globalBox0313 globalRepelling0204

theorem globalCoverNode00612 : (⟨(-6647 / 4096), (-13293 / 8192), (-77 / 4096), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-153 / 8192) globalCoverNode00610 globalCoverNode00611

theorem globalCoverNode00613 : (⟨(-13293 / 8192), (-3323 / 2048), (-77 / 4096), (-153 / 8192)⟩ : Rectangle).Covered :=
  globalBox0314 globalRepelling0205

theorem globalCoverNode00614 : (⟨(-13293 / 8192), (-3323 / 2048), (-153 / 8192), (-19 / 1024)⟩ : Rectangle).Covered :=
  globalBox0315 globalRepelling0206

theorem globalCoverNode00615 : (⟨(-13293 / 8192), (-3323 / 2048), (-77 / 4096), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-153 / 8192) globalCoverNode00613 globalCoverNode00614

theorem globalCoverNode00616 : (⟨(-6647 / 4096), (-3323 / 2048), (-77 / 4096), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-13293 / 8192) globalCoverNode00612 globalCoverNode00615

theorem globalCoverNode00617 : (⟨(-6647 / 4096), (-3323 / 2048), (-39 / 2048), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-77 / 4096) globalCoverNode00609 globalCoverNode00616

theorem globalCoverNode00618 : (⟨(-831 / 512), (-3323 / 2048), (-39 / 2048), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-6647 / 4096) globalCoverNode00602 globalCoverNode00617

theorem globalCoverNode00619 : (⟨(-831 / 512), (-3323 / 2048), (-5 / 256), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-39 / 2048) globalCoverNode00599 globalCoverNode00618

theorem globalCoverNode00620 : (⟨(-3323 / 2048), (-6645 / 4096), (-5 / 256), (-79 / 4096)⟩ : Rectangle).Covered :=
  globalBox0316 globalRepelling0207

theorem globalCoverNode00621 : (⟨(-3323 / 2048), (-13291 / 8192), (-79 / 4096), (-157 / 8192)⟩ : Rectangle).Covered :=
  globalBox0317 globalRepelling0208

theorem globalCoverNode00622 : (⟨(-3323 / 2048), (-13291 / 8192), (-157 / 8192), (-39 / 2048)⟩ : Rectangle).Covered :=
  globalBox0318 globalRepelling0209

theorem globalCoverNode00623 : (⟨(-3323 / 2048), (-13291 / 8192), (-79 / 4096), (-39 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-157 / 8192) globalCoverNode00621 globalCoverNode00622

theorem globalCoverNode00624 : (⟨(-13291 / 8192), (-6645 / 4096), (-79 / 4096), (-157 / 8192)⟩ : Rectangle).Covered :=
  globalBox0319 globalRepelling0210

theorem globalCoverNode00625 : (⟨(-13291 / 8192), (-6645 / 4096), (-157 / 8192), (-39 / 2048)⟩ : Rectangle).Covered :=
  globalBox0320 globalRepelling0211

theorem globalCoverNode00626 : (⟨(-13291 / 8192), (-6645 / 4096), (-79 / 4096), (-39 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-157 / 8192) globalCoverNode00624 globalCoverNode00625

theorem globalCoverNode00627 : (⟨(-3323 / 2048), (-6645 / 4096), (-79 / 4096), (-39 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-13291 / 8192) globalCoverNode00623 globalCoverNode00626

theorem globalCoverNode00628 : (⟨(-3323 / 2048), (-6645 / 4096), (-5 / 256), (-39 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-79 / 4096) globalCoverNode00620 globalCoverNode00627

theorem globalCoverNode00629 : (⟨(-6645 / 4096), (-1661 / 1024), (-5 / 256), (-79 / 4096)⟩ : Rectangle).Covered :=
  globalBox0321 globalRepelling0212

theorem globalCoverNode00630 : (⟨(-6645 / 4096), (-13289 / 8192), (-79 / 4096), (-157 / 8192)⟩ : Rectangle).Covered :=
  globalBox0322 globalRepelling0213

theorem globalCoverNode00631 : (⟨(-6645 / 4096), (-13289 / 8192), (-157 / 8192), (-39 / 2048)⟩ : Rectangle).Covered :=
  globalBox0323 globalRepelling0214

theorem globalCoverNode00632 : (⟨(-6645 / 4096), (-13289 / 8192), (-79 / 4096), (-39 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-157 / 8192) globalCoverNode00630 globalCoverNode00631

theorem globalCoverNode00633 : (⟨(-13289 / 8192), (-1661 / 1024), (-79 / 4096), (-157 / 8192)⟩ : Rectangle).Covered :=
  globalBox0324 globalRepelling0215

theorem globalCoverNode00634 : (⟨(-13289 / 8192), (-1661 / 1024), (-157 / 8192), (-39 / 2048)⟩ : Rectangle).Covered :=
  globalBox0325 globalRepelling0216

theorem globalCoverNode00635 : (⟨(-13289 / 8192), (-1661 / 1024), (-79 / 4096), (-39 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-157 / 8192) globalCoverNode00633 globalCoverNode00634

theorem globalCoverNode00636 : (⟨(-6645 / 4096), (-1661 / 1024), (-79 / 4096), (-39 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-13289 / 8192) globalCoverNode00632 globalCoverNode00635

theorem globalCoverNode00637 : (⟨(-6645 / 4096), (-1661 / 1024), (-5 / 256), (-39 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-79 / 4096) globalCoverNode00629 globalCoverNode00636

theorem globalCoverNode00638 : (⟨(-3323 / 2048), (-1661 / 1024), (-5 / 256), (-39 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-6645 / 4096) globalCoverNode00628 globalCoverNode00637

theorem globalCoverNode00639 : (⟨(-3323 / 2048), (-26583 / 16384), (-39 / 2048), (-311 / 16384)⟩ : Rectangle).Covered :=
  globalBox0326 globalRepelling0217

theorem globalCoverNode00640 : (⟨(-3323 / 2048), (-26583 / 16384), (-311 / 16384), (-155 / 8192)⟩ : Rectangle).Covered :=
  globalBox0327 globalRepelling0218

theorem globalCoverNode00641 : (⟨(-3323 / 2048), (-26583 / 16384), (-39 / 2048), (-155 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-311 / 16384) globalCoverNode00639 globalCoverNode00640

theorem globalCoverNode00642 : (⟨(-26583 / 16384), (-13291 / 8192), (-39 / 2048), (-311 / 16384)⟩ : Rectangle).Covered :=
  globalBox0328 globalRepelling0219

theorem globalCoverNode00643 : (⟨(-26583 / 16384), (-13291 / 8192), (-311 / 16384), (-155 / 8192)⟩ : Rectangle).Covered :=
  globalBox0329 globalRepelling0220

theorem globalCoverNode00644 : (⟨(-26583 / 16384), (-13291 / 8192), (-39 / 2048), (-155 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-311 / 16384) globalCoverNode00642 globalCoverNode00643

theorem globalCoverNode00645 : (⟨(-3323 / 2048), (-13291 / 8192), (-39 / 2048), (-155 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-26583 / 16384) globalCoverNode00641 globalCoverNode00644

theorem globalCoverNode00646 : (⟨(-3323 / 2048), (-26583 / 16384), (-155 / 8192), (-309 / 16384)⟩ : Rectangle).Covered :=
  globalBox0330 globalRepelling0221

theorem globalCoverNode00647 : (⟨(-3323 / 2048), (-26583 / 16384), (-309 / 16384), (-77 / 4096)⟩ : Rectangle).Covered :=
  globalBox0331 globalRepelling0222

theorem globalCoverNode00648 : (⟨(-3323 / 2048), (-26583 / 16384), (-155 / 8192), (-77 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-309 / 16384) globalCoverNode00646 globalCoverNode00647

theorem globalCoverNode00649 : (⟨(-26583 / 16384), (-13291 / 8192), (-155 / 8192), (-309 / 16384)⟩ : Rectangle).Covered :=
  globalBox0332 globalRepelling0223

theorem globalCoverNode00650 : (⟨(-26583 / 16384), (-13291 / 8192), (-309 / 16384), (-77 / 4096)⟩ : Rectangle).Covered :=
  globalBox0333 globalRepelling0224

theorem globalCoverNode00651 : (⟨(-26583 / 16384), (-13291 / 8192), (-155 / 8192), (-77 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-309 / 16384) globalCoverNode00649 globalCoverNode00650

theorem globalCoverNode00652 : (⟨(-3323 / 2048), (-13291 / 8192), (-155 / 8192), (-77 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-26583 / 16384) globalCoverNode00648 globalCoverNode00651

theorem globalCoverNode00653 : (⟨(-3323 / 2048), (-13291 / 8192), (-39 / 2048), (-77 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-155 / 8192) globalCoverNode00645 globalCoverNode00652

theorem globalCoverNode00654 : (⟨(-13291 / 8192), (-26581 / 16384), (-39 / 2048), (-311 / 16384)⟩ : Rectangle).Covered :=
  globalBox0334 globalRepelling0225

theorem globalCoverNode00655 : (⟨(-13291 / 8192), (-53163 / 32768), (-311 / 16384), (-621 / 32768)⟩ : Rectangle).Covered :=
  globalBox0335 globalRepelling0226

theorem globalCoverNode00656 : (⟨(-13291 / 8192), (-53163 / 32768), (-621 / 32768), (-155 / 8192)⟩ : Rectangle).Covered :=
  globalBox0336 globalRepelling0227

theorem globalCoverNode00657 : (⟨(-13291 / 8192), (-53163 / 32768), (-311 / 16384), (-155 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-621 / 32768) globalCoverNode00655 globalCoverNode00656

theorem globalCoverNode00658 : (⟨(-53163 / 32768), (-26581 / 16384), (-311 / 16384), (-621 / 32768)⟩ : Rectangle).Covered :=
  globalBox0337 globalRepelling0228

theorem globalCoverNode00659 : (⟨(-53163 / 32768), (-26581 / 16384), (-621 / 32768), (-155 / 8192)⟩ : Rectangle).Covered :=
  globalBox0338 globalRepelling0229

theorem globalCoverNode00660 : (⟨(-53163 / 32768), (-26581 / 16384), (-311 / 16384), (-155 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-621 / 32768) globalCoverNode00658 globalCoverNode00659

theorem globalCoverNode00661 : (⟨(-13291 / 8192), (-26581 / 16384), (-311 / 16384), (-155 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-53163 / 32768) globalCoverNode00657 globalCoverNode00660

theorem globalCoverNode00662 : (⟨(-13291 / 8192), (-26581 / 16384), (-39 / 2048), (-155 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-311 / 16384) globalCoverNode00654 globalCoverNode00661

theorem globalCoverNode00663 : (⟨(-26581 / 16384), (-6645 / 4096), (-39 / 2048), (-311 / 16384)⟩ : Rectangle).Covered :=
  globalBox0339 globalRepelling0230

theorem globalCoverNode00664 : (⟨(-26581 / 16384), (-53161 / 32768), (-311 / 16384), (-621 / 32768)⟩ : Rectangle).Covered :=
  globalBox0340 globalRepelling0231

theorem globalCoverNode00665 : (⟨(-26581 / 16384), (-106323 / 65536), (-621 / 32768), (-1241 / 65536)⟩ : Rectangle).Covered :=
  globalBox0341 globalRepelling0232

theorem globalCoverNode00666 : (⟨(-26581 / 16384), (-106323 / 65536), (-1241 / 65536), (-155 / 8192)⟩ : Rectangle).Covered :=
  globalBox0342 globalRepelling0233

theorem globalCoverNode00667 : (⟨(-26581 / 16384), (-106323 / 65536), (-621 / 32768), (-155 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1241 / 65536) globalCoverNode00665 globalCoverNode00666

theorem globalCoverNode00668 : (⟨(-106323 / 65536), (-53161 / 32768), (-621 / 32768), (-1241 / 65536)⟩ : Rectangle).Covered :=
  globalBox0343 globalRepelling0234

theorem globalCoverNode00669 : (⟨(-106323 / 65536), (-53161 / 32768), (-1241 / 65536), (-155 / 8192)⟩ : Rectangle).Covered :=
  globalBox0344 globalRepelling0235

theorem globalCoverNode00670 : (⟨(-106323 / 65536), (-53161 / 32768), (-621 / 32768), (-155 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1241 / 65536) globalCoverNode00668 globalCoverNode00669

theorem globalCoverNode00671 : (⟨(-26581 / 16384), (-53161 / 32768), (-621 / 32768), (-155 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-106323 / 65536) globalCoverNode00667 globalCoverNode00670

theorem globalCoverNode00672 : (⟨(-26581 / 16384), (-53161 / 32768), (-311 / 16384), (-155 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-621 / 32768) globalCoverNode00664 globalCoverNode00671

theorem globalCoverNode00673 : (⟨(-53161 / 32768), (-106321 / 65536), (-311 / 16384), (-1243 / 65536)⟩ : Rectangle).Covered :=
  globalBox0345 globalRepelling0236

theorem globalCoverNode00674 : (⟨(-53161 / 32768), (-106321 / 65536), (-1243 / 65536), (-621 / 32768)⟩ : Rectangle).Covered :=
  globalBox0346 globalRepelling0237

theorem globalCoverNode00675 : (⟨(-53161 / 32768), (-106321 / 65536), (-311 / 16384), (-621 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1243 / 65536) globalCoverNode00673 globalCoverNode00674

theorem globalCoverNode00676 : (⟨(-106321 / 65536), (-6645 / 4096), (-311 / 16384), (-1243 / 65536)⟩ : Rectangle).Covered :=
  globalBox0347 globalRepelling0238

theorem globalCoverNode00677 : (⟨(-106321 / 65536), (-6645 / 4096), (-1243 / 65536), (-621 / 32768)⟩ : Rectangle).Covered :=
  globalBox0348 globalRepelling0239

theorem globalCoverNode00678 : (⟨(-106321 / 65536), (-6645 / 4096), (-311 / 16384), (-621 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1243 / 65536) globalCoverNode00676 globalCoverNode00677

theorem globalCoverNode00679 : (⟨(-53161 / 32768), (-6645 / 4096), (-311 / 16384), (-621 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-106321 / 65536) globalCoverNode00675 globalCoverNode00678

theorem globalCoverNode00680 : (⟨(-53161 / 32768), (-106321 / 65536), (-621 / 32768), (-1241 / 65536)⟩ : Rectangle).Covered :=
  globalBox0349 globalRepelling0240

theorem globalCoverNode00681 : (⟨(-53161 / 32768), (-212643 / 131072), (-1241 / 65536), (-155 / 8192)⟩ : Rectangle).Covered :=
  globalBox0350 globalNotCommon01

theorem globalCoverNode00682 : (⟨(-212643 / 131072), (-106321 / 65536), (-1241 / 65536), (-155 / 8192)⟩ : Rectangle).Covered :=
  globalBox0351 globalNotCommon01

theorem globalCoverNode00683 : (⟨(-53161 / 32768), (-106321 / 65536), (-1241 / 65536), (-155 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-212643 / 131072) globalCoverNode00681 globalCoverNode00682

theorem globalCoverNode00684 : (⟨(-53161 / 32768), (-106321 / 65536), (-621 / 32768), (-155 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1241 / 65536) globalCoverNode00680 globalCoverNode00683

theorem globalCoverNode00685 : (⟨(-106321 / 65536), (-6645 / 4096), (-621 / 32768), (-155 / 8192)⟩ : Rectangle).Covered :=
  globalBox0352 globalNotCommon01

theorem globalCoverNode00686 : (⟨(-53161 / 32768), (-6645 / 4096), (-621 / 32768), (-155 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-106321 / 65536) globalCoverNode00684 globalCoverNode00685

theorem globalCoverNode00687 : (⟨(-53161 / 32768), (-6645 / 4096), (-311 / 16384), (-155 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-621 / 32768) globalCoverNode00679 globalCoverNode00686

theorem globalCoverNode00688 : (⟨(-26581 / 16384), (-6645 / 4096), (-311 / 16384), (-155 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-53161 / 32768) globalCoverNode00672 globalCoverNode00687

theorem globalCoverNode00689 : (⟨(-26581 / 16384), (-6645 / 4096), (-39 / 2048), (-155 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-311 / 16384) globalCoverNode00663 globalCoverNode00688

theorem globalCoverNode00690 : (⟨(-13291 / 8192), (-6645 / 4096), (-39 / 2048), (-155 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-26581 / 16384) globalCoverNode00662 globalCoverNode00689

theorem globalCoverNode00691 : (⟨(-13291 / 8192), (-6645 / 4096), (-155 / 8192), (-77 / 4096)⟩ : Rectangle).Covered :=
  globalBox0353 globalNotCommon01

theorem globalCoverNode00692 : (⟨(-13291 / 8192), (-6645 / 4096), (-39 / 2048), (-77 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-155 / 8192) globalCoverNode00690 globalCoverNode00691

theorem globalCoverNode00693 : (⟨(-3323 / 2048), (-6645 / 4096), (-39 / 2048), (-77 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-13291 / 8192) globalCoverNode00653 globalCoverNode00692

theorem globalCoverNode00694 : (⟨(-3323 / 2048), (-6645 / 4096), (-77 / 4096), (-19 / 1024)⟩ : Rectangle).Covered :=
  globalBox0354 globalNotCommon01

theorem globalCoverNode00695 : (⟨(-3323 / 2048), (-6645 / 4096), (-39 / 2048), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-77 / 4096) globalCoverNode00693 globalCoverNode00694

theorem globalCoverNode00696 : (⟨(-6645 / 4096), (-1661 / 1024), (-39 / 2048), (-19 / 1024)⟩ : Rectangle).Covered :=
  globalBox0355 globalNotCommon01

theorem globalCoverNode00697 : (⟨(-3323 / 2048), (-1661 / 1024), (-39 / 2048), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-6645 / 4096) globalCoverNode00695 globalCoverNode00696

theorem globalCoverNode00698 : (⟨(-3323 / 2048), (-1661 / 1024), (-5 / 256), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-39 / 2048) globalCoverNode00638 globalCoverNode00697

theorem globalCoverNode00699 : (⟨(-831 / 512), (-1661 / 1024), (-5 / 256), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-3323 / 2048) globalCoverNode00619 globalCoverNode00698

theorem globalCoverNode00700 : (⟨(-831 / 512), (-6647 / 4096), (-19 / 1024), (-75 / 4096)⟩ : Rectangle).Covered :=
  globalBox0356 globalNotCommon01

theorem globalCoverNode00701 : (⟨(-831 / 512), (-6647 / 4096), (-75 / 4096), (-37 / 2048)⟩ : Rectangle).Covered :=
  globalBox0357 globalRepelling0241

theorem globalCoverNode00702 : (⟨(-831 / 512), (-6647 / 4096), (-19 / 1024), (-37 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-75 / 4096) globalCoverNode00700 globalCoverNode00701

theorem globalCoverNode00703 : (⟨(-6647 / 4096), (-3323 / 2048), (-19 / 1024), (-37 / 2048)⟩ : Rectangle).Covered :=
  globalBox0358 globalNotCommon01

theorem globalCoverNode00704 : (⟨(-831 / 512), (-3323 / 2048), (-19 / 1024), (-37 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-6647 / 4096) globalCoverNode00702 globalCoverNode00703

theorem globalCoverNode00705 : (⟨(-831 / 512), (-3323 / 2048), (-37 / 2048), (-9 / 512)⟩ : Rectangle).Covered :=
  globalBox0359 globalRepelling0242

theorem globalCoverNode00706 : (⟨(-831 / 512), (-3323 / 2048), (-19 / 1024), (-9 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-37 / 2048) globalCoverNode00704 globalCoverNode00705

theorem globalCoverNode00707 : (⟨(-3323 / 2048), (-1661 / 1024), (-19 / 1024), (-37 / 2048)⟩ : Rectangle).Covered :=
  globalBox0360 globalNotCommon01

theorem globalCoverNode00708 : (⟨(-3323 / 2048), (-1661 / 1024), (-37 / 2048), (-9 / 512)⟩ : Rectangle).Covered :=
  globalBox0361 globalRepelling0243

theorem globalCoverNode00709 : (⟨(-3323 / 2048), (-1661 / 1024), (-19 / 1024), (-9 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-37 / 2048) globalCoverNode00707 globalCoverNode00708

theorem globalCoverNode00710 : (⟨(-831 / 512), (-1661 / 1024), (-19 / 1024), (-9 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-3323 / 2048) globalCoverNode00706 globalCoverNode00709

theorem globalCoverNode00711 : (⟨(-831 / 512), (-1661 / 1024), (-5 / 256), (-9 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-19 / 1024) globalCoverNode00699 globalCoverNode00710

theorem globalCoverNode00712 : (⟨(-1661 / 1024), (-3321 / 2048), (-5 / 256), (-19 / 1024)⟩ : Rectangle).Covered :=
  globalBox0362 globalNotCommon01

theorem globalCoverNode00713 : (⟨(-3321 / 2048), (-415 / 256), (-5 / 256), (-39 / 2048)⟩ : Rectangle).Covered :=
  globalBox0363 globalRepelling0244

theorem globalCoverNode00714 : (⟨(-3321 / 2048), (-6641 / 4096), (-39 / 2048), (-77 / 4096)⟩ : Rectangle).Covered :=
  globalBox0364 globalNotCommon01

theorem globalCoverNode00715 : (⟨(-3321 / 2048), (-13283 / 8192), (-77 / 4096), (-19 / 1024)⟩ : Rectangle).Covered :=
  globalBox0365 globalNotCommon01

theorem globalCoverNode00716 : (⟨(-13283 / 8192), (-26565 / 16384), (-77 / 4096), (-153 / 8192)⟩ : Rectangle).Covered :=
  globalBox0366 globalNotCommon01

theorem globalCoverNode00717 : (⟨(-26565 / 16384), (-6641 / 4096), (-77 / 4096), (-307 / 16384)⟩ : Rectangle).Covered :=
  globalBox0367 globalNotCommon01

theorem globalCoverNode00718 : (⟨(-26565 / 16384), (-6641 / 4096), (-307 / 16384), (-153 / 8192)⟩ : Rectangle).Covered :=
  globalBox0368 globalEscape0101

theorem globalCoverNode00719 : (⟨(-26565 / 16384), (-6641 / 4096), (-77 / 4096), (-153 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-307 / 16384) globalCoverNode00717 globalCoverNode00718

theorem globalCoverNode00720 : (⟨(-13283 / 8192), (-6641 / 4096), (-77 / 4096), (-153 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-26565 / 16384) globalCoverNode00716 globalCoverNode00719

theorem globalCoverNode00721 : (⟨(-13283 / 8192), (-26565 / 16384), (-153 / 8192), (-19 / 1024)⟩ : Rectangle).Covered :=
  globalBox0369 globalNotCommon01

theorem globalCoverNode00722 : (⟨(-26565 / 16384), (-6641 / 4096), (-153 / 8192), (-305 / 16384)⟩ : Rectangle).Covered :=
  globalBox0370 globalEscape0102

theorem globalCoverNode00723 : (⟨(-26565 / 16384), (-6641 / 4096), (-305 / 16384), (-19 / 1024)⟩ : Rectangle).Covered :=
  globalBox0371 globalEscape0103

theorem globalCoverNode00724 : (⟨(-26565 / 16384), (-6641 / 4096), (-153 / 8192), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-305 / 16384) globalCoverNode00722 globalCoverNode00723

theorem globalCoverNode00725 : (⟨(-13283 / 8192), (-6641 / 4096), (-153 / 8192), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-26565 / 16384) globalCoverNode00721 globalCoverNode00724

theorem globalCoverNode00726 : (⟨(-13283 / 8192), (-6641 / 4096), (-77 / 4096), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-153 / 8192) globalCoverNode00720 globalCoverNode00725

theorem globalCoverNode00727 : (⟨(-3321 / 2048), (-6641 / 4096), (-77 / 4096), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-13283 / 8192) globalCoverNode00715 globalCoverNode00726

theorem globalCoverNode00728 : (⟨(-3321 / 2048), (-6641 / 4096), (-39 / 2048), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-77 / 4096) globalCoverNode00714 globalCoverNode00727

theorem globalCoverNode00729 : (⟨(-6641 / 4096), (-415 / 256), (-39 / 2048), (-77 / 4096)⟩ : Rectangle).Covered :=
  globalBox0372 globalRepelling0245

theorem globalCoverNode00730 : (⟨(-6641 / 4096), (-26563 / 16384), (-77 / 4096), (-307 / 16384)⟩ : Rectangle).Covered :=
  globalBox0373 globalRepelling0246

theorem globalCoverNode00731 : (⟨(-6641 / 4096), (-26563 / 16384), (-307 / 16384), (-153 / 8192)⟩ : Rectangle).Covered :=
  globalBox0374 globalEscape0104

theorem globalCoverNode00732 : (⟨(-6641 / 4096), (-26563 / 16384), (-77 / 4096), (-153 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-307 / 16384) globalCoverNode00730 globalCoverNode00731

theorem globalCoverNode00733 : (⟨(-26563 / 16384), (-13281 / 8192), (-77 / 4096), (-307 / 16384)⟩ : Rectangle).Covered :=
  globalBox0375 globalEscape0105

theorem globalCoverNode00734 : (⟨(-26563 / 16384), (-13281 / 8192), (-307 / 16384), (-153 / 8192)⟩ : Rectangle).Covered :=
  globalBox0376 globalEscape0106

theorem globalCoverNode00735 : (⟨(-26563 / 16384), (-13281 / 8192), (-77 / 4096), (-153 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-307 / 16384) globalCoverNode00733 globalCoverNode00734

theorem globalCoverNode00736 : (⟨(-6641 / 4096), (-13281 / 8192), (-77 / 4096), (-153 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-26563 / 16384) globalCoverNode00732 globalCoverNode00735

theorem globalCoverNode00737 : (⟨(-6641 / 4096), (-26563 / 16384), (-153 / 8192), (-305 / 16384)⟩ : Rectangle).Covered :=
  globalBox0377 globalEscape0107

theorem globalCoverNode00738 : (⟨(-6641 / 4096), (-26563 / 16384), (-305 / 16384), (-19 / 1024)⟩ : Rectangle).Covered :=
  globalBox0378 globalEscape0108

theorem globalCoverNode00739 : (⟨(-6641 / 4096), (-26563 / 16384), (-153 / 8192), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-305 / 16384) globalCoverNode00737 globalCoverNode00738

theorem globalCoverNode00740 : (⟨(-26563 / 16384), (-13281 / 8192), (-153 / 8192), (-305 / 16384)⟩ : Rectangle).Covered :=
  globalBox0379 globalEscape0109

theorem globalCoverNode00741 : (⟨(-26563 / 16384), (-13281 / 8192), (-305 / 16384), (-19 / 1024)⟩ : Rectangle).Covered :=
  globalBox0380 globalEscape0110

theorem globalCoverNode00742 : (⟨(-26563 / 16384), (-13281 / 8192), (-153 / 8192), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-305 / 16384) globalCoverNode00740 globalCoverNode00741

theorem globalCoverNode00743 : (⟨(-6641 / 4096), (-13281 / 8192), (-153 / 8192), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-26563 / 16384) globalCoverNode00739 globalCoverNode00742

theorem globalCoverNode00744 : (⟨(-6641 / 4096), (-13281 / 8192), (-77 / 4096), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-153 / 8192) globalCoverNode00736 globalCoverNode00743

theorem globalCoverNode00745 : (⟨(-13281 / 8192), (-26561 / 16384), (-77 / 4096), (-307 / 16384)⟩ : Rectangle).Covered :=
  globalBox0381 globalEscape0111

theorem globalCoverNode00746 : (⟨(-13281 / 8192), (-26561 / 16384), (-307 / 16384), (-153 / 8192)⟩ : Rectangle).Covered :=
  globalBox0382 globalEscape0112

theorem globalCoverNode00747 : (⟨(-13281 / 8192), (-26561 / 16384), (-77 / 4096), (-153 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-307 / 16384) globalCoverNode00745 globalCoverNode00746

theorem globalCoverNode00748 : (⟨(-26561 / 16384), (-415 / 256), (-77 / 4096), (-307 / 16384)⟩ : Rectangle).Covered :=
  globalBox0383 globalEscape0113

theorem globalCoverNode00749 : (⟨(-26561 / 16384), (-415 / 256), (-307 / 16384), (-153 / 8192)⟩ : Rectangle).Covered :=
  globalBox0384 globalEscape0114

theorem globalCoverNode00750 : (⟨(-26561 / 16384), (-415 / 256), (-77 / 4096), (-153 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-307 / 16384) globalCoverNode00748 globalCoverNode00749

theorem globalCoverNode00751 : (⟨(-13281 / 8192), (-415 / 256), (-77 / 4096), (-153 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-26561 / 16384) globalCoverNode00747 globalCoverNode00750

theorem globalCoverNode00752 : (⟨(-13281 / 8192), (-26561 / 16384), (-153 / 8192), (-305 / 16384)⟩ : Rectangle).Covered :=
  globalBox0385 globalEscape0115

theorem globalCoverNode00753 : (⟨(-13281 / 8192), (-26561 / 16384), (-305 / 16384), (-19 / 1024)⟩ : Rectangle).Covered :=
  globalBox0386 globalEscape0116

theorem globalCoverNode00754 : (⟨(-13281 / 8192), (-26561 / 16384), (-153 / 8192), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-305 / 16384) globalCoverNode00752 globalCoverNode00753

theorem globalCoverNode00755 : (⟨(-26561 / 16384), (-415 / 256), (-153 / 8192), (-305 / 16384)⟩ : Rectangle).Covered :=
  globalBox0387 globalEscape0117

theorem globalCoverNode00756 : (⟨(-26561 / 16384), (-415 / 256), (-305 / 16384), (-19 / 1024)⟩ : Rectangle).Covered :=
  globalBox0388 globalEscape0118

theorem globalCoverNode00757 : (⟨(-26561 / 16384), (-415 / 256), (-153 / 8192), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-305 / 16384) globalCoverNode00755 globalCoverNode00756

theorem globalCoverNode00758 : (⟨(-13281 / 8192), (-415 / 256), (-153 / 8192), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-26561 / 16384) globalCoverNode00754 globalCoverNode00757

theorem globalCoverNode00759 : (⟨(-13281 / 8192), (-415 / 256), (-77 / 4096), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-153 / 8192) globalCoverNode00751 globalCoverNode00758

theorem globalCoverNode00760 : (⟨(-6641 / 4096), (-415 / 256), (-77 / 4096), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-13281 / 8192) globalCoverNode00744 globalCoverNode00759

theorem globalCoverNode00761 : (⟨(-6641 / 4096), (-415 / 256), (-39 / 2048), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-77 / 4096) globalCoverNode00729 globalCoverNode00760

theorem globalCoverNode00762 : (⟨(-3321 / 2048), (-415 / 256), (-39 / 2048), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-6641 / 4096) globalCoverNode00728 globalCoverNode00761

theorem globalCoverNode00763 : (⟨(-3321 / 2048), (-415 / 256), (-5 / 256), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-39 / 2048) globalCoverNode00713 globalCoverNode00762

theorem globalCoverNode00764 : (⟨(-1661 / 1024), (-415 / 256), (-5 / 256), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-3321 / 2048) globalCoverNode00712 globalCoverNode00763

theorem globalCoverNode00765 : (⟨(-1661 / 1024), (-6643 / 4096), (-19 / 1024), (-37 / 2048)⟩ : Rectangle).Covered :=
  globalBox0389 globalNotCommon01

theorem globalCoverNode00766 : (⟨(-6643 / 4096), (-3321 / 2048), (-19 / 1024), (-75 / 4096)⟩ : Rectangle).Covered :=
  globalBox0390 globalNotCommon01

theorem globalCoverNode00767 : (⟨(-6643 / 4096), (-3321 / 2048), (-75 / 4096), (-37 / 2048)⟩ : Rectangle).Covered :=
  globalBox0391 globalRepelling0247

end Submission.Obl.characteristic_ray_cover_lower_half.GlobalParameterCover
