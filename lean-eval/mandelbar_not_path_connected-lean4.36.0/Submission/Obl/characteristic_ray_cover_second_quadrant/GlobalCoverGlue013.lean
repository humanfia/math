import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_second_quadrant.GlobalCoverGlue012

open Submission.Obl.relative_characteristic_wake
open Submission.Obl.localized_attachment_neutral_data

namespace Submission.Obl.characteristic_ray_cover_second_quadrant.GlobalParameterCover

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalCoverNode03328 : (⟨(-4777 / 4096), (-597 / 512), (367 / 2048), (735 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-9553 / 8192) globalCoverNode03324 globalCoverNode03327

theorem globalCoverNode03329 : (⟨(-4777 / 4096), (-597 / 512), (735 / 4096), (23 / 128)⟩ : Rectangle).Covered :=
  globalBox1673 globalRepelling0785

theorem globalCoverNode03330 : (⟨(-4777 / 4096), (-597 / 512), (367 / 2048), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (735 / 4096) globalCoverNode03328 globalCoverNode03329

theorem globalCoverNode03331 : (⟨(-2389 / 2048), (-597 / 512), (367 / 2048), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-4777 / 4096) globalCoverNode03321 globalCoverNode03330

theorem globalCoverNode03332 : (⟨(-2389 / 2048), (-597 / 512), (183 / 1024), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (367 / 2048) globalCoverNode03312 globalCoverNode03331

theorem globalCoverNode03333 : (⟨(-1195 / 1024), (-597 / 512), (183 / 1024), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-2389 / 2048) globalCoverNode03277 globalCoverNode03332

theorem globalCoverNode03334 : (⟨(-1195 / 1024), (-597 / 512), (91 / 512), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (183 / 1024) globalCoverNode03242 globalCoverNode03333

theorem globalCoverNode03335 : (⟨(-299 / 256), (-597 / 512), (91 / 512), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1195 / 1024) globalCoverNode03225 globalCoverNode03334

theorem globalCoverNode03336 : (⟨(-299 / 256), (-597 / 512), (45 / 256), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (91 / 512) globalCoverNode03224 globalCoverNode03335

theorem globalCoverNode03337 : (⟨(-597 / 512), (-149 / 128), (45 / 256), (91 / 512)⟩ : Rectangle).Covered :=
  globalBox1674 globalRepelling0786

theorem globalCoverNode03338 : (⟨(-597 / 512), (-2387 / 2048), (91 / 512), (365 / 2048)⟩ : Rectangle).Covered :=
  globalBox1675 globalRepelling0787

theorem globalCoverNode03339 : (⟨(-597 / 512), (-4775 / 4096), (365 / 2048), (731 / 4096)⟩ : Rectangle).Covered :=
  globalBox1676 globalEscape0826

theorem globalCoverNode03340 : (⟨(-597 / 512), (-4775 / 4096), (731 / 4096), (183 / 1024)⟩ : Rectangle).Covered :=
  globalBox1677 globalRepelling0788

theorem globalCoverNode03341 : (⟨(-597 / 512), (-4775 / 4096), (365 / 2048), (183 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (731 / 4096) globalCoverNode03339 globalCoverNode03340

theorem globalCoverNode03342 : (⟨(-4775 / 4096), (-2387 / 2048), (365 / 2048), (731 / 4096)⟩ : Rectangle).Covered :=
  globalBox1678 globalEscape0827

theorem globalCoverNode03343 : (⟨(-4775 / 4096), (-2387 / 2048), (731 / 4096), (183 / 1024)⟩ : Rectangle).Covered :=
  globalBox1679 globalRepelling0789

theorem globalCoverNode03344 : (⟨(-4775 / 4096), (-2387 / 2048), (365 / 2048), (183 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (731 / 4096) globalCoverNode03342 globalCoverNode03343

theorem globalCoverNode03345 : (⟨(-597 / 512), (-2387 / 2048), (365 / 2048), (183 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-4775 / 4096) globalCoverNode03341 globalCoverNode03344

theorem globalCoverNode03346 : (⟨(-597 / 512), (-2387 / 2048), (91 / 512), (183 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (365 / 2048) globalCoverNode03338 globalCoverNode03345

theorem globalCoverNode03347 : (⟨(-2387 / 2048), (-1193 / 1024), (91 / 512), (365 / 2048)⟩ : Rectangle).Covered :=
  globalBox1680 globalRepelling0790

theorem globalCoverNode03348 : (⟨(-2387 / 2048), (-4773 / 4096), (365 / 2048), (731 / 4096)⟩ : Rectangle).Covered :=
  globalBox1681 globalEscape0828

theorem globalCoverNode03349 : (⟨(-2387 / 2048), (-4773 / 4096), (731 / 4096), (183 / 1024)⟩ : Rectangle).Covered :=
  globalBox1682 globalEscape0829

theorem globalCoverNode03350 : (⟨(-2387 / 2048), (-4773 / 4096), (365 / 2048), (183 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (731 / 4096) globalCoverNode03348 globalCoverNode03349

theorem globalCoverNode03351 : (⟨(-4773 / 4096), (-1193 / 1024), (365 / 2048), (731 / 4096)⟩ : Rectangle).Covered :=
  globalBox1683 globalEscape0830

theorem globalCoverNode03352 : (⟨(-4773 / 4096), (-1193 / 1024), (731 / 4096), (183 / 1024)⟩ : Rectangle).Covered :=
  globalBox1684 globalEscape0831

theorem globalCoverNode03353 : (⟨(-4773 / 4096), (-1193 / 1024), (365 / 2048), (183 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (731 / 4096) globalCoverNode03351 globalCoverNode03352

theorem globalCoverNode03354 : (⟨(-2387 / 2048), (-1193 / 1024), (365 / 2048), (183 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-4773 / 4096) globalCoverNode03350 globalCoverNode03353

theorem globalCoverNode03355 : (⟨(-2387 / 2048), (-1193 / 1024), (91 / 512), (183 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (365 / 2048) globalCoverNode03347 globalCoverNode03354

theorem globalCoverNode03356 : (⟨(-597 / 512), (-1193 / 1024), (91 / 512), (183 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-2387 / 2048) globalCoverNode03346 globalCoverNode03355

theorem globalCoverNode03357 : (⟨(-597 / 512), (-9551 / 8192), (183 / 1024), (1465 / 8192)⟩ : Rectangle).Covered :=
  globalBox1685 globalEscape0832

theorem globalCoverNode03358 : (⟨(-597 / 512), (-9551 / 8192), (1465 / 8192), (733 / 4096)⟩ : Rectangle).Covered :=
  globalBox1686 globalEscape0833

theorem globalCoverNode03359 : (⟨(-597 / 512), (-9551 / 8192), (183 / 1024), (733 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1465 / 8192) globalCoverNode03357 globalCoverNode03358

theorem globalCoverNode03360 : (⟨(-9551 / 8192), (-4775 / 4096), (183 / 1024), (733 / 4096)⟩ : Rectangle).Covered :=
  globalBox1687 globalEscape0834

theorem globalCoverNode03361 : (⟨(-597 / 512), (-4775 / 4096), (183 / 1024), (733 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-9551 / 8192) globalCoverNode03359 globalCoverNode03360

theorem globalCoverNode03362 : (⟨(-597 / 512), (-9551 / 8192), (733 / 4096), (1467 / 8192)⟩ : Rectangle).Covered :=
  globalBox1688 globalEscape0835

theorem globalCoverNode03363 : (⟨(-597 / 512), (-9551 / 8192), (1467 / 8192), (367 / 2048)⟩ : Rectangle).Covered :=
  globalBox1689 globalEscape0836

theorem globalCoverNode03364 : (⟨(-597 / 512), (-9551 / 8192), (733 / 4096), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1467 / 8192) globalCoverNode03362 globalCoverNode03363

theorem globalCoverNode03365 : (⟨(-9551 / 8192), (-4775 / 4096), (733 / 4096), (1467 / 8192)⟩ : Rectangle).Covered :=
  globalBox1690 globalEscape0837

theorem globalCoverNode03366 : (⟨(-9551 / 8192), (-4775 / 4096), (1467 / 8192), (367 / 2048)⟩ : Rectangle).Covered :=
  globalBox1691 globalEscape0838

theorem globalCoverNode03367 : (⟨(-9551 / 8192), (-4775 / 4096), (733 / 4096), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1467 / 8192) globalCoverNode03365 globalCoverNode03366

theorem globalCoverNode03368 : (⟨(-597 / 512), (-4775 / 4096), (733 / 4096), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-9551 / 8192) globalCoverNode03364 globalCoverNode03367

theorem globalCoverNode03369 : (⟨(-597 / 512), (-4775 / 4096), (183 / 1024), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (733 / 4096) globalCoverNode03361 globalCoverNode03368

theorem globalCoverNode03370 : (⟨(-4775 / 4096), (-9549 / 8192), (183 / 1024), (733 / 4096)⟩ : Rectangle).Covered :=
  globalBox1692 globalEscape0839

theorem globalCoverNode03371 : (⟨(-9549 / 8192), (-2387 / 2048), (183 / 1024), (733 / 4096)⟩ : Rectangle).Covered :=
  globalBox1693 globalEscape0840

theorem globalCoverNode03372 : (⟨(-4775 / 4096), (-2387 / 2048), (183 / 1024), (733 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-9549 / 8192) globalCoverNode03370 globalCoverNode03371

theorem globalCoverNode03373 : (⟨(-4775 / 4096), (-9549 / 8192), (733 / 4096), (1467 / 8192)⟩ : Rectangle).Covered :=
  globalBox1694 globalEscape0841

theorem globalCoverNode03374 : (⟨(-4775 / 4096), (-9549 / 8192), (1467 / 8192), (367 / 2048)⟩ : Rectangle).Covered :=
  globalBox1695 globalEscape0842

theorem globalCoverNode03375 : (⟨(-4775 / 4096), (-9549 / 8192), (733 / 4096), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1467 / 8192) globalCoverNode03373 globalCoverNode03374

theorem globalCoverNode03376 : (⟨(-9549 / 8192), (-2387 / 2048), (733 / 4096), (1467 / 8192)⟩ : Rectangle).Covered :=
  globalBox1696 globalEscape0843

theorem globalCoverNode03377 : (⟨(-9549 / 8192), (-2387 / 2048), (1467 / 8192), (367 / 2048)⟩ : Rectangle).Covered :=
  globalBox1697 globalEscape0844

theorem globalCoverNode03378 : (⟨(-9549 / 8192), (-2387 / 2048), (733 / 4096), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1467 / 8192) globalCoverNode03376 globalCoverNode03377

theorem globalCoverNode03379 : (⟨(-4775 / 4096), (-2387 / 2048), (733 / 4096), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-9549 / 8192) globalCoverNode03375 globalCoverNode03378

theorem globalCoverNode03380 : (⟨(-4775 / 4096), (-2387 / 2048), (183 / 1024), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (733 / 4096) globalCoverNode03372 globalCoverNode03379

theorem globalCoverNode03381 : (⟨(-597 / 512), (-2387 / 2048), (183 / 1024), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-4775 / 4096) globalCoverNode03369 globalCoverNode03380

theorem globalCoverNode03382 : (⟨(-597 / 512), (-9551 / 8192), (367 / 2048), (1469 / 8192)⟩ : Rectangle).Covered :=
  globalBox1698 globalRepelling0791

theorem globalCoverNode03383 : (⟨(-597 / 512), (-9551 / 8192), (1469 / 8192), (735 / 4096)⟩ : Rectangle).Covered :=
  globalBox1699 globalRepelling0792

theorem globalCoverNode03384 : (⟨(-597 / 512), (-9551 / 8192), (367 / 2048), (735 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1469 / 8192) globalCoverNode03382 globalCoverNode03383

theorem globalCoverNode03385 : (⟨(-9551 / 8192), (-4775 / 4096), (367 / 2048), (1469 / 8192)⟩ : Rectangle).Covered :=
  globalBox1700 globalRepelling0793

theorem globalCoverNode03386 : (⟨(-9551 / 8192), (-4775 / 4096), (1469 / 8192), (735 / 4096)⟩ : Rectangle).Covered :=
  globalBox1701 globalRepelling0794

theorem globalCoverNode03387 : (⟨(-9551 / 8192), (-4775 / 4096), (367 / 2048), (735 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1469 / 8192) globalCoverNode03385 globalCoverNode03386

theorem globalCoverNode03388 : (⟨(-597 / 512), (-4775 / 4096), (367 / 2048), (735 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-9551 / 8192) globalCoverNode03384 globalCoverNode03387

theorem globalCoverNode03389 : (⟨(-597 / 512), (-4775 / 4096), (735 / 4096), (23 / 128)⟩ : Rectangle).Covered :=
  globalBox1702 globalRepelling0795

theorem globalCoverNode03390 : (⟨(-597 / 512), (-4775 / 4096), (367 / 2048), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (735 / 4096) globalCoverNode03388 globalCoverNode03389

theorem globalCoverNode03391 : (⟨(-4775 / 4096), (-9549 / 8192), (367 / 2048), (1469 / 8192)⟩ : Rectangle).Covered :=
  globalBox1703 globalRepelling0796

theorem globalCoverNode03392 : (⟨(-4775 / 4096), (-9549 / 8192), (1469 / 8192), (735 / 4096)⟩ : Rectangle).Covered :=
  globalBox1704 globalRepelling0797

theorem globalCoverNode03393 : (⟨(-4775 / 4096), (-9549 / 8192), (367 / 2048), (735 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1469 / 8192) globalCoverNode03391 globalCoverNode03392

theorem globalCoverNode03394 : (⟨(-9549 / 8192), (-2387 / 2048), (367 / 2048), (1469 / 8192)⟩ : Rectangle).Covered :=
  globalBox1705 globalEscape0845

theorem globalCoverNode03395 : (⟨(-9549 / 8192), (-2387 / 2048), (1469 / 8192), (735 / 4096)⟩ : Rectangle).Covered :=
  globalBox1706 globalRepelling0798

theorem globalCoverNode03396 : (⟨(-9549 / 8192), (-2387 / 2048), (367 / 2048), (735 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1469 / 8192) globalCoverNode03394 globalCoverNode03395

theorem globalCoverNode03397 : (⟨(-4775 / 4096), (-2387 / 2048), (367 / 2048), (735 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-9549 / 8192) globalCoverNode03393 globalCoverNode03396

theorem globalCoverNode03398 : (⟨(-4775 / 4096), (-2387 / 2048), (735 / 4096), (23 / 128)⟩ : Rectangle).Covered :=
  globalBox1707 globalRepelling0799

theorem globalCoverNode03399 : (⟨(-4775 / 4096), (-2387 / 2048), (367 / 2048), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (735 / 4096) globalCoverNode03397 globalCoverNode03398

theorem globalCoverNode03400 : (⟨(-597 / 512), (-2387 / 2048), (367 / 2048), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-4775 / 4096) globalCoverNode03390 globalCoverNode03399

theorem globalCoverNode03401 : (⟨(-597 / 512), (-2387 / 2048), (183 / 1024), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (367 / 2048) globalCoverNode03381 globalCoverNode03400

theorem globalCoverNode03402 : (⟨(-2387 / 2048), (-9547 / 8192), (183 / 1024), (733 / 4096)⟩ : Rectangle).Covered :=
  globalBox1708 globalEscape0846

theorem globalCoverNode03403 : (⟨(-9547 / 8192), (-4773 / 4096), (183 / 1024), (733 / 4096)⟩ : Rectangle).Covered :=
  globalBox1709 globalEscape0847

theorem globalCoverNode03404 : (⟨(-2387 / 2048), (-4773 / 4096), (183 / 1024), (733 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-9547 / 8192) globalCoverNode03402 globalCoverNode03403

theorem globalCoverNode03405 : (⟨(-2387 / 2048), (-9547 / 8192), (733 / 4096), (1467 / 8192)⟩ : Rectangle).Covered :=
  globalBox1710 globalEscape0848

theorem globalCoverNode03406 : (⟨(-2387 / 2048), (-9547 / 8192), (1467 / 8192), (367 / 2048)⟩ : Rectangle).Covered :=
  globalBox1711 globalEscape0849

theorem globalCoverNode03407 : (⟨(-2387 / 2048), (-9547 / 8192), (733 / 4096), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1467 / 8192) globalCoverNode03405 globalCoverNode03406

theorem globalCoverNode03408 : (⟨(-9547 / 8192), (-4773 / 4096), (733 / 4096), (1467 / 8192)⟩ : Rectangle).Covered :=
  globalBox1712 globalEscape0850

theorem globalCoverNode03409 : (⟨(-9547 / 8192), (-4773 / 4096), (1467 / 8192), (367 / 2048)⟩ : Rectangle).Covered :=
  globalBox1713 globalEscape0851

theorem globalCoverNode03410 : (⟨(-9547 / 8192), (-4773 / 4096), (733 / 4096), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1467 / 8192) globalCoverNode03408 globalCoverNode03409

theorem globalCoverNode03411 : (⟨(-2387 / 2048), (-4773 / 4096), (733 / 4096), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-9547 / 8192) globalCoverNode03407 globalCoverNode03410

theorem globalCoverNode03412 : (⟨(-2387 / 2048), (-4773 / 4096), (183 / 1024), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (733 / 4096) globalCoverNode03404 globalCoverNode03411

theorem globalCoverNode03413 : (⟨(-4773 / 4096), (-9545 / 8192), (183 / 1024), (733 / 4096)⟩ : Rectangle).Covered :=
  globalBox1714 globalEscape0852

theorem globalCoverNode03414 : (⟨(-9545 / 8192), (-1193 / 1024), (183 / 1024), (733 / 4096)⟩ : Rectangle).Covered :=
  globalBox1715 globalEscape0853

theorem globalCoverNode03415 : (⟨(-4773 / 4096), (-1193 / 1024), (183 / 1024), (733 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-9545 / 8192) globalCoverNode03413 globalCoverNode03414

theorem globalCoverNode03416 : (⟨(-4773 / 4096), (-9545 / 8192), (733 / 4096), (1467 / 8192)⟩ : Rectangle).Covered :=
  globalBox1716 globalEscape0854

theorem globalCoverNode03417 : (⟨(-4773 / 4096), (-9545 / 8192), (1467 / 8192), (367 / 2048)⟩ : Rectangle).Covered :=
  globalBox1717 globalEscape0855

theorem globalCoverNode03418 : (⟨(-4773 / 4096), (-9545 / 8192), (733 / 4096), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1467 / 8192) globalCoverNode03416 globalCoverNode03417

theorem globalCoverNode03419 : (⟨(-9545 / 8192), (-1193 / 1024), (733 / 4096), (367 / 2048)⟩ : Rectangle).Covered :=
  globalBox1718 globalEscape0856

theorem globalCoverNode03420 : (⟨(-4773 / 4096), (-1193 / 1024), (733 / 4096), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-9545 / 8192) globalCoverNode03418 globalCoverNode03419

theorem globalCoverNode03421 : (⟨(-4773 / 4096), (-1193 / 1024), (183 / 1024), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (733 / 4096) globalCoverNode03415 globalCoverNode03420

theorem globalCoverNode03422 : (⟨(-2387 / 2048), (-1193 / 1024), (183 / 1024), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-4773 / 4096) globalCoverNode03412 globalCoverNode03421

theorem globalCoverNode03423 : (⟨(-2387 / 2048), (-9547 / 8192), (367 / 2048), (1469 / 8192)⟩ : Rectangle).Covered :=
  globalBox1719 globalEscape0857

theorem globalCoverNode03424 : (⟨(-2387 / 2048), (-9547 / 8192), (1469 / 8192), (735 / 4096)⟩ : Rectangle).Covered :=
  globalBox1720 globalRepelling0800

theorem globalCoverNode03425 : (⟨(-2387 / 2048), (-9547 / 8192), (367 / 2048), (735 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1469 / 8192) globalCoverNode03423 globalCoverNode03424

theorem globalCoverNode03426 : (⟨(-9547 / 8192), (-4773 / 4096), (367 / 2048), (1469 / 8192)⟩ : Rectangle).Covered :=
  globalBox1721 globalEscape0858

theorem globalCoverNode03427 : (⟨(-9547 / 8192), (-4773 / 4096), (1469 / 8192), (735 / 4096)⟩ : Rectangle).Covered :=
  globalBox1722 globalRepelling0801

theorem globalCoverNode03428 : (⟨(-9547 / 8192), (-4773 / 4096), (367 / 2048), (735 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1469 / 8192) globalCoverNode03426 globalCoverNode03427

theorem globalCoverNode03429 : (⟨(-2387 / 2048), (-4773 / 4096), (367 / 2048), (735 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-9547 / 8192) globalCoverNode03425 globalCoverNode03428

theorem globalCoverNode03430 : (⟨(-2387 / 2048), (-4773 / 4096), (735 / 4096), (23 / 128)⟩ : Rectangle).Covered :=
  globalBox1723 globalRepelling0802

theorem globalCoverNode03431 : (⟨(-2387 / 2048), (-4773 / 4096), (367 / 2048), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (735 / 4096) globalCoverNode03429 globalCoverNode03430

theorem globalCoverNode03432 : (⟨(-4773 / 4096), (-9545 / 8192), (367 / 2048), (1469 / 8192)⟩ : Rectangle).Covered :=
  globalBox1724 globalEscape0859

theorem globalCoverNode03433 : (⟨(-4773 / 4096), (-9545 / 8192), (1469 / 8192), (735 / 4096)⟩ : Rectangle).Covered :=
  globalBox1725 globalRepelling0803

theorem globalCoverNode03434 : (⟨(-4773 / 4096), (-9545 / 8192), (367 / 2048), (735 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1469 / 8192) globalCoverNode03432 globalCoverNode03433

theorem globalCoverNode03435 : (⟨(-9545 / 8192), (-1193 / 1024), (367 / 2048), (1469 / 8192)⟩ : Rectangle).Covered :=
  globalBox1726 globalEscape0860

theorem globalCoverNode03436 : (⟨(-9545 / 8192), (-1193 / 1024), (1469 / 8192), (735 / 4096)⟩ : Rectangle).Covered :=
  globalBox1727 globalRepelling0804

theorem globalCoverNode03437 : (⟨(-9545 / 8192), (-1193 / 1024), (367 / 2048), (735 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1469 / 8192) globalCoverNode03435 globalCoverNode03436

theorem globalCoverNode03438 : (⟨(-4773 / 4096), (-1193 / 1024), (367 / 2048), (735 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-9545 / 8192) globalCoverNode03434 globalCoverNode03437

theorem globalCoverNode03439 : (⟨(-4773 / 4096), (-1193 / 1024), (735 / 4096), (23 / 128)⟩ : Rectangle).Covered :=
  globalBox1728 globalRepelling0805

theorem globalCoverNode03440 : (⟨(-4773 / 4096), (-1193 / 1024), (367 / 2048), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (735 / 4096) globalCoverNode03438 globalCoverNode03439

theorem globalCoverNode03441 : (⟨(-2387 / 2048), (-1193 / 1024), (367 / 2048), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-4773 / 4096) globalCoverNode03431 globalCoverNode03440

theorem globalCoverNode03442 : (⟨(-2387 / 2048), (-1193 / 1024), (183 / 1024), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (367 / 2048) globalCoverNode03422 globalCoverNode03441

theorem globalCoverNode03443 : (⟨(-597 / 512), (-1193 / 1024), (183 / 1024), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-2387 / 2048) globalCoverNode03401 globalCoverNode03442

theorem globalCoverNode03444 : (⟨(-597 / 512), (-1193 / 1024), (91 / 512), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (183 / 1024) globalCoverNode03356 globalCoverNode03443

theorem globalCoverNode03445 : (⟨(-1193 / 1024), (-2385 / 2048), (91 / 512), (365 / 2048)⟩ : Rectangle).Covered :=
  globalBox1729 globalRepelling0806

theorem globalCoverNode03446 : (⟨(-1193 / 1024), (-2385 / 2048), (365 / 2048), (183 / 1024)⟩ : Rectangle).Covered :=
  globalBox1730 globalRepelling0807

theorem globalCoverNode03447 : (⟨(-1193 / 1024), (-2385 / 2048), (91 / 512), (183 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (365 / 2048) globalCoverNode03445 globalCoverNode03446

theorem globalCoverNode03448 : (⟨(-2385 / 2048), (-149 / 128), (91 / 512), (365 / 2048)⟩ : Rectangle).Covered :=
  globalBox1731 globalRepelling0808

theorem globalCoverNode03449 : (⟨(-2385 / 2048), (-149 / 128), (365 / 2048), (183 / 1024)⟩ : Rectangle).Covered :=
  globalBox1732 globalRepelling0809

theorem globalCoverNode03450 : (⟨(-2385 / 2048), (-149 / 128), (91 / 512), (183 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (365 / 2048) globalCoverNode03448 globalCoverNode03449

theorem globalCoverNode03451 : (⟨(-1193 / 1024), (-149 / 128), (91 / 512), (183 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-2385 / 2048) globalCoverNode03447 globalCoverNode03450

theorem globalCoverNode03452 : (⟨(-1193 / 1024), (-9543 / 8192), (183 / 1024), (733 / 4096)⟩ : Rectangle).Covered :=
  globalBox1733 globalEscape0861

theorem globalCoverNode03453 : (⟨(-9543 / 8192), (-4771 / 4096), (183 / 1024), (733 / 4096)⟩ : Rectangle).Covered :=
  globalBox1734 globalEscape0862

theorem globalCoverNode03454 : (⟨(-1193 / 1024), (-4771 / 4096), (183 / 1024), (733 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-9543 / 8192) globalCoverNode03452 globalCoverNode03453

theorem globalCoverNode03455 : (⟨(-1193 / 1024), (-9543 / 8192), (733 / 4096), (367 / 2048)⟩ : Rectangle).Covered :=
  globalBox1735 globalEscape0863

theorem globalCoverNode03456 : (⟨(-9543 / 8192), (-4771 / 4096), (733 / 4096), (367 / 2048)⟩ : Rectangle).Covered :=
  globalBox1736 globalEscape0864

theorem globalCoverNode03457 : (⟨(-1193 / 1024), (-4771 / 4096), (733 / 4096), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-9543 / 8192) globalCoverNode03455 globalCoverNode03456

theorem globalCoverNode03458 : (⟨(-1193 / 1024), (-4771 / 4096), (183 / 1024), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (733 / 4096) globalCoverNode03454 globalCoverNode03457

theorem globalCoverNode03459 : (⟨(-4771 / 4096), (-2385 / 2048), (183 / 1024), (733 / 4096)⟩ : Rectangle).Covered :=
  globalBox1737 globalEscape0865

theorem globalCoverNode03460 : (⟨(-4771 / 4096), (-9541 / 8192), (733 / 4096), (367 / 2048)⟩ : Rectangle).Covered :=
  globalBox1738 globalEscape0866

theorem globalCoverNode03461 : (⟨(-9541 / 8192), (-2385 / 2048), (733 / 4096), (367 / 2048)⟩ : Rectangle).Covered :=
  globalBox1739 globalEscape0867

theorem globalCoverNode03462 : (⟨(-4771 / 4096), (-2385 / 2048), (733 / 4096), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-9541 / 8192) globalCoverNode03460 globalCoverNode03461

theorem globalCoverNode03463 : (⟨(-4771 / 4096), (-2385 / 2048), (183 / 1024), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (733 / 4096) globalCoverNode03459 globalCoverNode03462

theorem globalCoverNode03464 : (⟨(-1193 / 1024), (-2385 / 2048), (183 / 1024), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-4771 / 4096) globalCoverNode03458 globalCoverNode03463

theorem globalCoverNode03465 : (⟨(-1193 / 1024), (-9543 / 8192), (367 / 2048), (1469 / 8192)⟩ : Rectangle).Covered :=
  globalBox1740 globalEscape0868

theorem globalCoverNode03466 : (⟨(-1193 / 1024), (-9543 / 8192), (1469 / 8192), (735 / 4096)⟩ : Rectangle).Covered :=
  globalBox1741 globalEscape0869

theorem globalCoverNode03467 : (⟨(-1193 / 1024), (-9543 / 8192), (367 / 2048), (735 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1469 / 8192) globalCoverNode03465 globalCoverNode03466

theorem globalCoverNode03468 : (⟨(-9543 / 8192), (-4771 / 4096), (367 / 2048), (1469 / 8192)⟩ : Rectangle).Covered :=
  globalBox1742 globalEscape0870

theorem globalCoverNode03469 : (⟨(-9543 / 8192), (-4771 / 4096), (1469 / 8192), (735 / 4096)⟩ : Rectangle).Covered :=
  globalBox1743 globalEscape0871

theorem globalCoverNode03470 : (⟨(-9543 / 8192), (-4771 / 4096), (367 / 2048), (735 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1469 / 8192) globalCoverNode03468 globalCoverNode03469

theorem globalCoverNode03471 : (⟨(-1193 / 1024), (-4771 / 4096), (367 / 2048), (735 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-9543 / 8192) globalCoverNode03467 globalCoverNode03470

theorem globalCoverNode03472 : (⟨(-1193 / 1024), (-4771 / 4096), (735 / 4096), (23 / 128)⟩ : Rectangle).Covered :=
  globalBox1744 globalRepelling0810

theorem globalCoverNode03473 : (⟨(-1193 / 1024), (-4771 / 4096), (367 / 2048), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (735 / 4096) globalCoverNode03471 globalCoverNode03472

theorem globalCoverNode03474 : (⟨(-4771 / 4096), (-9541 / 8192), (367 / 2048), (1469 / 8192)⟩ : Rectangle).Covered :=
  globalBox1745 globalEscape0872

theorem globalCoverNode03475 : (⟨(-4771 / 4096), (-9541 / 8192), (1469 / 8192), (735 / 4096)⟩ : Rectangle).Covered :=
  globalBox1746 globalEscape0873

theorem globalCoverNode03476 : (⟨(-4771 / 4096), (-9541 / 8192), (367 / 2048), (735 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1469 / 8192) globalCoverNode03474 globalCoverNode03475

theorem globalCoverNode03477 : (⟨(-9541 / 8192), (-2385 / 2048), (367 / 2048), (1469 / 8192)⟩ : Rectangle).Covered :=
  globalBox1747 globalEscape0874

theorem globalCoverNode03478 : (⟨(-9541 / 8192), (-2385 / 2048), (1469 / 8192), (735 / 4096)⟩ : Rectangle).Covered :=
  globalBox1748 globalEscape0875

theorem globalCoverNode03479 : (⟨(-9541 / 8192), (-2385 / 2048), (367 / 2048), (735 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1469 / 8192) globalCoverNode03477 globalCoverNode03478

theorem globalCoverNode03480 : (⟨(-4771 / 4096), (-2385 / 2048), (367 / 2048), (735 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-9541 / 8192) globalCoverNode03476 globalCoverNode03479

theorem globalCoverNode03481 : (⟨(-4771 / 4096), (-2385 / 2048), (735 / 4096), (23 / 128)⟩ : Rectangle).Covered :=
  globalBox1749 globalRepelling0811

theorem globalCoverNode03482 : (⟨(-4771 / 4096), (-2385 / 2048), (367 / 2048), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (735 / 4096) globalCoverNode03480 globalCoverNode03481

theorem globalCoverNode03483 : (⟨(-1193 / 1024), (-2385 / 2048), (367 / 2048), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-4771 / 4096) globalCoverNode03473 globalCoverNode03482

theorem globalCoverNode03484 : (⟨(-1193 / 1024), (-2385 / 2048), (183 / 1024), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (367 / 2048) globalCoverNode03464 globalCoverNode03483

theorem globalCoverNode03485 : (⟨(-2385 / 2048), (-4769 / 4096), (183 / 1024), (733 / 4096)⟩ : Rectangle).Covered :=
  globalBox1750 globalEscape0876

theorem globalCoverNode03486 : (⟨(-2385 / 2048), (-9539 / 8192), (733 / 4096), (367 / 2048)⟩ : Rectangle).Covered :=
  globalBox1751 globalEscape0877

theorem globalCoverNode03487 : (⟨(-9539 / 8192), (-4769 / 4096), (733 / 4096), (367 / 2048)⟩ : Rectangle).Covered :=
  globalBox1752 globalEscape0878

theorem globalCoverNode03488 : (⟨(-2385 / 2048), (-4769 / 4096), (733 / 4096), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-9539 / 8192) globalCoverNode03486 globalCoverNode03487

theorem globalCoverNode03489 : (⟨(-2385 / 2048), (-4769 / 4096), (183 / 1024), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (733 / 4096) globalCoverNode03485 globalCoverNode03488

theorem globalCoverNode03490 : (⟨(-4769 / 4096), (-149 / 128), (183 / 1024), (733 / 4096)⟩ : Rectangle).Covered :=
  globalBox1753 globalEscape0879

theorem globalCoverNode03491 : (⟨(-4769 / 4096), (-9537 / 8192), (733 / 4096), (367 / 2048)⟩ : Rectangle).Covered :=
  globalBox1754 globalEscape0880

theorem globalCoverNode03492 : (⟨(-9537 / 8192), (-149 / 128), (733 / 4096), (367 / 2048)⟩ : Rectangle).Covered :=
  globalBox1755 globalEscape0881

theorem globalCoverNode03493 : (⟨(-4769 / 4096), (-149 / 128), (733 / 4096), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-9537 / 8192) globalCoverNode03491 globalCoverNode03492

theorem globalCoverNode03494 : (⟨(-4769 / 4096), (-149 / 128), (183 / 1024), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (733 / 4096) globalCoverNode03490 globalCoverNode03493

theorem globalCoverNode03495 : (⟨(-2385 / 2048), (-149 / 128), (183 / 1024), (367 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-4769 / 4096) globalCoverNode03489 globalCoverNode03494

theorem globalCoverNode03496 : (⟨(-2385 / 2048), (-9539 / 8192), (367 / 2048), (1469 / 8192)⟩ : Rectangle).Covered :=
  globalBox1756 globalEscape0882

theorem globalCoverNode03497 : (⟨(-2385 / 2048), (-9539 / 8192), (1469 / 8192), (735 / 4096)⟩ : Rectangle).Covered :=
  globalBox1757 globalEscape0883

theorem globalCoverNode03498 : (⟨(-2385 / 2048), (-9539 / 8192), (367 / 2048), (735 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1469 / 8192) globalCoverNode03496 globalCoverNode03497

theorem globalCoverNode03499 : (⟨(-9539 / 8192), (-4769 / 4096), (367 / 2048), (1469 / 8192)⟩ : Rectangle).Covered :=
  globalBox1758 globalEscape0884

theorem globalCoverNode03500 : (⟨(-9539 / 8192), (-4769 / 4096), (1469 / 8192), (735 / 4096)⟩ : Rectangle).Covered :=
  globalBox1759 globalEscape0885

theorem globalCoverNode03501 : (⟨(-9539 / 8192), (-4769 / 4096), (367 / 2048), (735 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1469 / 8192) globalCoverNode03499 globalCoverNode03500

theorem globalCoverNode03502 : (⟨(-2385 / 2048), (-4769 / 4096), (367 / 2048), (735 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-9539 / 8192) globalCoverNode03498 globalCoverNode03501

theorem globalCoverNode03503 : (⟨(-2385 / 2048), (-4769 / 4096), (735 / 4096), (23 / 128)⟩ : Rectangle).Covered :=
  globalBox1760 globalRepelling0812

theorem globalCoverNode03504 : (⟨(-2385 / 2048), (-4769 / 4096), (367 / 2048), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (735 / 4096) globalCoverNode03502 globalCoverNode03503

theorem globalCoverNode03505 : (⟨(-4769 / 4096), (-9537 / 8192), (367 / 2048), (735 / 4096)⟩ : Rectangle).Covered :=
  globalBox1761 globalEscape0886

theorem globalCoverNode03506 : (⟨(-9537 / 8192), (-149 / 128), (367 / 2048), (735 / 4096)⟩ : Rectangle).Covered :=
  globalBox1762 globalEscape0887

theorem globalCoverNode03507 : (⟨(-4769 / 4096), (-149 / 128), (367 / 2048), (735 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-9537 / 8192) globalCoverNode03505 globalCoverNode03506

theorem globalCoverNode03508 : (⟨(-4769 / 4096), (-149 / 128), (735 / 4096), (23 / 128)⟩ : Rectangle).Covered :=
  globalBox1763 globalRepelling0813

theorem globalCoverNode03509 : (⟨(-4769 / 4096), (-149 / 128), (367 / 2048), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (735 / 4096) globalCoverNode03507 globalCoverNode03508

theorem globalCoverNode03510 : (⟨(-2385 / 2048), (-149 / 128), (367 / 2048), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-4769 / 4096) globalCoverNode03504 globalCoverNode03509

theorem globalCoverNode03511 : (⟨(-2385 / 2048), (-149 / 128), (183 / 1024), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (367 / 2048) globalCoverNode03495 globalCoverNode03510

theorem globalCoverNode03512 : (⟨(-1193 / 1024), (-149 / 128), (183 / 1024), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-2385 / 2048) globalCoverNode03484 globalCoverNode03511

theorem globalCoverNode03513 : (⟨(-1193 / 1024), (-149 / 128), (91 / 512), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (183 / 1024) globalCoverNode03451 globalCoverNode03512

theorem globalCoverNode03514 : (⟨(-597 / 512), (-149 / 128), (91 / 512), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1193 / 1024) globalCoverNode03444 globalCoverNode03513

theorem globalCoverNode03515 : (⟨(-597 / 512), (-149 / 128), (45 / 256), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (91 / 512) globalCoverNode03337 globalCoverNode03514

theorem globalCoverNode03516 : (⟨(-299 / 256), (-149 / 128), (45 / 256), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-597 / 512) globalCoverNode03336 globalCoverNode03515

theorem globalCoverNode03517 : (⟨(-299 / 256), (-149 / 128), (11 / 64), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (45 / 256) globalCoverNode03217 globalCoverNode03516

theorem globalCoverNode03518 : (⟨(-75 / 64), (-149 / 128), (11 / 64), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-299 / 256) globalCoverNode03216 globalCoverNode03517

theorem globalCoverNode03519 : (⟨(-75 / 64), (-299 / 256), (23 / 128), (47 / 256)⟩ : Rectangle).Covered :=
  globalBox1764

theorem globalCoverNode03520 : (⟨(-75 / 64), (-299 / 256), (47 / 256), (3 / 16)⟩ : Rectangle).Covered :=
  globalBox1765 globalRepelling0814

theorem globalCoverNode03521 : (⟨(-75 / 64), (-299 / 256), (23 / 128), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (47 / 256) globalCoverNode03519 globalCoverNode03520

theorem globalCoverNode03522 : (⟨(-299 / 256), (-1195 / 1024), (23 / 128), (185 / 1024)⟩ : Rectangle).Covered :=
  globalBox1766

theorem globalCoverNode03523 : (⟨(-299 / 256), (-2391 / 2048), (185 / 1024), (93 / 512)⟩ : Rectangle).Covered :=
  globalBox1767

theorem globalCoverNode03524 : (⟨(-2391 / 2048), (-1195 / 1024), (185 / 1024), (371 / 2048)⟩ : Rectangle).Covered :=
  globalBox1768

theorem globalCoverNode03525 : (⟨(-2391 / 2048), (-1195 / 1024), (371 / 2048), (93 / 512)⟩ : Rectangle).Covered :=
  globalBox1769 globalRepelling0815

theorem globalCoverNode03526 : (⟨(-2391 / 2048), (-1195 / 1024), (185 / 1024), (93 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (371 / 2048) globalCoverNode03524 globalCoverNode03525

theorem globalCoverNode03527 : (⟨(-299 / 256), (-1195 / 1024), (185 / 1024), (93 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-2391 / 2048) globalCoverNode03523 globalCoverNode03526

theorem globalCoverNode03528 : (⟨(-299 / 256), (-1195 / 1024), (23 / 128), (93 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (185 / 1024) globalCoverNode03522 globalCoverNode03527

theorem globalCoverNode03529 : (⟨(-1195 / 1024), (-2389 / 2048), (23 / 128), (369 / 2048)⟩ : Rectangle).Covered :=
  globalBox1770 globalRepelling0816

theorem globalCoverNode03530 : (⟨(-1195 / 1024), (-2389 / 2048), (369 / 2048), (185 / 1024)⟩ : Rectangle).Covered :=
  globalBox1771 globalRepelling0817

theorem globalCoverNode03531 : (⟨(-1195 / 1024), (-2389 / 2048), (23 / 128), (185 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (369 / 2048) globalCoverNode03529 globalCoverNode03530

theorem globalCoverNode03532 : (⟨(-2389 / 2048), (-597 / 512), (23 / 128), (369 / 2048)⟩ : Rectangle).Covered :=
  globalBox1772 globalRepelling0818

theorem globalCoverNode03533 : (⟨(-2389 / 2048), (-597 / 512), (369 / 2048), (185 / 1024)⟩ : Rectangle).Covered :=
  globalBox1773 globalRepelling0819

theorem globalCoverNode03534 : (⟨(-2389 / 2048), (-597 / 512), (23 / 128), (185 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (369 / 2048) globalCoverNode03532 globalCoverNode03533

theorem globalCoverNode03535 : (⟨(-1195 / 1024), (-597 / 512), (23 / 128), (185 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-2389 / 2048) globalCoverNode03531 globalCoverNode03534

theorem globalCoverNode03536 : (⟨(-1195 / 1024), (-2389 / 2048), (185 / 1024), (371 / 2048)⟩ : Rectangle).Covered :=
  globalBox1774 globalRepelling0820

theorem globalCoverNode03537 : (⟨(-1195 / 1024), (-2389 / 2048), (371 / 2048), (93 / 512)⟩ : Rectangle).Covered :=
  globalBox1775 globalRepelling0821

theorem globalCoverNode03538 : (⟨(-1195 / 1024), (-2389 / 2048), (185 / 1024), (93 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (371 / 2048) globalCoverNode03536 globalCoverNode03537

theorem globalCoverNode03539 : (⟨(-2389 / 2048), (-597 / 512), (185 / 1024), (371 / 2048)⟩ : Rectangle).Covered :=
  globalBox1776 globalRepelling0822

theorem globalCoverNode03540 : (⟨(-2389 / 2048), (-597 / 512), (371 / 2048), (93 / 512)⟩ : Rectangle).Covered :=
  globalBox1777 globalRepelling0823

theorem globalCoverNode03541 : (⟨(-2389 / 2048), (-597 / 512), (185 / 1024), (93 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (371 / 2048) globalCoverNode03539 globalCoverNode03540

theorem globalCoverNode03542 : (⟨(-1195 / 1024), (-597 / 512), (185 / 1024), (93 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-2389 / 2048) globalCoverNode03538 globalCoverNode03541

theorem globalCoverNode03543 : (⟨(-1195 / 1024), (-597 / 512), (23 / 128), (93 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (185 / 1024) globalCoverNode03535 globalCoverNode03542

theorem globalCoverNode03544 : (⟨(-299 / 256), (-597 / 512), (23 / 128), (93 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1195 / 1024) globalCoverNode03528 globalCoverNode03543

theorem globalCoverNode03545 : (⟨(-299 / 256), (-1195 / 1024), (93 / 512), (187 / 1024)⟩ : Rectangle).Covered :=
  globalBox1778 globalRepelling0824

theorem globalCoverNode03546 : (⟨(-299 / 256), (-1195 / 1024), (187 / 1024), (47 / 256)⟩ : Rectangle).Covered :=
  globalBox1779 globalRepelling0825

theorem globalCoverNode03547 : (⟨(-299 / 256), (-1195 / 1024), (93 / 512), (47 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (187 / 1024) globalCoverNode03545 globalCoverNode03546

theorem globalCoverNode03548 : (⟨(-1195 / 1024), (-597 / 512), (93 / 512), (187 / 1024)⟩ : Rectangle).Covered :=
  globalBox1780 globalRepelling0826

theorem globalCoverNode03549 : (⟨(-1195 / 1024), (-597 / 512), (187 / 1024), (47 / 256)⟩ : Rectangle).Covered :=
  globalBox1781 globalRepelling0827

theorem globalCoverNode03550 : (⟨(-1195 / 1024), (-597 / 512), (93 / 512), (47 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (187 / 1024) globalCoverNode03548 globalCoverNode03549

theorem globalCoverNode03551 : (⟨(-299 / 256), (-597 / 512), (93 / 512), (47 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1195 / 1024) globalCoverNode03547 globalCoverNode03550

theorem globalCoverNode03552 : (⟨(-299 / 256), (-597 / 512), (23 / 128), (47 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (93 / 512) globalCoverNode03544 globalCoverNode03551

theorem globalCoverNode03553 : (⟨(-597 / 512), (-2387 / 2048), (23 / 128), (369 / 2048)⟩ : Rectangle).Covered :=
  globalBox1782 globalRepelling0828

theorem globalCoverNode03554 : (⟨(-597 / 512), (-2387 / 2048), (369 / 2048), (185 / 1024)⟩ : Rectangle).Covered :=
  globalBox1783 globalRepelling0829

theorem globalCoverNode03555 : (⟨(-597 / 512), (-2387 / 2048), (23 / 128), (185 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (369 / 2048) globalCoverNode03553 globalCoverNode03554

theorem globalCoverNode03556 : (⟨(-2387 / 2048), (-1193 / 1024), (23 / 128), (369 / 2048)⟩ : Rectangle).Covered :=
  globalBox1784 globalRepelling0830

theorem globalCoverNode03557 : (⟨(-2387 / 2048), (-1193 / 1024), (369 / 2048), (185 / 1024)⟩ : Rectangle).Covered :=
  globalBox1785 globalRepelling0831

theorem globalCoverNode03558 : (⟨(-2387 / 2048), (-1193 / 1024), (23 / 128), (185 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (369 / 2048) globalCoverNode03556 globalCoverNode03557

theorem globalCoverNode03559 : (⟨(-597 / 512), (-1193 / 1024), (23 / 128), (185 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-2387 / 2048) globalCoverNode03555 globalCoverNode03558

theorem globalCoverNode03560 : (⟨(-597 / 512), (-1193 / 1024), (185 / 1024), (93 / 512)⟩ : Rectangle).Covered :=
  globalBox1786 globalRepelling0832

theorem globalCoverNode03561 : (⟨(-597 / 512), (-1193 / 1024), (23 / 128), (93 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (185 / 1024) globalCoverNode03559 globalCoverNode03560

theorem globalCoverNode03562 : (⟨(-1193 / 1024), (-2385 / 2048), (23 / 128), (369 / 2048)⟩ : Rectangle).Covered :=
  globalBox1787 globalRepelling0833

theorem globalCoverNode03563 : (⟨(-1193 / 1024), (-2385 / 2048), (369 / 2048), (185 / 1024)⟩ : Rectangle).Covered :=
  globalBox1788 globalRepelling0834

theorem globalCoverNode03564 : (⟨(-1193 / 1024), (-2385 / 2048), (23 / 128), (185 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (369 / 2048) globalCoverNode03562 globalCoverNode03563

theorem globalCoverNode03565 : (⟨(-2385 / 2048), (-149 / 128), (23 / 128), (369 / 2048)⟩ : Rectangle).Covered :=
  globalBox1789 globalRepelling0835

theorem globalCoverNode03566 : (⟨(-2385 / 2048), (-149 / 128), (369 / 2048), (185 / 1024)⟩ : Rectangle).Covered :=
  globalBox1790 globalRepelling0836

theorem globalCoverNode03567 : (⟨(-2385 / 2048), (-149 / 128), (23 / 128), (185 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (369 / 2048) globalCoverNode03565 globalCoverNode03566

theorem globalCoverNode03568 : (⟨(-1193 / 1024), (-149 / 128), (23 / 128), (185 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-2385 / 2048) globalCoverNode03564 globalCoverNode03567

theorem globalCoverNode03569 : (⟨(-1193 / 1024), (-149 / 128), (185 / 1024), (93 / 512)⟩ : Rectangle).Covered :=
  globalBox1791 globalRepelling0837

theorem globalCoverNode03570 : (⟨(-1193 / 1024), (-149 / 128), (23 / 128), (93 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (185 / 1024) globalCoverNode03568 globalCoverNode03569

theorem globalCoverNode03571 : (⟨(-597 / 512), (-149 / 128), (23 / 128), (93 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1193 / 1024) globalCoverNode03561 globalCoverNode03570

theorem globalCoverNode03572 : (⟨(-597 / 512), (-1193 / 1024), (93 / 512), (187 / 1024)⟩ : Rectangle).Covered :=
  globalBox1792 globalRepelling0838

theorem globalCoverNode03573 : (⟨(-597 / 512), (-1193 / 1024), (187 / 1024), (47 / 256)⟩ : Rectangle).Covered :=
  globalBox1793 globalRepelling0839

theorem globalCoverNode03574 : (⟨(-597 / 512), (-1193 / 1024), (93 / 512), (47 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (187 / 1024) globalCoverNode03572 globalCoverNode03573

theorem globalCoverNode03575 : (⟨(-1193 / 1024), (-149 / 128), (93 / 512), (187 / 1024)⟩ : Rectangle).Covered :=
  globalBox1794 globalRepelling0840

theorem globalCoverNode03576 : (⟨(-1193 / 1024), (-149 / 128), (187 / 1024), (47 / 256)⟩ : Rectangle).Covered :=
  globalBox1795 globalRepelling0841

theorem globalCoverNode03577 : (⟨(-1193 / 1024), (-149 / 128), (93 / 512), (47 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (187 / 1024) globalCoverNode03575 globalCoverNode03576

theorem globalCoverNode03578 : (⟨(-597 / 512), (-149 / 128), (93 / 512), (47 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1193 / 1024) globalCoverNode03574 globalCoverNode03577

theorem globalCoverNode03579 : (⟨(-597 / 512), (-149 / 128), (23 / 128), (47 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (93 / 512) globalCoverNode03571 globalCoverNode03578

theorem globalCoverNode03580 : (⟨(-299 / 256), (-149 / 128), (23 / 128), (47 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-597 / 512) globalCoverNode03552 globalCoverNode03579

theorem globalCoverNode03581 : (⟨(-299 / 256), (-149 / 128), (47 / 256), (3 / 16)⟩ : Rectangle).Covered :=
  globalBox1796 globalRepelling0842

theorem globalCoverNode03582 : (⟨(-299 / 256), (-149 / 128), (23 / 128), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (47 / 256) globalCoverNode03580 globalCoverNode03581

theorem globalCoverNode03583 : (⟨(-75 / 64), (-149 / 128), (23 / 128), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-299 / 256) globalCoverNode03521 globalCoverNode03582

end Submission.Obl.characteristic_ray_cover_second_quadrant.GlobalParameterCover
