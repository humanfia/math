import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_first_quadrant_high.RegionCoverGlue011

namespace Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalParameterCover

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalCoverNode09481 : (⟨(7 / 8), (57 / 64), (95 / 64), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (113 / 128) globalCoverNode09477 globalCoverNode09480

theorem globalCoverNode09482 : (⟨(7 / 8), (57 / 64), (47 / 32), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (95 / 64) globalCoverNode09474 globalCoverNode09481

theorem globalCoverNode09483 : (⟨(57 / 64), (229 / 256), (47 / 32), (377 / 256)⟩ : Rectangle).Covered :=
  globalBox4747 globalEscape2371

theorem globalCoverNode09484 : (⟨(57 / 64), (229 / 256), (377 / 256), (189 / 128)⟩ : Rectangle).Covered :=
  globalBox4748 globalRepelling2230

theorem globalCoverNode09485 : (⟨(57 / 64), (229 / 256), (47 / 32), (189 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (377 / 256) globalCoverNode09483 globalCoverNode09484

theorem globalCoverNode09486 : (⟨(229 / 256), (115 / 128), (47 / 32), (377 / 256)⟩ : Rectangle).Covered :=
  globalBox4749 globalEscape2372

theorem globalCoverNode09487 : (⟨(229 / 256), (459 / 512), (377 / 256), (189 / 128)⟩ : Rectangle).Covered :=
  globalBox4750 globalEscape2373

theorem globalCoverNode09488 : (⟨(459 / 512), (115 / 128), (377 / 256), (189 / 128)⟩ : Rectangle).Covered :=
  globalBox4751 globalEscape2374

theorem globalCoverNode09489 : (⟨(229 / 256), (115 / 128), (377 / 256), (189 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (459 / 512) globalCoverNode09487 globalCoverNode09488

theorem globalCoverNode09490 : (⟨(229 / 256), (115 / 128), (47 / 32), (189 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (377 / 256) globalCoverNode09486 globalCoverNode09489

theorem globalCoverNode09491 : (⟨(57 / 64), (115 / 128), (47 / 32), (189 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (229 / 256) globalCoverNode09485 globalCoverNode09490

theorem globalCoverNode09492 : (⟨(57 / 64), (457 / 512), (189 / 128), (757 / 512)⟩ : Rectangle).Covered :=
  globalBox4752 globalEscape2375

theorem globalCoverNode09493 : (⟨(57 / 64), (457 / 512), (757 / 512), (379 / 256)⟩ : Rectangle).Covered :=
  globalBox4753 globalEscape2376

theorem globalCoverNode09494 : (⟨(57 / 64), (457 / 512), (189 / 128), (379 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (757 / 512) globalCoverNode09492 globalCoverNode09493

theorem globalCoverNode09495 : (⟨(457 / 512), (229 / 256), (189 / 128), (757 / 512)⟩ : Rectangle).Covered :=
  globalBox4754 globalEscape2377

theorem globalCoverNode09496 : (⟨(457 / 512), (229 / 256), (757 / 512), (379 / 256)⟩ : Rectangle).Covered :=
  globalBox4755 globalEscape2378

theorem globalCoverNode09497 : (⟨(457 / 512), (229 / 256), (189 / 128), (379 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (757 / 512) globalCoverNode09495 globalCoverNode09496

theorem globalCoverNode09498 : (⟨(57 / 64), (229 / 256), (189 / 128), (379 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (457 / 512) globalCoverNode09494 globalCoverNode09497

theorem globalCoverNode09499 : (⟨(57 / 64), (457 / 512), (379 / 256), (759 / 512)⟩ : Rectangle).Covered :=
  globalBox4756 globalRepelling2231

theorem globalCoverNode09500 : (⟨(57 / 64), (457 / 512), (759 / 512), (95 / 64)⟩ : Rectangle).Covered :=
  globalBox4757 globalRepelling2232

theorem globalCoverNode09501 : (⟨(57 / 64), (457 / 512), (379 / 256), (95 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (759 / 512) globalCoverNode09499 globalCoverNode09500

theorem globalCoverNode09502 : (⟨(457 / 512), (229 / 256), (379 / 256), (759 / 512)⟩ : Rectangle).Covered :=
  globalBox4758 globalEscape2379

theorem globalCoverNode09503 : (⟨(457 / 512), (229 / 256), (759 / 512), (95 / 64)⟩ : Rectangle).Covered :=
  globalBox4759 globalRepelling2233

theorem globalCoverNode09504 : (⟨(457 / 512), (229 / 256), (379 / 256), (95 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (759 / 512) globalCoverNode09502 globalCoverNode09503

theorem globalCoverNode09505 : (⟨(57 / 64), (229 / 256), (379 / 256), (95 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (457 / 512) globalCoverNode09501 globalCoverNode09504

theorem globalCoverNode09506 : (⟨(57 / 64), (229 / 256), (189 / 128), (95 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (379 / 256) globalCoverNode09498 globalCoverNode09505

theorem globalCoverNode09507 : (⟨(229 / 256), (459 / 512), (189 / 128), (757 / 512)⟩ : Rectangle).Covered :=
  globalBox4760 globalEscape2380

theorem globalCoverNode09508 : (⟨(229 / 256), (459 / 512), (757 / 512), (379 / 256)⟩ : Rectangle).Covered :=
  globalBox4761 globalEscape2381

theorem globalCoverNode09509 : (⟨(229 / 256), (459 / 512), (189 / 128), (379 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (757 / 512) globalCoverNode09507 globalCoverNode09508

theorem globalCoverNode09510 : (⟨(459 / 512), (115 / 128), (189 / 128), (757 / 512)⟩ : Rectangle).Covered :=
  globalBox4762 globalEscape2382

theorem globalCoverNode09511 : (⟨(459 / 512), (115 / 128), (757 / 512), (379 / 256)⟩ : Rectangle).Covered :=
  globalBox4763 globalEscape2383

theorem globalCoverNode09512 : (⟨(459 / 512), (115 / 128), (189 / 128), (379 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (757 / 512) globalCoverNode09510 globalCoverNode09511

theorem globalCoverNode09513 : (⟨(229 / 256), (115 / 128), (189 / 128), (379 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (459 / 512) globalCoverNode09509 globalCoverNode09512

theorem globalCoverNode09514 : (⟨(229 / 256), (459 / 512), (379 / 256), (759 / 512)⟩ : Rectangle).Covered :=
  globalBox4764 globalEscape2384

theorem globalCoverNode09515 : (⟨(229 / 256), (917 / 1024), (759 / 512), (95 / 64)⟩ : Rectangle).Covered :=
  globalBox4765 globalEscape2385

theorem globalCoverNode09516 : (⟨(917 / 1024), (459 / 512), (759 / 512), (95 / 64)⟩ : Rectangle).Covered :=
  globalBox4766 globalEscape2386

theorem globalCoverNode09517 : (⟨(229 / 256), (459 / 512), (759 / 512), (95 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (917 / 1024) globalCoverNode09515 globalCoverNode09516

theorem globalCoverNode09518 : (⟨(229 / 256), (459 / 512), (379 / 256), (95 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (759 / 512) globalCoverNode09514 globalCoverNode09517

theorem globalCoverNode09519 : (⟨(459 / 512), (115 / 128), (379 / 256), (759 / 512)⟩ : Rectangle).Covered :=
  globalBox4767 globalEscape2387

theorem globalCoverNode09520 : (⟨(459 / 512), (115 / 128), (759 / 512), (95 / 64)⟩ : Rectangle).Covered :=
  globalBox4768 globalEscape2388

theorem globalCoverNode09521 : (⟨(459 / 512), (115 / 128), (379 / 256), (95 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (759 / 512) globalCoverNode09519 globalCoverNode09520

theorem globalCoverNode09522 : (⟨(229 / 256), (115 / 128), (379 / 256), (95 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (459 / 512) globalCoverNode09518 globalCoverNode09521

theorem globalCoverNode09523 : (⟨(229 / 256), (115 / 128), (189 / 128), (95 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (379 / 256) globalCoverNode09513 globalCoverNode09522

theorem globalCoverNode09524 : (⟨(57 / 64), (115 / 128), (189 / 128), (95 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (229 / 256) globalCoverNode09506 globalCoverNode09523

theorem globalCoverNode09525 : (⟨(57 / 64), (115 / 128), (47 / 32), (95 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (189 / 128) globalCoverNode09491 globalCoverNode09524

theorem globalCoverNode09526 : (⟨(115 / 128), (231 / 256), (47 / 32), (377 / 256)⟩ : Rectangle).Covered :=
  globalBox4769 globalEscape2389

theorem globalCoverNode09527 : (⟨(115 / 128), (231 / 256), (377 / 256), (189 / 128)⟩ : Rectangle).Covered :=
  globalBox4770 globalEscape2390

theorem globalCoverNode09528 : (⟨(115 / 128), (231 / 256), (47 / 32), (189 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (377 / 256) globalCoverNode09526 globalCoverNode09527

theorem globalCoverNode09529 : (⟨(231 / 256), (29 / 32), (47 / 32), (377 / 256)⟩ : Rectangle).Covered :=
  globalBox4771 globalEscape2391

theorem globalCoverNode09530 : (⟨(231 / 256), (29 / 32), (377 / 256), (189 / 128)⟩ : Rectangle).Covered :=
  globalBox4772 globalEscape2392

theorem globalCoverNode09531 : (⟨(231 / 256), (29 / 32), (47 / 32), (189 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (377 / 256) globalCoverNode09529 globalCoverNode09530

theorem globalCoverNode09532 : (⟨(115 / 128), (29 / 32), (47 / 32), (189 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (231 / 256) globalCoverNode09528 globalCoverNode09531

theorem globalCoverNode09533 : (⟨(115 / 128), (461 / 512), (189 / 128), (757 / 512)⟩ : Rectangle).Covered :=
  globalBox4773 globalEscape2393

theorem globalCoverNode09534 : (⟨(115 / 128), (461 / 512), (757 / 512), (379 / 256)⟩ : Rectangle).Covered :=
  globalBox4774 globalEscape2394

theorem globalCoverNode09535 : (⟨(115 / 128), (461 / 512), (189 / 128), (379 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (757 / 512) globalCoverNode09533 globalCoverNode09534

theorem globalCoverNode09536 : (⟨(461 / 512), (231 / 256), (189 / 128), (379 / 256)⟩ : Rectangle).Covered :=
  globalBox4775 globalEscape2395

theorem globalCoverNode09537 : (⟨(115 / 128), (231 / 256), (189 / 128), (379 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (461 / 512) globalCoverNode09535 globalCoverNode09536

theorem globalCoverNode09538 : (⟨(115 / 128), (461 / 512), (379 / 256), (759 / 512)⟩ : Rectangle).Covered :=
  globalBox4776 globalEscape2396

theorem globalCoverNode09539 : (⟨(115 / 128), (461 / 512), (759 / 512), (95 / 64)⟩ : Rectangle).Covered :=
  globalBox4777 globalEscape2397

theorem globalCoverNode09540 : (⟨(115 / 128), (461 / 512), (379 / 256), (95 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (759 / 512) globalCoverNode09538 globalCoverNode09539

theorem globalCoverNode09541 : (⟨(461 / 512), (231 / 256), (379 / 256), (759 / 512)⟩ : Rectangle).Covered :=
  globalBox4778 globalEscape2398

theorem globalCoverNode09542 : (⟨(461 / 512), (231 / 256), (759 / 512), (95 / 64)⟩ : Rectangle).Covered :=
  globalBox4779 globalEscape2399

theorem globalCoverNode09543 : (⟨(461 / 512), (231 / 256), (379 / 256), (95 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (759 / 512) globalCoverNode09541 globalCoverNode09542

theorem globalCoverNode09544 : (⟨(115 / 128), (231 / 256), (379 / 256), (95 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (461 / 512) globalCoverNode09540 globalCoverNode09543

theorem globalCoverNode09545 : (⟨(115 / 128), (231 / 256), (189 / 128), (95 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (379 / 256) globalCoverNode09537 globalCoverNode09544

theorem globalCoverNode09546 : (⟨(231 / 256), (29 / 32), (189 / 128), (379 / 256)⟩ : Rectangle).Covered :=
  globalBox4780 globalRepelling2234

theorem globalCoverNode09547 : (⟨(231 / 256), (29 / 32), (379 / 256), (95 / 64)⟩ : Rectangle).Covered :=
  globalBox4781 globalRepelling2235

theorem globalCoverNode09548 : (⟨(231 / 256), (29 / 32), (189 / 128), (95 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (379 / 256) globalCoverNode09546 globalCoverNode09547

theorem globalCoverNode09549 : (⟨(115 / 128), (29 / 32), (189 / 128), (95 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (231 / 256) globalCoverNode09545 globalCoverNode09548

theorem globalCoverNode09550 : (⟨(115 / 128), (29 / 32), (47 / 32), (95 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (189 / 128) globalCoverNode09532 globalCoverNode09549

theorem globalCoverNode09551 : (⟨(57 / 64), (29 / 32), (47 / 32), (95 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (115 / 128) globalCoverNode09525 globalCoverNode09550

theorem globalCoverNode09552 : (⟨(57 / 64), (457 / 512), (95 / 64), (761 / 512)⟩ : Rectangle).Covered :=
  globalBox4782 globalRepelling2236

theorem globalCoverNode09553 : (⟨(57 / 64), (457 / 512), (761 / 512), (381 / 256)⟩ : Rectangle).Covered :=
  globalBox4783 globalRepelling2237

theorem globalCoverNode09554 : (⟨(57 / 64), (457 / 512), (95 / 64), (381 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (761 / 512) globalCoverNode09552 globalCoverNode09553

theorem globalCoverNode09555 : (⟨(457 / 512), (229 / 256), (95 / 64), (761 / 512)⟩ : Rectangle).Covered :=
  globalBox4784 globalRepelling2238

theorem globalCoverNode09556 : (⟨(457 / 512), (229 / 256), (761 / 512), (381 / 256)⟩ : Rectangle).Covered :=
  globalBox4785 globalRepelling2239

theorem globalCoverNode09557 : (⟨(457 / 512), (229 / 256), (95 / 64), (381 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (761 / 512) globalCoverNode09555 globalCoverNode09556

theorem globalCoverNode09558 : (⟨(57 / 64), (229 / 256), (95 / 64), (381 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (457 / 512) globalCoverNode09554 globalCoverNode09557

theorem globalCoverNode09559 : (⟨(57 / 64), (457 / 512), (381 / 256), (763 / 512)⟩ : Rectangle).Covered :=
  globalBox4786 globalRepelling2240

theorem globalCoverNode09560 : (⟨(57 / 64), (457 / 512), (763 / 512), (191 / 128)⟩ : Rectangle).Covered :=
  globalBox4787 globalRepelling2241

theorem globalCoverNode09561 : (⟨(57 / 64), (457 / 512), (381 / 256), (191 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (763 / 512) globalCoverNode09559 globalCoverNode09560

theorem globalCoverNode09562 : (⟨(457 / 512), (229 / 256), (381 / 256), (763 / 512)⟩ : Rectangle).Covered :=
  globalBox4788 globalRepelling2242

theorem globalCoverNode09563 : (⟨(457 / 512), (229 / 256), (763 / 512), (191 / 128)⟩ : Rectangle).Covered :=
  globalBox4789 globalRepelling2243

theorem globalCoverNode09564 : (⟨(457 / 512), (229 / 256), (381 / 256), (191 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (763 / 512) globalCoverNode09562 globalCoverNode09563

theorem globalCoverNode09565 : (⟨(57 / 64), (229 / 256), (381 / 256), (191 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (457 / 512) globalCoverNode09561 globalCoverNode09564

theorem globalCoverNode09566 : (⟨(57 / 64), (229 / 256), (95 / 64), (191 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (381 / 256) globalCoverNode09558 globalCoverNode09565

theorem globalCoverNode09567 : (⟨(229 / 256), (917 / 1024), (95 / 64), (761 / 512)⟩ : Rectangle).Covered :=
  globalBox4790 globalEscape2400

theorem globalCoverNode09568 : (⟨(917 / 1024), (459 / 512), (95 / 64), (1521 / 1024)⟩ : Rectangle).Covered :=
  globalBox4791 globalEscape2401

theorem globalCoverNode09569 : (⟨(917 / 1024), (459 / 512), (1521 / 1024), (761 / 512)⟩ : Rectangle).Covered :=
  globalBox4792 globalEscape2402

theorem globalCoverNode09570 : (⟨(917 / 1024), (459 / 512), (95 / 64), (761 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1521 / 1024) globalCoverNode09568 globalCoverNode09569

theorem globalCoverNode09571 : (⟨(229 / 256), (459 / 512), (95 / 64), (761 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (917 / 1024) globalCoverNode09567 globalCoverNode09570

theorem globalCoverNode09572 : (⟨(229 / 256), (917 / 1024), (761 / 512), (1523 / 1024)⟩ : Rectangle).Covered :=
  globalBox4793 globalEscape2403

theorem globalCoverNode09573 : (⟨(229 / 256), (917 / 1024), (1523 / 1024), (381 / 256)⟩ : Rectangle).Covered :=
  globalBox4794 globalEscape2404

theorem globalCoverNode09574 : (⟨(229 / 256), (917 / 1024), (761 / 512), (381 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1523 / 1024) globalCoverNode09572 globalCoverNode09573

theorem globalCoverNode09575 : (⟨(917 / 1024), (459 / 512), (761 / 512), (1523 / 1024)⟩ : Rectangle).Covered :=
  globalBox4795 globalEscape2405

theorem globalCoverNode09576 : (⟨(917 / 1024), (459 / 512), (1523 / 1024), (381 / 256)⟩ : Rectangle).Covered :=
  globalBox4796 globalEscape2406

theorem globalCoverNode09577 : (⟨(917 / 1024), (459 / 512), (761 / 512), (381 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1523 / 1024) globalCoverNode09575 globalCoverNode09576

theorem globalCoverNode09578 : (⟨(229 / 256), (459 / 512), (761 / 512), (381 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (917 / 1024) globalCoverNode09574 globalCoverNode09577

theorem globalCoverNode09579 : (⟨(229 / 256), (459 / 512), (95 / 64), (381 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (761 / 512) globalCoverNode09571 globalCoverNode09578

theorem globalCoverNode09580 : (⟨(459 / 512), (919 / 1024), (95 / 64), (761 / 512)⟩ : Rectangle).Covered :=
  globalBox4797 globalEscape2407

theorem globalCoverNode09581 : (⟨(919 / 1024), (115 / 128), (95 / 64), (761 / 512)⟩ : Rectangle).Covered :=
  globalBox4798 globalEscape2408

theorem globalCoverNode09582 : (⟨(459 / 512), (115 / 128), (95 / 64), (761 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (919 / 1024) globalCoverNode09580 globalCoverNode09581

theorem globalCoverNode09583 : (⟨(459 / 512), (919 / 1024), (761 / 512), (1523 / 1024)⟩ : Rectangle).Covered :=
  globalBox4799 globalEscape2409

theorem globalCoverNode09584 : (⟨(459 / 512), (919 / 1024), (1523 / 1024), (381 / 256)⟩ : Rectangle).Covered :=
  globalBox4800 globalEscape2410

theorem globalCoverNode09585 : (⟨(459 / 512), (919 / 1024), (761 / 512), (381 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1523 / 1024) globalCoverNode09583 globalCoverNode09584

theorem globalCoverNode09586 : (⟨(919 / 1024), (115 / 128), (761 / 512), (1523 / 1024)⟩ : Rectangle).Covered :=
  globalBox4801 globalEscape2411

theorem globalCoverNode09587 : (⟨(919 / 1024), (115 / 128), (1523 / 1024), (381 / 256)⟩ : Rectangle).Covered :=
  globalBox4802 globalEscape2412

theorem globalCoverNode09588 : (⟨(919 / 1024), (115 / 128), (761 / 512), (381 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1523 / 1024) globalCoverNode09586 globalCoverNode09587

theorem globalCoverNode09589 : (⟨(459 / 512), (115 / 128), (761 / 512), (381 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (919 / 1024) globalCoverNode09585 globalCoverNode09588

theorem globalCoverNode09590 : (⟨(459 / 512), (115 / 128), (95 / 64), (381 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (761 / 512) globalCoverNode09582 globalCoverNode09589

theorem globalCoverNode09591 : (⟨(229 / 256), (115 / 128), (95 / 64), (381 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (459 / 512) globalCoverNode09579 globalCoverNode09590

theorem globalCoverNode09592 : (⟨(229 / 256), (917 / 1024), (381 / 256), (1525 / 1024)⟩ : Rectangle).Covered :=
  globalBox4803 globalEscape2413

theorem globalCoverNode09593 : (⟨(229 / 256), (917 / 1024), (1525 / 1024), (763 / 512)⟩ : Rectangle).Covered :=
  globalBox4804 globalEscape2414

theorem globalCoverNode09594 : (⟨(229 / 256), (917 / 1024), (381 / 256), (763 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1525 / 1024) globalCoverNode09592 globalCoverNode09593

theorem globalCoverNode09595 : (⟨(917 / 1024), (459 / 512), (381 / 256), (1525 / 1024)⟩ : Rectangle).Covered :=
  globalBox4805 globalEscape2415

theorem globalCoverNode09596 : (⟨(917 / 1024), (459 / 512), (1525 / 1024), (763 / 512)⟩ : Rectangle).Covered :=
  globalBox4806 globalEscape2416

theorem globalCoverNode09597 : (⟨(917 / 1024), (459 / 512), (381 / 256), (763 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1525 / 1024) globalCoverNode09595 globalCoverNode09596

theorem globalCoverNode09598 : (⟨(229 / 256), (459 / 512), (381 / 256), (763 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (917 / 1024) globalCoverNode09594 globalCoverNode09597

theorem globalCoverNode09599 : (⟨(229 / 256), (917 / 1024), (763 / 512), (1527 / 1024)⟩ : Rectangle).Covered :=
  globalBox4807 globalEscape2417

theorem globalCoverNode09600 : (⟨(229 / 256), (917 / 1024), (1527 / 1024), (191 / 128)⟩ : Rectangle).Covered :=
  globalBox4808 globalEscape2418

theorem globalCoverNode09601 : (⟨(229 / 256), (917 / 1024), (763 / 512), (191 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1527 / 1024) globalCoverNode09599 globalCoverNode09600

theorem globalCoverNode09602 : (⟨(917 / 1024), (459 / 512), (763 / 512), (1527 / 1024)⟩ : Rectangle).Covered :=
  globalBox4809 globalEscape2419

theorem globalCoverNode09603 : (⟨(917 / 1024), (1835 / 2048), (1527 / 1024), (191 / 128)⟩ : Rectangle).Covered :=
  globalBox4810 globalEscape2420

theorem globalCoverNode09604 : (⟨(1835 / 2048), (459 / 512), (1527 / 1024), (191 / 128)⟩ : Rectangle).Covered :=
  globalBox4811 globalEscape2421

theorem globalCoverNode09605 : (⟨(917 / 1024), (459 / 512), (1527 / 1024), (191 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1835 / 2048) globalCoverNode09603 globalCoverNode09604

theorem globalCoverNode09606 : (⟨(917 / 1024), (459 / 512), (763 / 512), (191 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1527 / 1024) globalCoverNode09602 globalCoverNode09605

theorem globalCoverNode09607 : (⟨(229 / 256), (459 / 512), (763 / 512), (191 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (917 / 1024) globalCoverNode09601 globalCoverNode09606

theorem globalCoverNode09608 : (⟨(229 / 256), (459 / 512), (381 / 256), (191 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (763 / 512) globalCoverNode09598 globalCoverNode09607

end Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalParameterCover
