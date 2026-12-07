import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_first_quadrant_high.RegionCoverGlue026

namespace Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalParameterCover

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalCoverNode11419 : (⟨(9 / 8), (19 / 16), (13 / 8), (7 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (27 / 16) globalCoverNode11417 globalCoverNode11418

theorem globalCoverNode11420 : (⟨(19 / 16), (5 / 4), (13 / 8), (7 / 4)⟩ : Rectangle).Covered :=
  globalBox5714

theorem globalCoverNode11421 : (⟨(9 / 8), (5 / 4), (13 / 8), (7 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (19 / 16) globalCoverNode11419 globalCoverNode11420

theorem globalCoverNode11422 : (⟨(9 / 8), (5 / 4), (3 / 2), (7 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (13 / 8) globalCoverNode11416 globalCoverNode11421

theorem globalCoverNode11423 : (⟨1, (5 / 4), (3 / 2), (7 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (9 / 8) globalCoverNode11411 globalCoverNode11422

theorem globalCoverNode11424 : (⟨1, (5 / 4), (7 / 4), 2⟩ : Rectangle).Covered :=
  globalBox5715

theorem globalCoverNode11425 : (⟨1, (5 / 4), (3 / 2), 2⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7 / 4) globalCoverNode11423 globalCoverNode11424

theorem globalCoverNode11426 : (⟨(5 / 4), (11 / 8), (3 / 2), (13 / 8)⟩ : Rectangle).Covered :=
  globalBox5716 globalEscape2936

theorem globalCoverNode11427 : (⟨(5 / 4), (11 / 8), (13 / 8), (7 / 4)⟩ : Rectangle).Covered :=
  globalBox5717

theorem globalCoverNode11428 : (⟨(5 / 4), (11 / 8), (3 / 2), (7 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (13 / 8) globalCoverNode11426 globalCoverNode11427

theorem globalCoverNode11429 : (⟨(11 / 8), (3 / 2), (3 / 2), (7 / 4)⟩ : Rectangle).Covered :=
  globalBox5718

theorem globalCoverNode11430 : (⟨(5 / 4), (3 / 2), (3 / 2), (7 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (11 / 8) globalCoverNode11428 globalCoverNode11429

theorem globalCoverNode11431 : (⟨(5 / 4), (3 / 2), (7 / 4), 2⟩ : Rectangle).Covered :=
  globalBox5719

theorem globalCoverNode11432 : (⟨(5 / 4), (3 / 2), (3 / 2), 2⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7 / 4) globalCoverNode11430 globalCoverNode11431

theorem globalCoverNode11433 : (⟨1, (3 / 2), (3 / 2), 2⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (5 / 4) globalCoverNode11425 globalCoverNode11432

theorem globalCoverNode11434 : (⟨1, (3 / 2), 1, 2⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 2) globalCoverNode11392 globalCoverNode11433

theorem globalCoverNode11435 : (⟨(3 / 2), 2, 1, (3 / 2)⟩ : Rectangle).Covered :=
  globalBox5720 globalEscape2937

theorem globalCoverNode11436 : (⟨(3 / 2), 2, (3 / 2), 2⟩ : Rectangle).Covered :=
  globalBox5721

theorem globalCoverNode11437 : (⟨(3 / 2), 2, 1, 2⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 2) globalCoverNode11435 globalCoverNode11436

theorem globalCoverNode11438 : (⟨1, 2, 1, 2⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (3 / 2) globalCoverNode11434 globalCoverNode11437

end Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalParameterCover
