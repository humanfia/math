import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalBoxBatch044
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalEscapeBatch022
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalRepellingBatch0325

open Submission.Obl.attachment_periodic_access_height
open Complex Set Filter Topology Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalParameterCover

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalCoverNode11351 : (⟨1, (5 / 4), 0, (1 / 4)⟩ : Rectangle).Covered :=
  globalBox5677 globalEscape2907

theorem globalCoverNode11352 : (⟨1, (5 / 4), (1 / 4), (1 / 2)⟩ : Rectangle).Covered :=
  globalBox5678 globalEscape2908

theorem globalCoverNode11353 : (⟨1, (5 / 4), 0, (1 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 4) globalCoverNode11351 globalCoverNode11352

theorem globalCoverNode11354 : (⟨(5 / 4), (3 / 2), 0, (1 / 2)⟩ : Rectangle).Covered :=
  globalBox5679 globalEscape2909

theorem globalCoverNode11355 : (⟨1, (3 / 2), 0, (1 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (5 / 4) globalCoverNode11353 globalCoverNode11354

theorem globalCoverNode11356 : (⟨1, (5 / 4), (1 / 2), (3 / 4)⟩ : Rectangle).Covered :=
  globalBox5680 globalEscape2910

theorem globalCoverNode11357 : (⟨1, (5 / 4), (3 / 4), 1⟩ : Rectangle).Covered :=
  globalBox5681 globalRepelling2605

theorem globalCoverNode11358 : (⟨1, (5 / 4), (1 / 2), 1⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 4) globalCoverNode11356 globalCoverNode11357

theorem globalCoverNode11359 : (⟨(5 / 4), (3 / 2), (1 / 2), (3 / 4)⟩ : Rectangle).Covered :=
  globalBox5682 globalEscape2911

theorem globalCoverNode11360 : (⟨(5 / 4), (3 / 2), (3 / 4), 1⟩ : Rectangle).Covered :=
  globalBox5683 globalEscape2912

theorem globalCoverNode11361 : (⟨(5 / 4), (3 / 2), (1 / 2), 1⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 4) globalCoverNode11359 globalCoverNode11360

theorem globalCoverNode11362 : (⟨1, (3 / 2), (1 / 2), 1⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (5 / 4) globalCoverNode11358 globalCoverNode11361

theorem globalCoverNode11363 : (⟨1, (3 / 2), 0, 1⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 2) globalCoverNode11355 globalCoverNode11362

theorem globalCoverNode11364 : (⟨(3 / 2), 2, 0, (1 / 2)⟩ : Rectangle).Covered :=
  globalBox5684 globalEscape2913

theorem globalCoverNode11365 : (⟨(3 / 2), 2, (1 / 2), 1⟩ : Rectangle).Covered :=
  globalBox5685 globalEscape2914

theorem globalCoverNode11366 : (⟨(3 / 2), 2, 0, 1⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 2) globalCoverNode11364 globalCoverNode11365

theorem globalCoverNode11367 : (⟨1, 2, 0, 1⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (3 / 2) globalCoverNode11363 globalCoverNode11366

end Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalParameterCover
