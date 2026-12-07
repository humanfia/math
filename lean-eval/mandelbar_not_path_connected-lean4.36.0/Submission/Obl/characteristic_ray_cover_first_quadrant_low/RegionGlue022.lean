import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalBoxBatch022
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalBoxBatch023
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalEscapeBatch011
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalRepellingBatch0168
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalRepellingBatch0169
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalRepellingBatch0170

open Submission.Obl.attachment_periodic_access_height
open Complex Set Filter Topology Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalParameterCover

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalCoverNode05866 : (⟨0, (1 / 4), 0, (1 / 4)⟩ : Rectangle).Covered :=
  globalBox2934 globalRepelling1349

theorem globalCoverNode05867 : (⟨0, (1 / 8), (1 / 4), (3 / 8)⟩ : Rectangle).Covered :=
  globalBox2935 globalRepelling1350

theorem globalCoverNode05868 : (⟨0, (1 / 8), (3 / 8), (1 / 2)⟩ : Rectangle).Covered :=
  globalBox2936 globalRepelling1351

theorem globalCoverNode05869 : (⟨0, (1 / 8), (1 / 4), (1 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 8) globalCoverNode05867 globalCoverNode05868

theorem globalCoverNode05870 : (⟨(1 / 8), (1 / 4), (1 / 4), (3 / 8)⟩ : Rectangle).Covered :=
  globalBox2937 globalRepelling1352

theorem globalCoverNode05871 : (⟨(1 / 8), (1 / 4), (3 / 8), (1 / 2)⟩ : Rectangle).Covered :=
  globalBox2938 globalRepelling1353

theorem globalCoverNode05872 : (⟨(1 / 8), (1 / 4), (1 / 4), (1 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 8) globalCoverNode05870 globalCoverNode05871

theorem globalCoverNode05873 : (⟨0, (1 / 4), (1 / 4), (1 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1 / 8) globalCoverNode05869 globalCoverNode05872

theorem globalCoverNode05874 : (⟨0, (1 / 4), 0, (1 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 4) globalCoverNode05866 globalCoverNode05873

theorem globalCoverNode05875 : (⟨(1 / 4), (1 / 2), 0, (1 / 4)⟩ : Rectangle).Covered :=
  globalBox2939 globalRepelling1354

theorem globalCoverNode05876 : (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Rectangle).Covered :=
  globalBox2940 globalRepelling1355

theorem globalCoverNode05877 : (⟨(1 / 4), (1 / 2), 0, (1 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 4) globalCoverNode05875 globalCoverNode05876

theorem globalCoverNode05878 : (⟨0, (1 / 2), 0, (1 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1 / 4) globalCoverNode05874 globalCoverNode05877

theorem globalCoverNode05879 : (⟨0, (1 / 16), (1 / 2), (9 / 16)⟩ : Rectangle).Covered :=
  globalBox2941 globalRepelling1356

theorem globalCoverNode05880 : (⟨0, (1 / 16), (9 / 16), (5 / 8)⟩ : Rectangle).Covered :=
  globalBox2942 globalRepelling1357

theorem globalCoverNode05881 : (⟨0, (1 / 16), (1 / 2), (5 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (9 / 16) globalCoverNode05879 globalCoverNode05880

theorem globalCoverNode05882 : (⟨(1 / 16), (1 / 8), (1 / 2), (9 / 16)⟩ : Rectangle).Covered :=
  globalBox2943 globalRepelling1358

theorem globalCoverNode05883 : (⟨(1 / 16), (1 / 8), (9 / 16), (5 / 8)⟩ : Rectangle).Covered :=
  globalBox2944 globalRepelling1359

theorem globalCoverNode05884 : (⟨(1 / 16), (1 / 8), (1 / 2), (5 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (9 / 16) globalCoverNode05882 globalCoverNode05883

theorem globalCoverNode05885 : (⟨0, (1 / 8), (1 / 2), (5 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1 / 16) globalCoverNode05881 globalCoverNode05884

theorem globalCoverNode05886 : (⟨0, (1 / 16), (5 / 8), (11 / 16)⟩ : Rectangle).Covered :=
  globalBox2945 globalRepelling1360

theorem globalCoverNode05887 : (⟨0, (1 / 32), (11 / 16), (3 / 4)⟩ : Rectangle).Covered :=
  globalBox2946 globalEscape1477

end Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalParameterCover
