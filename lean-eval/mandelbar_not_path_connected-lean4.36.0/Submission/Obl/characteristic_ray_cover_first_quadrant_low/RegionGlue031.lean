import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalBoxBatch031
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalRepellingBatch0231
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.RegionGlue030

open Submission.Obl.attachment_periodic_access_height
open Complex Set Filter Topology Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalParameterCover

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalCoverNode07936 : (⟨(5 / 8), (3 / 4), (3 / 4), 1⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7 / 8) globalCoverNode07934 globalCoverNode07935

theorem globalCoverNode07937 : (⟨(1 / 2), (3 / 4), (3 / 4), 1⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (5 / 8) globalCoverNode07933 globalCoverNode07936

theorem globalCoverNode07938 : (⟨(1 / 2), (3 / 4), (1 / 2), 1⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 4) globalCoverNode07930 globalCoverNode07937

theorem globalCoverNode07939 : (⟨(3 / 4), 1, (1 / 2), (3 / 4)⟩ : Rectangle).Covered :=
  globalBox3972 globalRepelling1850

theorem globalCoverNode07940 : (⟨(3 / 4), 1, (3 / 4), 1⟩ : Rectangle).Covered :=
  globalBox3973 globalRepelling1851

theorem globalCoverNode07941 : (⟨(3 / 4), 1, (1 / 2), 1⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 4) globalCoverNode07939 globalCoverNode07940

theorem globalCoverNode07942 : (⟨(1 / 2), 1, (1 / 2), 1⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (3 / 4) globalCoverNode07938 globalCoverNode07941

theorem globalCoverNode07943 : (⟨(1 / 2), 1, 0, 1⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 2) globalCoverNode07929 globalCoverNode07942

theorem globalCoverNode07944 : (⟨0, 1, 0, 1⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1 / 2) globalCoverNode07922 globalCoverNode07943

end Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalParameterCover
