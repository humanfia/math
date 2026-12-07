import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.RegionCover

open Submission.Obl.attachment_periodic_access_height
open Complex Set Filter Topology Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalParameterCover

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalBox3968 (h : IntegerParameterRepelling ⟨562500000000, 812500000000, 90156114605⟩) : (⟨(1 / 2), (5 / 8), (3 / 4), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3969 (h : IntegerParameterRepelling ⟨562500000000, 937500000000, 90156114605⟩) : (⟨(1 / 2), (5 / 8), (7 / 8), 1⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3970 (h : IntegerParameterRepelling ⟨687500000000, 812500000000, 90156114605⟩) : (⟨(5 / 8), (3 / 4), (3 / 4), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3971 (h : IntegerParameterRepelling ⟨687500000000, 937500000000, 90156114605⟩) : (⟨(5 / 8), (3 / 4), (7 / 8), 1⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3972 (h : IntegerParameterRepelling ⟨875000000000, 625000000000, 180312229206⟩) : (⟨(3 / 4), 1, (1 / 2), (3 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3973 (h : IntegerParameterRepelling ⟨875000000000, 875000000000, 180312229206⟩) : (⟨(3 / 4), 1, (3 / 4), 1⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

end Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalParameterCover
