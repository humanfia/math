import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.RegionCover

open Submission.Obl.attachment_periodic_access_height
open Complex Set Filter Topology Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalParameterCover

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalBox2934 (h : IntegerParameterRepelling ⟨125000000000, 125000000000, 180312229206⟩) : (⟨0, (1 / 4), 0, (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2935 (h : IntegerParameterRepelling ⟨62500000000, 312500000000, 90156114605⟩) : (⟨0, (1 / 8), (1 / 4), (3 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2936 (h : IntegerParameterRepelling ⟨62500000000, 437500000000, 90156114605⟩) : (⟨0, (1 / 8), (3 / 8), (1 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2937 (h : IntegerParameterRepelling ⟨187500000000, 312500000000, 90156114605⟩) : (⟨(1 / 8), (1 / 4), (1 / 4), (3 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2938 (h : IntegerParameterRepelling ⟨187500000000, 437500000000, 90156114605⟩) : (⟨(1 / 8), (1 / 4), (3 / 8), (1 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2939 (h : IntegerParameterRepelling ⟨375000000000, 125000000000, 180312229206⟩) : (⟨(1 / 4), (1 / 2), 0, (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2940 (h : IntegerParameterRepelling ⟨375000000000, 375000000000, 180312229206⟩) : (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2941 (h : IntegerParameterRepelling ⟨31250000000, 531250000000, 45078057304⟩) : (⟨0, (1 / 16), (1 / 2), (9 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2942 (h : IntegerParameterRepelling ⟨31250000000, 593750000000, 45078057304⟩) : (⟨0, (1 / 16), (9 / 16), (5 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2943 (h : IntegerParameterRepelling ⟨93750000000, 531250000000, 45078057304⟩) : (⟨(1 / 16), (1 / 8), (1 / 2), (9 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

end Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalParameterCover
