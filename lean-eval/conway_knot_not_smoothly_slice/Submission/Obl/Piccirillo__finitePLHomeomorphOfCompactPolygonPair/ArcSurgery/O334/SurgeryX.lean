
import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.ArcData
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Basic
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Candidates
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Immersion
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.NormalCrossings
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.RoundModel
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.SX.Charts
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.SX.Collision
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.SX.Facts
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.TubeData

noncomputable section

open _root_.Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl


section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
open Set Topology
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]
variable {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.continuous_eXFun, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SurgeryX.lean:24-26, lib 73afa41051ce.
theorem continuous_eXFun (ad : ArcData d) (T : TubeData q ρ d ad) {ε : ℝ} (hε : 0 < ε)
    (hεr : 4 * ε < T.r) : Continuous (tubeRound T ε 1 1 ∘ e0X ad) :=
  SX.continuous_tubeRound_e0X ad T hε hεr

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.eX, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SurgeryX.lean:28-31, lib 73afa41051ce.
/-- Candidate `X`, rounded. -/
noncomputable def eX (ad : ArcData d) (T : TubeData q ρ d ad) {ε : ℝ} (hε : 0 < ε)
    (hεr : 4 * ε < T.r) : C(Disk, Y) :=
  ⟨tubeRound T ε 1 1 ∘ e0X ad, continuous_eXFun ad T hε hεr⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
end

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
open Set Topology
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]
variable {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)}
variable (hq : IsLocalHomeomorph q) (hρ : ContDiff ℝ (↑(⊤ : ENat)) ρ) (hd : GoodImmersion q ρ d) (hn : NormalCrossings q ρ d) (ad : ArcData d) (T : TubeData q ρ d ad) {ε : ℝ} (hε : 0 < ε) (hεr : 4 * ε < T.r)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.eX_goodImmersion, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SurgeryX.lean:38-40, lib 73afa41051ce.
include hq hρ hd hn in
theorem eX_goodImmersion (hess : Essential q ρ (e0X ad)) :
    GoodImmersion q ρ (eX ad T hε hεr) :=
  SX.goodImmersion_eX ad T hq hd hn hε hεr (fun _ => rfl) hess

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.eX_normalCrossings, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SurgeryX.lean:43-44, lib 73afa41051ce.
include hq hρ hd hn in
theorem eX_normalCrossings : NormalCrossings q ρ (eX ad T hε hεr) :=
  SX.normalCrossings_eX ad T hq hd hn hε hεr (fun _ => rfl)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.eX_complexity_lt, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SurgeryX.lean:47-48, lib 73afa41051ce.
include hq hρ hd hn in
theorem eX_complexity_lt : diagramComplexity (eX ad T hε hεr) < diagramComplexity d :=
  SX.complexity_eX_lt ad T hq hd hn hε hεr (fun _ => rfl)

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
end

end
