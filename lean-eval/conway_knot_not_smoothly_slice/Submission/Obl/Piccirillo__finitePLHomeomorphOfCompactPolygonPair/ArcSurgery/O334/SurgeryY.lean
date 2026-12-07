
import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.ArcData
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Basic
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Candidates
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Immersion
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.NormalCrossings
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.RoundModel
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.SY.Charts
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.SY.Count
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.SY.Seam
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.TubeData

noncomputable section

open _root_.Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl


section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
open Set Topology
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]
variable {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.seamα, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SurgeryY.lean:24-26, lib 73afa41051ce.
/-- Parameters near `α` in candidate `Y`: the open side `D₁` and the neighbourhood `Nα`. -/
def seamα (ad : ArcData d) (T : TubeData q ρ d ad) : Set Disk :=
  {z | (ad.eα.symm z : ℂ).im < 0} ∪ T.Nα

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.eYFun, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SurgeryY.lean:28-32, lib 73afa41051ce.
/-- Candidate `Y`, rounded, as a function. -/
noncomputable def eYFun (ad : ArcData d) (T : TubeData q ρ d ad) (ε : ℝ) (z : Disk) : Y := by
  classical
  exact if z ∈ seamα ad T then tubeRound T ε (-1) 1 (e0Y ad z)
    else tubeRound T ε 1 (-1) (e0Y ad z)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.continuous_eYFun, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SurgeryY.lean:34-36, lib 73afa41051ce.
theorem continuous_eYFun (ad : ArcData d) (T : TubeData q ρ d ad) {ε : ℝ} (hε : 0 < ε)
    (hεr : 4 * ε < T.r) : Continuous (eYFun ad T ε) :=
  continuous_eYAux T hε hεr

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.eY, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SurgeryY.lean:38-41, lib 73afa41051ce.
/-- Candidate `Y`, rounded. -/
noncomputable def eY (ad : ArcData d) (T : TubeData q ρ d ad) {ε : ℝ} (hε : 0 < ε)
    (hεr : 4 * ε < T.r) : C(Disk, Y) :=
  ⟨eYFun ad T ε, continuous_eYFun ad T hε hεr⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
end

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
open Set Topology
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]
variable {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)}
variable (hq : IsLocalHomeomorph q) (hρ : ContDiff ℝ (↑(⊤ : ENat)) ρ) (hd : GoodImmersion q ρ d) (hn : NormalCrossings q ρ d) (ad : ArcData d) (T : TubeData q ρ d ad) {ε : ℝ} (hε : 0 < ε) (hεr : 4 * ε < T.r)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.eY_goodImmersion, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SurgeryY.lean:48-50, lib 73afa41051ce.
include hq hρ hd hn in
theorem eY_goodImmersion (hess : Essential q ρ (e0Y ad)) :
    GoodImmersion q ρ (eY ad T hε hεr) :=
  sy_goodImmersion T hq hd hn hε hεr (fun _ => rfl) hess

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.eY_normalCrossings, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SurgeryY.lean:53-54, lib 73afa41051ce.
include hq hρ hd hn in
theorem eY_normalCrossings : NormalCrossings q ρ (eY ad T hε hεr) :=
  sy_normalCrossings T hq hd hn hε hεr (fun _ => rfl)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.eY_complexity_lt, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SurgeryY.lean:57-58, lib 73afa41051ce.
include hq hρ hd hn in
theorem eY_complexity_lt : diagramComplexity (eY ad T hε hεr) < diagramComplexity d :=
  sy_complexity_lt T hq hd hn hε hεr (fun _ => rfl)

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
end

end
