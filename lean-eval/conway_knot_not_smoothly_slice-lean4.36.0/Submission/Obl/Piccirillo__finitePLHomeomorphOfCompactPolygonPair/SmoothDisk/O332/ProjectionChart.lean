import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.Basic
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.Charts

noncomputable section

variable [Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.PlaneOpenImage]

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
open Set
variable {Y : Type*} [TopologicalSpace Y] {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)} {z : Disk}
namespace ImmersionChart
variable (C : ImmersionChart q ρ d z) (hq : IsLocalHomeomorph q)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.ImmersionChart.ambientChart, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/ProjectionChart.lean:15-20, lib 73afa41051ce.
/-- The ambient chart on `Y` is the smooth Euclidean chart after the local projection. -/
def ambientChart : OpenPartialHomeomorph Y (ℂ × ℝ) := by
  letI : Nonempty Y := ⟨d z⟩
  let e : OpenPartialHomeomorph Y E := OpenPartialHomeomorph.ofContinuousOpen
    (C.inj_q.toPartialEquiv q C.O) hq.continuous.continuousOn hq.isOpenMap C.open_O
  exact e.trans' C.φ C.source

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.ImmersionChart.ambientChart_symm_coordinates, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/ProjectionChart.lean:26-32, lib 73afa41051ce.
lemma ambientChart_symm_coordinates {v : ℂ × ℝ} (hv : v ∈ C.φ.target) :
    q ((C.ambientChart hq).symm v) = C.φ.symm v := by
  let e := C.ambientChart hq
  have hyO : e.symm v ∈ C.O := e.map_target hv
  have he : C.φ (q (e.symm v)) = v := e.right_inv hv
  calc q (e.symm v) = C.φ.symm (C.φ (q (e.symm v))) := (C.φ.left_inv (C.mem_source hyO)).symm
    _ = C.φ.symm v := congrArg C.φ.symm he

end ImmersionChart
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
end
end

end
