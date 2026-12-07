import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.Basic
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.SmoothOver

noncomputable section

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
open Set Function Filter
open scoped Topology ContDiff
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
namespace IsSmoothChart

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.IsSmoothChart.fderiv_bijective, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/ChartDerivative.lean:15-37, lib 73afa41051ce.
theorem fderiv_bijective {e : OpenPartialHomeomorph E F} (he : IsSmoothChart e)
    {x : E} (hx : x ∈ e.source) : Bijective (fderiv ℝ e x) := by
  let L := fderiv ℝ e x
  let M := fderiv ℝ e.symm (e x)
  have hL : HasFDerivAt e L x :=
    ((he.1.contDiffAt (e.open_source.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hM : HasFDerivAt e.symm M (e x) :=
    ((he.2.contDiffAt (e.open_target.mem_nhds (e.map_source hx))).differentiableAt (by simp)).hasFDerivAt
  have hleft : (e.symm ∘ e) =ᶠ[𝓝 x] id := by
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    exact e.left_inv hy
  have hML : M.comp L = ContinuousLinearMap.id ℝ E :=
    ((hM.comp x hL).congr_of_eventuallyEq hleft.symm).unique (hasFDerivAt_id x)
  have hL' : HasFDerivAt e L (e.symm (e x)) := by rwa [e.left_inv hx]
  have hright : (e ∘ e.symm) =ᶠ[𝓝 (e x)] id := by
    filter_upwards [e.open_target.mem_nhds (e.map_source hx)] with y hy
    exact e.right_inv hy
  have hLM : L.comp M = ContinuousLinearMap.id ℝ F :=
    ((hL'.comp (e x) hM).congr_of_eventuallyEq hright.symm).unique (hasFDerivAt_id (e x))
  have hMLv (v : E) : M (L v) = v := congrArg (fun T : E →L[ℝ] E => T v) hML
  have hLMv (v : F) : L (M v) = v := congrArg (fun T : F →L[ℝ] F => T v) hLM
  exact ⟨fun v w hvw => (hMLv v).symm.trans ((congrArg M hvw).trans (hMLv w)),
    fun v => ⟨M v, hLMv v⟩⟩

end IsSmoothChart
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
end
end

end
