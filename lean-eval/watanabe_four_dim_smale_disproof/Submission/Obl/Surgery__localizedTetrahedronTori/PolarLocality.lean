import Submission.Obl.Surgery__localizedTetrahedronTori.PairMapPolar

/-! The divided chord and its angular form depend only on pair-map
values above an open set in the base. The radial segment stays above its
own base point, including for negative or zero signed radius. -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori.PairMapPolar
open Set Function Filter Topology NormedSpace
open Submission.Lib TetrahedronIntegral
noncomputable section
variable {H G : PairChart → E × E} {U : Set Base} (hU : IsOpen U)
    (he : ∀ z : PairChart, z.1 ∈ U → H z = G z)

include hU he

private theorem gap_base {z : PairChart} (hz : z.1 ∈ U) : gap H =ᶠ[𝓝 z] gap G := by
  filter_upwards [(hU.preimage continuous_fst).mem_nhds hz] with w hw using congrArg (fun v : E × E ↦ v.2-v.1) (he w hw)

theorem vector_base {z : PolarChart} (hz : z.1 ∈ U) : vector H z = vector G z := by
  apply intervalIntegral.integral_congr
  intro t _
  let p := center z + (t*z.2.2.1) • axis z.2.2.2
  have hp : p.1 = z.1 := by simp [p,center,axis_apply,Prod.smul_mk,Prod.mk_add_mk]
  change fderiv ℝ (gap H) p _ = fderiv ℝ (gap G) p _
  rw [(gap_base hU he (hp ▸ hz)).fderiv_eq]

theorem angular_base {z : PolarChart} (hz : z.1 ∈ U) : angular H z = angular G z := by
  apply map_germ (η := DiskGraphForms.directionVolume)
  filter_upwards [(hU.preimage continuous_fst).mem_nhds hz] with w hw using congrArg NormedSpace.normalize (vector_base hU he hw)

theorem interior_patched_base (D : ThreeForm PairChart) {z : PairChart} (hz : z.1 ∈ U) :
    interior (patched H D) z = interior (patched G D) z := by
  have hh : patched H D (coordinates z) = patched G D (coordinates z) :=
    congrArg (· + pull down D (coordinates z)) (angular_base hU he (z := coordinates z) hz)
  exact congrArg (fun V : PolarChart [⋀^Fin 3]→L[ℝ] ℝ ↦ V.compContinuousLinearMap (fderiv ℝ coordinates z)) hh

end
end Submission.Obl.Surgery__localizedTetrahedronTori.PairMapPolar
