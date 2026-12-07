import Submission.P2M.Context_0fb57b9c7a4548ab96ecbaba15c691c5
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveCoordinateRatios
import Submission.Theorems.Thm_Geometry_Equichordal_complexProjective_analyticAt_iff_homogeneous_lift
                                                                      
                                                                                          

open Filter Topology Set Geometry.Equichordal
open scoped Manifold ContDiff

theorem _root_.P2M_Sol_534b9b4fd2b84f26b07788f019d0d3a8.solution (n : ℕ) :
    ∃ C : ChartedSpace (Fin n → ℂ) (CP n),
      letI := C
      IsManifold (modelWithCornersSelf ℂ (Fin n → ℂ)) ω (CP n) ∧
      ∀ {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
        (p : M → CP n),
        ContMDiff 𝓘(ℂ, ℂ) (modelWithCornersSelf ℂ (Fin n → ℂ)) ω p ↔
          HasLocalHolomorphicProjectiveLifts n p := by
  obtain ⟨C, hC, hlift⟩ := complexProjective_analyticAt_iff_homogeneous_lift n
  letI := C
  refine ⟨C, hC, ?_⟩
  intro M _ _ p
  constructor
  · intro hp a
    apply (hlift _ _).mp
    apply hp.contMDiffAt.comp
    exact (contMDiffWithinAt_extChartAt_symm_target_self (I := 𝓘(ℂ, ℂ)) a).contMDiffAt
      (extChartAt_target_mem_nhds a)
  · intro hp a
    have hpa := (hlift _ _).mpr (hp a)
    have hc := hpa.comp a (contMDiffAt_extChartAt (I := 𝓘(ℂ, ℂ)) (x := a))
    apply hc.congr_of_eventuallyEq
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℂ, ℂ)) a] with z hz
    simp only [Function.comp_apply, (extChartAt 𝓘(ℂ, ℂ) a).left_inv hz]

