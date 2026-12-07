import Submission.P2M.Context_d69f066fdbf644e98bee9e31a2c41883
import Mathlib.Geometry.Manifold.Complex
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
                                        
                                                         

open Filter Set
open scoped Topology Manifold

set_option autoImplicit false

theorem _root_.P2M_Sol_ef95370aa3764a50aba3d98f5a928bc6.solution {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace ℂ M] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ, ℂ) 1 M] [IsManifold 𝓘(ℂ, ℂ) 1 N]
    (f : M → N) (hf : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f) (x : M) :
    AnalyticAt ℂ
      (fun z => (chartAt ℂ (f x)) (f ((chartAt ℂ x).symm z)))
      ((chartAt ℂ x) x) := by
  let ex := extChartAt 𝓘(ℂ, ℂ) x
  let ey := extChartAt 𝓘(ℂ, ℂ) (f x)
  change AnalyticAt ℂ (fun z => ey (f (ex.symm z))) (ex x)
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  have hsource : ex.target ∈ 𝓝 (ex x) := extChartAt_target_mem_nhds x
  have htarget : ex.symm ⁻¹' (f ⁻¹' (chartAt ℂ (f x)).source) ∈ 𝓝 (ex x) := by
    apply (continuousAt_extChartAt_symm x).preimage_mem_nhds
    rw [ex.left_inv (mem_extChartAt_source x)]
    exact (hf x).continuousAt.preimage_mem_nhds
      ((chartAt ℂ (f x)).open_source.mem_nhds (mem_chart_source ℂ (f x)))
  filter_upwards [hsource, htarget] with z hzSource hzTarget
  have hpSource : ex.symm z ∈ (chartAt ℂ x).source := by
    rw [← extChartAt_source 𝓘(ℂ, ℂ)]
    exact ex.map_target hzSource
  have hmd := (mdifferentiableAt_iff_of_mem_source
    (I := 𝓘(ℂ, ℂ)) hpSource hzTarget).mp (hf (ex.symm z))
  have hdiff : DifferentiableAt ℂ (fun w => ey (f (ex.symm w)))
      (ex (ex.symm z)) := by
    rw [ModelWithCorners.range_eq_univ, differentiableWithinAt_univ] at hmd
    exact hmd.2
  simpa only [ex.right_inv hzSource] using hdiff

