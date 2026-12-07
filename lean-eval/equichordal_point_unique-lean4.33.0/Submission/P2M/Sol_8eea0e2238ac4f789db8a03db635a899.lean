import Submission.P2M.Context_d73a45ddb814411e97bc083020d2e051
import Submission.Theorems.Thm_Geometry_Equichordal_projectiveCoordinateRatio_local_regularities
import Submission.Theorems.Thm_Geometry_Equichordal_complexProjective_holomorphic_iff_local_lifts
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveAffineCharts
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
                                                                                     
                                                                                      
                                                                  
                                                        

open Filter Topology Set Geometry.Equichordal
open scoped Manifold ContDiff

theorem _root_.P2M_Sol_8eea0e2238ac4f789db8a03db635a899.solution {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    (n : ℕ) (p : M → CP n) (hp : HasLocalHolomorphicProjectiveLifts n p) :
    Continuous p ∧
      (∀ (i j : Fin (n + 1)) (a : M), MeromorphicAt
        (fun z => projectiveCoordinateRatio n i j
          (p ((extChartAt 𝓘(ℂ, ℂ) a).symm z))) (extChartAt 𝓘(ℂ, ℂ) a a)) ∧
      (∀ (i j : Fin (n + 1)) (a : M), p a ∈ projectiveAffineSource n j →
        ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
          (fun z => projectiveCoordinateRatio n i j (p z)) a) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨C, _, hC⟩ := complexProjective_holomorphic_iff_local_lifts n
    letI := C
    exact ((hC p).mpr hp).continuous
  · intro i j a
    obtain ⟨V, hV, _, hlift⟩ := hp a
    exact (projectiveCoordinateRatio_local_regularities n i j _ _ V hV hlift).1
  · intro i j a ha
    obtain ⟨V, hV, hne, hlift⟩ := hp a
    let e := extChartAt 𝓘(ℂ, ℂ) a
    have hcenter : p a = projectivizeVector n (V (e a)) hne := by
      obtain ⟨_, heq⟩ := hlift.self_of_nhds
      simpa only [e, extChartAt_to_inv] using heq
    have hj : V (e a) j ≠ 0 := by
      have ht := ha (unitNormalize n (V (e a)) hne) hcenter.symm
      intro hz
      apply ht
      simp [unitNormalize, hz]
    have hreg := (projectiveCoordinateRatio_local_regularities n i j _ _ V hV hlift).2 hj
    have hregM := (hreg.contDiffAt (n := ω)).contMDiffAt
    apply (hregM.comp a (contMDiffAt_extChartAt (I := 𝓘(ℂ, ℂ)) (x := a))).congr_of_eventuallyEq
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℂ, ℂ)) a] with z hz
    simp only [Function.comp_apply, (extChartAt 𝓘(ℂ, ℂ) a).left_inv hz]

