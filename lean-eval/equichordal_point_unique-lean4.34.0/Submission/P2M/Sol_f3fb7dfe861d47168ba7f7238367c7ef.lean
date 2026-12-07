import Submission.P2M.Context_db98deb01c334ac7a574a02f8dced522
import Submission.Theorems.Thm_Geometry_Equichordal_meromorphic_at_infinity_cartesian_germ_obstruction
import Submission.Theorems.Thm_Geometry_Equichordal_projective_map_coordinate_regularities
import Submission.Theorems.Thm_Geometry_Equichordal_projectiveCoordinateRatio_affine_reconstruction
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_projective_affine_chart
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
                                                                                           
                                                                               
                                                                                        
                                                                          
                                                      

open Geometry.Equichordal Topology Filter Set
open scoped Manifold ContDiff

theorem _root_.P2M_Sol_f3fb7dfe861d47168ba7f7238367c7ef.solution (p q : ℂ → CP2)
    (hp : HasLocalHolomorphicProjectiveLifts 2 p)
    (hq : HasLocalHolomorphicProjectiveLifts 2 q)
    (hglue : ∀ᶠ z in 𝓝[≠] (0 : ℂ), p z⁻¹ = q z)
    (μ b : ℝ) (hb : b ∈ Ioo 0 (1 / 2))
    (hμeq : μ = (1 - 2 * b) / (1 + 2 * b))
    (haff : ∀ᶠ z in 𝓝[≠] (0 : ℂ), p z ∈ range affineToCP2)
    (hxne : ∀ᶠ z in 𝓝[≠] (0 : ℂ), projectiveCoordinateRatio 2 0 2 (p z) ≠ (b : ℂ))
    (hyne : ∃ᶠ z in 𝓝[≠] (0 : ℂ), projectiveCoordinateRatio 2 1 2 (p z) ≠ 0)
    (hrel : ∀ᶠ z in 𝓝[≠] (0 : ℂ), CartesianProjectiveRelation (b : ℂ)
      (p z) (p ((μ : ℂ) * z))) : False := by
  let x : ℂ → ℂ := fun z => projectiveCoordinateRatio 2 0 2 (p z)
  let y : ℂ → ℂ := fun z => projectiveCoordinateRatio 2 1 2 (p z)
  have hx : Meromorphic x := by
    intro a
    simpa [chartAt_self_eq] using (projective_map_coordinate_regularities 2 p hp).2.1 0 2 a
  have hy : Meromorphic y := by
    intro a
    simpa [chartAt_self_eq] using (projective_map_coordinate_regularities 2 p hp).2.1 1 2 a
  have hxi : MeromorphicAt (fun z => x z⁻¹) 0 := by
    have hq0 : MeromorphicAt (fun z => projectiveCoordinateRatio 2 0 2 (q z)) 0 := by
      simpa [chartAt_self_eq] using (projective_map_coordinate_regularities 2 q hq).2.1 0 2 0
    apply hq0.congr
    filter_upwards [hglue] with z hz
    exact congrArg (projectiveCoordinateRatio 2 0 2) hz.symm
  have hyi : MeromorphicAt (fun z => y z⁻¹) 0 := by
    have hq0 : MeromorphicAt (fun z => projectiveCoordinateRatio 2 1 2 (q z)) 0 := by
      simpa [chartAt_self_eq] using (projective_map_coordinate_regularities 2 q hq).2.1 1 2 0
    apply hq0.congr
    filter_upwards [hglue] with z hz
    exact congrArg (projectiveCoordinateRatio 2 1 2) hz.symm
  have hμpos : 0 < μ := by
    rw [hμeq]
    exact div_pos (by linarith [hb.2]) (by linarith [hb.1])
  have hμne : (μ : ℂ) ≠ 0 := by exact_mod_cast hμpos.ne'
  have hscale : Tendsto (fun z : ℂ => (μ : ℂ) * z) (𝓝[≠] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hc : ContinuousAt (fun z : ℂ => (μ : ℂ) * z) 0 := by fun_prop
      simpa only [mul_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact mul_ne_zero hμne hz
  apply meromorphic_at_infinity_cartesian_germ_obstruction μ b x y hb hμeq
    (hy.div (hx.sub (Meromorphic.const _)))
    (hyi.div (hxi.sub (MeromorphicAt.const _ _))) hxne hyne
  filter_upwards [hrel, haff, hscale.eventually haff] with z hz hzA hzB
  apply (cartesian_projective_affine_chart (b : ℂ)).2.2 _ _ |>.mp
  rw [projectiveCoordinateRatio_affine_reconstruction.2 _ hzA,
    projectiveCoordinateRatio_affine_reconstruction.2 _ hzB]
  exact hz

