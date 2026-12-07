-- Adapted from o003/x0008, a23e34a, Submission/Obl/Disk__nontrivialFundamentalGroup/FarForm.lean.
import Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors.FarDomain
import Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors.FarEdge

/-!
# Extending the propagator through the one-point end

On compactified sectors, finite-finite edges use the smooth polar
extension. Each finite-far edge uses its regularized inverse-radius
formula. The finite endpoints and the inverse chord cutoff ensure that
the resulting direction never vanishes, including at the corner shared
with a finite collision.
-/

namespace Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors

open Submission.Lib.TetrahedronIntegral Submission.Lib.DiskGraphForms Submission.Lib.DiskGraphCalculus
open Set Filter Topology
open scoped ContDiff

noncomputable section

private theorem far_direction_ne_zero {r M : ℝ} {v A : E} (hr : 0 ≤ r) (hn : v ≠ 0)
    (hM : 0 < M) (hsmall : ‖r • v‖ ≤ M⁻¹) (hA : ‖A‖ < M) :
    spatialInversion v - r • A ≠ 0 := by
  rcases hr.eq_or_lt with h | h
  · simp [← h,spatialInversion_ne_zero hn]
  · intro he
    have he' : spatialInversion (r • v) = A := by
      rw [spatialInversion_smul h, sub_eq_zero.mp he, inv_smul_smul₀ h.ne']
    have hv := norm_pos_iff.mpr (smul_ne_zero h.ne' hn)
    have hc := (le_inv_comm₀ hM hv).mpr hsmall
    rw [← norm_spatialInversion,he'] at hc
    exact hA.not_ge hc

namespace FarSector

variable (c : FarSector)

def pair (i j : Fin 4) (x : Total) : PairChart :=
  (parameter x,vertex (c.toConfiguration x) i,vertex (c.toConfiguration x) j)

/-- The prescribed exterior formula beyond a cutoff, as used by the end charts. -/
def exteriorBeyond {p : SmoothLoop} (w : Propagator p) (R : ℝ) : Prop :=
  ∀ z : PairChart, z.1 ∈ square → z.2.1 ≠ z.2.2 → R < max ‖z.2.1‖ ‖z.2.2‖ →
    interior w.form z = pull (exteriorDifference p) Submission.Lib.DiskAngular.normalizedAngular z

private theorem finite_far_edge {p : SmoothLoop} (w : Propagator p) {R M : ℝ} (hR : 1 < R)
    (hRM : R < M) (hfar : exteriorBeyond w R)
    (hbound : ∀ q ∈ square, ∀ y : E, ‖y‖ ≤ R → ‖interpolatedVertex p q y‖ < M)
    {k : Fin 4} (hk : k ≠ c.far) : ∃ η : ThreeForm Total,
    (∀ x ∈ c.box R M, ContDiffAt ℝ ∞ η x) ∧ ∀ x ∈ c.domain R M, η x = pull (c.pair k c.far) (interior w.form) x := by
  obtain ⟨m,v,hv,hn,hfactor⟩ := c.exists_vector_factor
  let r (x : Total) := sectorScale c.ranks (chartRatios x) m
  let u (x : Total) := spatialInversion (v x)
  let A (x : Total) := interpolatedVertex p (parameter x) (c.position k x)
  have hr : ContDiff ℝ ∞ r := contDiff_sectorScale _ contDiff_chartRatios _
  have hA : ContDiff ℝ ∞ A := smooth_interpolatedVertex p contDiff_parameter (c.smooth_position k)
  have hM := zero_lt_one.trans (hR.trans hRM)
  have hu {x : Total} (hx : x ∈ c.box R M) : ContDiffAt ℝ ∞ u x :=
    smoothAt_spatialInversion hv.contDiffAt (hn x (chartBox_ratios hx.1))
  have hsep {x : Total} (hx : x ∈ c.box R M) : u x - r x • A x ≠ 0 := by
    apply far_direction_ne_zero (sectorScale_nonneg _ (chartBox_ratios hx.1) _) (hn x (chartBox_ratios hx.1)) hM
    · exact (hfactor x) ▸ hx.2.2
    · exact hbound _ (chartBox_base hx.1) _ (hx.2.1 ⟨k,hk⟩)
  have hY {x : Total} (hx : 0 < r x) : vertex (c.toConfiguration x) c.far = (r x)⁻¹ • u x := by
    rw [c.vertex_far,hfactor x,spatialInversion_smul hx]
  refine ⟨infinityEdge r u A,fun x hx ↦ smoothAt_infinityEdge hr.contDiffAt (hu hx) hA.contDiffAt (hsep hx),?_⟩
  intro x hx
  have hpos : 0 < r x := sectorScale_pos _ (c.domain_positive hx) _
  have hlarge : R < ‖(r x)⁻¹ • u x‖ := by
    rw [← hY hpos]
    exact hRM.trans_le (c.norm_far_lower hM hx)
  have he : c.position k x ≠ (r x)⁻¹ • u x :=
    ne_of_apply_ne norm ((hx.1.2.1 ⟨k,hk⟩).trans_lt hlarge).ne
  have hbase := chartBox_base hx.1.1
  have H := infinityEdge_eq_propagator_at w (contDiff_parameter.differentiable (by simp) x)
    (hr.differentiable (by simp) x) ((hu hx.1).differentiableAt (by simp))
    ((c.smooth_position k).differentiable (by simp) x) hbase hpos (hR.trans hlarge) (hsep hx.1)
    (hfar _ hbase he (lt_max_of_lt_right hlarge))
  refine H.trans (pull_congr_nhds _ ?_)
  filter_upwards [hr.continuous.continuousAt.eventually_const_lt hpos] with y hy
  simp only [pair,c.vertex_near hk,hY hy]

/-- Each oriented edge has a smooth extension to the end chart. -/
theorem exists_smooth_edge {p : SmoothLoop} (w : Propagator p) {R M : ℝ} (hR : 1 < R)
    (hRM : R < M) (hfar : exteriorBeyond w R)
    (hbound : ∀ q ∈ square, ∀ y : E, ‖y‖ ≤ R → ‖interpolatedVertex p q y‖ < M)
    {i j : Fin 4} (hij : i ≠ j) : ∃ η : ThreeForm Total,
    (∀ x ∈ c.box R M, ContDiffAt ℝ ∞ η x) ∧ ∀ x ∈ c.domain R M, η x = pull (c.pair i j) (interior w.form) x := by
  by_cases hj : j = c.far
  · subst j
    exact c.finite_far_edge w hR hRM hfar hbound hij
  by_cases hi : i = c.far
  · subst i
    obtain ⟨η,hη,he⟩ := c.finite_far_edge w hR hRM hfar hbound hj
    refine ⟨η,hη,?_⟩
    intro x hx
    have hs (k) := (contDiff_vertex k).contDiffAt.comp x (c.smoothAt_toConfiguration hx)
    have hcfg := c.configuration_mem (zero_lt_one.trans (hR.trans hRM)) hRM hx
    exact (he x hx).trans (pull_pair_symmetric w (contDiff_parameter.differentiable (by simp) x)
      ((hs j).differentiableAt (by simp)) ((hs c.far).differentiableAt (by simp)) (chartBox_base hx.1.1)
      (hcfg.2.ne hj))
  · obtain ⟨η,hη,he⟩ := exists_collision_edge w c.projection.1 c.ranks contDiff_parameter (contDiff_vertex 0)
      contDiff_chartRatios contDiff_chartCoordinates (c.order.symm.injective.ne hij)
    refine ⟨η,fun x hx ↦ hη x (chartBox_base hx.1) (chartBox_ratios hx.1),?_⟩
    intro x hx
    have hp : c.pair i j = fun y ↦ (parameter y,
        sectorPosition c.projection.1 c.ranks (vertex y 0) (chartRatios y) (chartCoordinates y) (c.order.symm i),
        sectorPosition c.projection.1 c.ranks (vertex y 0) (chartRatios y) (chartCoordinates y) (c.order.symm j)) := by
      funext y
      simp only [pair,c.vertex_near hi,c.vertex_near hj,c.position_eq]
    rw [hp]
    exact he x (c.domain_positive hx)

/-- The full pulled-back tetrahedron form extends smoothly through finite
collisions and the infinity face simultaneously. -/
theorem smooth_form {p : SmoothLoop} (w : Propagator p) {R M : ℝ} (hR : 1 < R)
    (hRM : R < M) (hfar : exteriorBeyond w R)
    (hbound : ∀ q ∈ square, ∀ y : E, ‖y‖ ≤ R → ‖interpolatedVertex p q y‖ < M) :
    ∃ F : Total → Total [⋀^(Fin 6 × Fin 3)]→L[ℝ] ℝ,
      (∀ x ∈ c.box R M, ContDiffAt ℝ ∞ F x) ∧ ∀ x ∈ c.domain R M,
      F x = edgeWedge (fun e ↦ pull (edgeProjection e ∘ c.toConfiguration) (interior w.form) x) := by
  let i : Fin 6 → Fin 4 := ![0,0,0,1,1,2]
  let j : Fin 6 → Fin 4 := ![1,2,3,2,3,3]
  have hij (e) : i e ≠ j e := by fin_cases e <;> decide
  choose forms hF he using fun e ↦ c.exists_smooth_edge w hR hRM hfar hbound (hij e)
  refine ⟨fun x ↦ edgeWedge (fun e ↦ forms e x),?_,?_⟩
  · intro x hx
    exact smoothAt_edge_product forms (fun e ↦ hF e x hx)
  · intro x hx
    have hp (e) : edgeProjection e ∘ c.toConfiguration = c.pair (i e) (j e) := by
      funext y
      simp only [Function.comp_apply,edgeProjection,pair,c.base_eq,i,j]
    simp_rw [he _ x hx,hp]

end FarSector

end

end Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors
