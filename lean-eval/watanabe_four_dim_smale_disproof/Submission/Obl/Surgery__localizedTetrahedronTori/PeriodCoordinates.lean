import Submission.Obl.Surgery__localizedTetrahedronTori.FiberCoordinates
import Mathlib.MeasureTheory.Function.Jacobian

/-! Invariance of the full configuration integral under a parameter-dependent
change of disk coordinates. Every edge pullback includes the parameter
directions and the determinant uses the prescribed orientation of the total chart. -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori
namespace FiberCoordinates

open Submission.Lib TetrahedronIntegral MeasureTheory Set Filter
open Submission.Obl.Configuration__existsClutchingPropagator
open scoped ContDiff Topology

noncomputable section

/-- Assemble a base point and its four labelled fiber points. -/
def assemble (q : Base) (v : Fin 4 → E) : Total :=
  WithLp.toLp 2 (Fin.append ![q.1,q.2] (fun j : Fin 16 ↦
    let k : Fin 4 × Fin 4 := finProdFinEquiv.symm j
    v k.1 k.2))

theorem parameter_assemble (q : Base) (v : Fin 4 → E) : parameter (assemble q v) = q := rfl

private theorem spatial_index (i j : Fin 4) :
    (⟨2+4*i.val+j.val, by omega⟩ : Fin 18) = (finProdFinEquiv (i,j)).natAdd 2 := by
  apply Fin.ext
  change 2+4*i.val+j.val = 2+(j.val+4*i.val)
  omega

theorem vertex_assemble (q : Base) (v : Fin 4 → E) (i : Fin 4) : vertex (assemble q v) i = v i := by
  apply PiLp.ext
  intro j
  dsimp only [vertex, assemble, WithLp.ofLp_toLp]
  rw [spatial_index, Fin.append_right]
  simp

theorem assemble_coordinates (z : Total) : assemble (parameter z) (vertex z) = z := by
  apply PiLp.ext
  intro j
  refine Fin.addCases (m := 2) (n := 16) (fun k ↦ ?_) (fun k ↦ ?_) j
  · fin_cases k <;> rfl
  · obtain ⟨⟨i,l⟩,rfl⟩ := (finProdFinEquiv (m := 4) (n := 4)).surjective k
    dsimp only [assemble, WithLp.ofLp_toLp]
    rw [Fin.append_right]
    simp only [Equiv.symm_apply_apply]
    exact congrArg z.ofLp (spatial_index i l)

theorem smooth_parameter : ContDiff ℝ ∞ parameter := by unfold parameter; fun_prop

theorem smooth_vertex (i : Fin 4) : ContDiff ℝ ∞ (fun z ↦ vertex z i) := by
  unfold vertex
  fun_prop

variable (g : FiberCoordinates)

/-- Change all four fiber points by the same diffeomorphism over their base point. -/
def total (z : Total) : Total := assemble (parameter z) (fun i ↦ g.map (parameter z) (vertex z i))

theorem total_parameter (z : Total) : parameter (g.total z) = parameter z := parameter_assemble _ _

theorem total_vertex (z : Total) (i : Fin 4) :
    vertex (g.total z) i = g.map (parameter z) (vertex z i) := vertex_assemble _ _ _

theorem smooth_total : ContDiff ℝ ∞ g.total := by
  apply contDiff_euclidean.mpr
  intro j
  refine Fin.addCases (m := 2) (n := 16) (fun k ↦ ?_) (fun k ↦ ?_) j
  · fin_cases k
    · exact smooth_parameter.fst
    · exact smooth_parameter.snd
  · obtain ⟨⟨i,l⟩,rfl⟩ := (finProdFinEquiv (m := 4) (n := 4)).surjective k
    have h := g.smooth.comp (smooth_parameter.prodMk (smooth_vertex i))
    convert (contDiff_euclidean.mp h l) using 1
    funext z
    dsimp only [total, assemble, WithLp.ofLp_toLp]
    rw [Fin.append_right]
    simp

theorem symm_total (z : Total) : g.symm.total (g.total z) = z := by
  change assemble _ _ = _
  simp only [total_vertex, total_parameter, symm, Diffeomorph.symm_apply_apply, assemble_coordinates]

theorem total_symm (z : Total) : g.total (g.symm.total z) = z := g.symm.symm_total z

theorem configurations_total (z : Total) : g.total z ∈ configurations ↔ z ∈ configurations := by
  change parameter _ ∈ square ∧ Function.Injective (vertex _) ↔ _
  rw [total_parameter, show vertex (g.total z) = g.map (parameter z) ∘ vertex z from funext (g.total_vertex z)]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ fun _ _ he ↦ h (congrArg (g.map (parameter z)) he), fun h ↦ (g.map (parameter z)).injective.comp h⟩

theorem image_configurations : g.total '' configurations = configurations := by
  ext z
  exact ⟨fun ⟨w,hw,e⟩ ↦ e ▸ (g.configurations_total w).mpr hw,
    fun hz ↦ ⟨g.symm.total z,(g.symm.configurations_total z).mpr hz,g.total_symm z⟩⟩

theorem positive_det_total (z : Total) : 0 < (fderiv ℝ g.total z).det := by
  let J (w : Total) := (fderiv ℝ g.total w).det
  have hcont : Continuous J :=
    ContinuousLinearMap.continuous_det.comp (g.smooth_total.continuous_fderiv (by simp))
  have hne (w : Total) : J w ≠ 0 := by
    have hc := fderiv_comp w (g.symm.smooth_total.differentiable (by simp) _)
      (g.smooth_total.differentiable (by simp) w)
    rw [show g.symm.total ∘ g.total = id from funext g.symm_total, fderiv_id] at hc
    have hd := congrArg (fun L : Total →L[ℝ] Total ↦ L.det) hc
    change LinearMap.det (LinearMap.id : Total →ₗ[ℝ] Total) = LinearMap.det (_ ∘ₗ _) at hd
    rw [LinearMap.det_id, LinearMap.det_comp] at hd
    intro he
    change 1 = _ * J w at hd
    rw [he, mul_zero] at hd
    exact one_ne_zero hd
  obtain ⟨r, hr, h⟩ := g.collar
  obtain ⟨v,hv⟩ := NormedSpace.exists_lt_norm ℝ E r
  let w₀ := assemble (0,0) (fun _ ↦ v)
  have hv₀ (i : Fin 4) : r < ‖vertex w₀ i‖ := by simpa [w₀, vertex_assemble] using hv
  have he : g.total =ᶠ[𝓝 w₀] id := by
    have hn (i : Fin 4) : ∀ᶠ w in 𝓝 w₀, r < ‖vertex w i‖ :=
      ((smooth_vertex i).continuous.norm.continuousAt (Ioi_mem_nhds (hv₀ i)))
    filter_upwards [eventually_all.mpr hn] with w hw
    exact (congrArg (assemble (parameter w)) (funext (fun i ↦ h _ _ (hw i)))).trans (assemble_coordinates w)
  have hpos : 0 < J w₀ := by
    rw [show J w₀ = (ContinuousLinearMap.id ℝ Total).det by simp [J, he.fderiv_eq, fderiv_id]]
    change 0 < LinearMap.det (LinearMap.id : Total →ₗ[ℝ] Total)
    simp
  by_contra! hneg
  obtain ⟨w,hw⟩ := intermediate_value_univ z w₀ hcont (show (0:ℝ) ∈ Icc (J z) (J w₀) from ⟨hneg,hpos.le⟩)
  exact hne w hw

private theorem edge_distinct {z : Total} (hz : z ∈ configurations) (e : Fin 6) :
    (edgeProjection e z).2.1 ≠ (edgeProjection e z).2.2 := by
  apply hz.2.ne
  exact (by decide : ∀ (k : Fin 6),
    (![0,0,0,1,1,2] k : Fin 4) ≠ ![1,2,3,2,3,3] k) e

private theorem smooth_edgeProjection (e : Fin 6) : ContDiff ℝ ∞ (edgeProjection e) :=
  smooth_parameter.prodMk ((smooth_vertex _).prodMk (smooth_vertex _))

private theorem edge_total (e : Fin 6) : edgeProjection e ∘ g.total = g.pair ∘ edgeProjection e := by
  funext w
  change (parameter (g.total w),vertex (g.total w) _, vertex (g.total w) _) = _
  rw [total_parameter, total_vertex, total_vertex]
  rfl

private theorem pull_edge_total (η : ThreeForm PolarChart) {z : Total} (hz : z ∈ configurations)
    (e : Fin 6) :
    pull (edgeProjection e) (interior (pull g.polar η)) z =
      (pull (edgeProjection e) (interior η) (g.total z)).compContinuousLinearMap (fderiv ℝ g.total z) := by
  have h₁ := pull_compose (interior η) ((smooth_edgeProjection e).differentiable (by simp) z)
    (g.smooth_pair.differentiable (by simp) _)
  have h₂ := pull_compose (interior η) (g.smooth_total.differentiable (by simp) z)
    ((smooth_edgeProjection e).differentiable (by simp) _)
  rw [g.edge_total] at h₂
  change (interior (pull g.polar η) (edgeProjection e z)).compContinuousLinearMap _ = _
  rw [g.interior_pull_polar η (edge_distinct hz e)]
  exact h₁.trans h₂.symm

private theorem wedge_at_basis {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {k : ℕ}
    (b : Module.Basis (Fin k × Fin 3) ℝ P) (L : P →L[ℝ] P)
    (a c : Fin k → P [⋀^Fin 3]→L[ℝ] ℝ) (v : Fin k × Fin 3 → P) (hb : (b : _ → P) = v)
    (h : ∀ e, a e = (c e).compContinuousLinearMap L) :
    DiskGraphForms.edgeWedge a v = L.det * DiskGraphForms.edgeWedge c v := by
  subst v
  rw [show a = _ from funext h, DiskGraphForms.edgeWedge_pullback]
  let A := (DiskGraphForms.edgeWedge c).toAlternatingMap
  change A (L.toLinearMap ∘ b) = L.det * A b
  have he := DFunLike.congr_fun (A.eq_smul_basis_det b) (L.toLinearMap ∘ b)
  simpa only [smul_apply, smul_eq_mul, Module.Basis.det_comp,
    Module.Basis.det_self, one_mul, mul_one, mul_comm] using he

theorem density_pull_polar (η : ThreeForm PolarChart) {z : Total} (hz : z ∈ configurations) :
    density (pull g.polar η) z = (fderiv ℝ g.total z).det * density η (g.total z) := by
  let b := (EuclideanSpace.basisFun (Fin 18) ℝ).toBasis.reindex
    (finProdFinEquiv (m := 6) (n := 3)).symm
  have hb : (b : Fin 6 × Fin 3 → Total) =
      (fun i ↦ EuclideanSpace.basisFun (Fin 18) ℝ (finProdFinEquiv i)) := by
    funext i
    simp [b, Module.Basis.reindex_apply]
  exact wedge_at_basis (P := Total) (k := 6) b (fderiv ℝ g.total z)
    (fun e ↦ pull (edgeProjection e) (interior (pull g.polar η)) z)
    (fun e ↦ pull (edgeProjection e) (interior η) (g.total z))
    (fun i ↦ EuclideanSpace.basisFun (Fin 18) ℝ (finProdFinEquiv i)) hb (g.pull_edge_total η hz)

/-- In particular this also applies to raw pair representatives before imposing a torus seam. -/
theorem integral_pull_polar (η : ThreeForm PolarChart) :
    (∫ z in configurations, density (pull g.polar η) z) = ∫ z in configurations, density η z := by
  have H := integral_image_eq_integral_abs_det_fderiv_smul volume
    TetrahedronLocalization.measurableSet_configurations
    (fun w (_ : w ∈ configurations) ↦ (g.smooth_total.differentiable (by simp) w).hasFDerivAt.hasFDerivWithinAt)
    (Function.LeftInverse.injective g.symm_total).injOn (density η)
  rw [g.image_configurations] at H
  rw [H]
  apply setIntegral_congr_fun TetrahedronLocalization.measurableSet_configurations
  intro z hz
  dsimp only
  rw [g.density_pull_polar η hz, abs_of_pos (g.positive_det_total z), smul_eq_mul]

end

end FiberCoordinates
end Submission.Obl.Surgery__localizedTetrahedronTori
