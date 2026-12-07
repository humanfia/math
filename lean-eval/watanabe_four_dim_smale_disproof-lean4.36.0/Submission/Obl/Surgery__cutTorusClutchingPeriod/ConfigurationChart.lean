import Submission.Obl.Surgery__cutTorusClutchingPeriod.TorusChart
import Submission.Obl.Surgery__cutTorusClutchingPeriod.RoundDisk
import Submission.Obl.Configuration__tetrahedronSignedAreaFormula.RadialMeasure

/- Adapted from this LOT tree, o020, x0089 at f23bbde, ConfigurationChart.lean. -/

/-!
# Change of variables for a clutching chart on configurations

Applying the same smooth change of fiber coordinates to each vertex defines
a diffeomorphism of the frozen eighteen-dimensional total space. Its
determinant is positive everywhere: it is nonzero on a connected space and
equals one in the exterior. The round-disk base change contributes exactly
the two-dimensional determinant of the base parametrization.
-/

namespace Submission.Obl.Surgery__cutTorusClutchingPeriod

open Submission.Lib.TetrahedronIntegral Submission.Lib.TetrahedronDegree
open DiskCoordinates RoundDisk Set Function Filter MeasureTheory Topology
open scoped ContDiff Manifold

noncomputable section

abbrev ConfigBlocks := Base × (Fin 4 → E)

private def packBlocks (v : ConfigBlocks) : Total :=
  WithLp.toLp 2 (Fin.append ![v.1.1,v.1.2]
    (fun i : Fin 16 ↦ let ij : Fin 4 × Fin 4 := finProdFinEquiv.symm i; v.2 ij.1 ij.2))

private theorem parameter_packBlocks (v : ConfigBlocks) : parameter (packBlocks v) = v.1 := by
  cases v with | mk q x => rfl

private theorem vertex_packBlocks (v : ConfigBlocks) : vertex (packBlocks v) = v.2 := by
  funext i
  apply PiLp.ext
  intro j
  fin_cases i <;> fin_cases j <;> rfl

private theorem packBlocks_coordinates (z : Total) : packBlocks (parameter z,vertex z) = z := by
  apply PiLp.ext
  intro i
  fin_cases i <;> rfl

/-- Splitting the source into its two base coordinates and the four labelled spatial blocks. -/
def configBlocks : Total ≃L[ℝ] ConfigBlocks :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun z := (parameter z,vertex z)
    invFun := packBlocks
    left_inv := packBlocks_coordinates
    right_inv z := Prod.ext (parameter_packBlocks z) (vertex_packBlocks z)
    map_add' := by intro z w; rfl
    map_smul' := by intro c z; rfl }

theorem parameter_blocks_symm (w : ConfigBlocks) : parameter (configBlocks.symm w) = w.1 :=
  parameter_packBlocks w

theorem vertex_blocks_symm (w : ConfigBlocks) : vertex (configBlocks.symm w) = w.2 :=
  vertex_packBlocks w

namespace DiskCoordinates

def onVertices (a : DiskCoordinates Base) (z : Total) : Total :=
  configBlocks.symm (parameter z, fun i ↦ a.map (parameter z) (vertex z i))

theorem parameter_onVertices (a : DiskCoordinates Base) (z : Total) :
    parameter (a.onVertices z) = parameter z := parameter_blocks_symm _

theorem vertex_onVertices (a : DiskCoordinates Base) (z : Total) :
    vertex (a.onVertices z) = fun i ↦ a.map (parameter z) (vertex z i) := vertex_blocks_symm _

theorem smooth_onVertices (a : DiskCoordinates Base) : ContDiff ℝ ∞ a.onVertices := by
  have hq : ContDiff ℝ ∞ parameter := contDiff_fst.comp configBlocks.contDiff
  refine configBlocks.symm.contDiff.comp (hq.prodMk (contDiff_pi.mpr ?_))
  intro i
  exact a.smooth.comp (hq.prodMk ((contDiff_apply ℝ (fun _ : Fin 4 ↦ E) i).comp
    (contDiff_snd.comp configBlocks.contDiff)))

private theorem undo_vertices (a : DiskCoordinates Base) (z : Total) :
    a.symm.onVertices (a.onVertices z) = z := by
  apply configBlocks.injective
  apply Prod.ext
  · exact (parameter_onVertices _ _).trans (parameter_onVertices _ _)
  · change vertex _ = _
    rw [vertex_onVertices, parameter_onVertices, vertex_onVertices]
    exact funext fun _ ↦ Diffeomorph.symm_apply_apply _ _

/-- A change of disk coordinates induces a diffeomorphism on the total space. -/
def configurationDiffeo (a : DiskCoordinates Base) : Total ≃ₘ[ℝ] Total where
  toFun := a.onVertices
  invFun := a.symm.onVertices
  left_inv := a.undo_vertices
  right_inv := a.symm.undo_vertices
  contMDiff_toFun := a.smooth_onVertices.contMDiff
  contMDiff_invFun := a.symm.smooth_onVertices.contMDiff

theorem onVertices_interior (a : DiskCoordinates Base) (z : Total) :
    a.onVertices z ∈ configurationInterior ↔ z ∈ configurationInterior := by
  change _ ∈ Ioo 0 1 ×ˢ Ioo 0 1 ∧ Function.Injective (vertex _) ↔ _
  rw [parameter_onVertices, vertex_onVertices]
  exact and_congr_right' ⟨fun h ↦ Function.Injective.of_comp h, fun h ↦ (a.map (parameter z)).injective.comp h⟩

theorem det_onVertices_pos (a : DiskCoordinates Base) {r : ℝ} (hr : r < 1)
    (ha : ∀ q ∈ square, FixedOutside (a.map q) r) (z : Total) :
    0 < (fderiv ℝ a.onVertices z).det := by
  let J (z : Total) := (fderiv ℝ a.onVertices z).det
  have hJ : Continuous J := ContinuousLinearMap.continuous_det.comp
    (a.smooth_onVertices.continuous_fderiv (by simp))
  have hn (v : Total) : J v ≠ 0 := by
    let e : Total ≃L[ℝ] Total := a.configurationDiffeo.mfderivToContinuousLinearEquiv (by simp) v
    have he : (e : Total →L[ℝ] Total) = fderiv ℝ a.onVertices v := mfderiv_eq_fderiv
    change (fderiv ℝ a.onVertices v).det ≠ 0
    rw [← he]
    exact fun h ↦ LinearMap.det_eq_zero_iff_ker_ne_bot.mp h (LinearMap.ker_eq_bot.mpr e.injective)
  let x := EuclideanSpace.basisFun (Fin 4) ℝ 0
  let w := configBlocks.symm ((1/2,1/2),fun _ ↦ x)
  have hw : parameter w ∈ openSquare := by rw [parameter_blocks_symm]; norm_num [openSquare]
  have hx (i : Fin 4) : r < ‖vertex w i‖ := by simp [w,vertex_blocks_symm,x, hr]
  have hq : Continuous parameter := continuous_fst.comp configBlocks.continuous
  have hnear : ∀ᶠ z' in 𝓝 w, parameter z' ∈ openSquare :=
    ((isOpen_Ioo.prod isOpen_Ioo).preimage hq).mem_nhds hw
  have hfar (i : Fin 4) : ∀ᶠ z' in 𝓝 w, r < ‖vertex z' i‖ := by
    have hv : Continuous (fun z' ↦ vertex z' i) :=
      (continuous_apply i).comp (continuous_snd.comp configBlocks.continuous)
    exact (isOpen_lt continuous_const hv.norm).mem_nhds (hx i)
  have hid : a.onVertices =ᶠ[𝓝 w] id := by
    filter_upwards [hnear,eventually_all.mpr hfar] with z' hp hv
    apply configBlocks.injective
    exact Prod.ext (parameter_onVertices a z') ((vertex_onVertices a z').trans (funext fun i ↦
      ha (parameter z') ⟨Ioo_subset_Icc_self hp.1,Ioo_subset_Icc_self hp.2⟩ _ (hv i)))
  have h1 : J w = 1 := by
    change (fderiv ℝ a.onVertices w).det = 1
    rw [hid.fderiv_eq, fderiv_id]
    exact LinearMap.det_id
  by_contra! hz
  obtain ⟨v,hv⟩ := intermediate_value_univ z w hJ (show (0:ℝ) ∈ Icc (J z) (J w) from ⟨hz,h1 ▸ zero_le_one⟩)
  exact hn v hv

end DiskCoordinates

/-- Change only the two base coordinates of a configuration. -/
def onBase (h : Base → Base) (z : Total) : Total :=
  configBlocks.symm (h (parameter z),vertex z)

theorem det_onBase {h : Base → Base} {z : Total} (hh : DifferentiableAt ℝ h (parameter z)) :
    (fderiv ℝ (onBase h) z).det = (fderiv ℝ h (parameter z)).det := by
  let L := fderiv ℝ h (parameter z)
  let A := L.prodMap (ContinuousLinearMap.id ℝ (Fin 4 → E))
  have hb := (hh.hasFDerivAt.prodMap (configBlocks z) ((ContinuousLinearMap.id ℝ (Fin 4 → E)).hasFDerivAt
    (x := vertex z))).comp z configBlocks.hasFDerivAt
  have H := (configBlocks.symm.hasFDerivAt.comp z hb).fderiv
  change fderiv ℝ (onBase h) z =
    configBlocks.symm.toContinuousLinearMap.comp (A.comp configBlocks.toContinuousLinearMap) at H
  rw [H]
  change LinearMap.det (configBlocks.symm.toLinearEquiv.toLinearMap ∘ₗ A.toLinearMap ∘ₗ
    configBlocks.toLinearEquiv.toLinearMap) = _
  refine (LinearMap.det_conj A.toLinearMap configBlocks.symm.toLinearEquiv).trans ?_
  change LinearMap.det (L.toLinearMap.prodMap (LinearMap.id : (Fin 4 → E) →ₗ[ℝ] (Fin 4 → E))) = _
  simp [LinearMap.det_prodMap,L]

def diskConfigurations : Set Total := {z | parameter z ∈ openDisk ∧ Injective (vertex z)}

/-- The full change of configuration coordinates, including the base. -/
def diskChart (a : DiskCoordinates Base) : Total → Total := onBase chart ∘ a.onVertices

theorem diskChart_blocks (a : DiskCoordinates Base) (z : Total) :
    parameter (diskChart a z) = chart (parameter z) ∧
    vertex (diskChart a z) = fun i ↦ a.map (parameter z) (vertex z i) := by
  simp [diskChart, onBase, parameter_blocks_symm, vertex_blocks_symm,
    DiskCoordinates.parameter_onVertices, DiskCoordinates.vertex_onVertices]

theorem smooth_onBase {h : Base → Base} (hh : ContDiff ℝ ∞ h) : ContDiff ℝ ∞ (onBase h) :=
  configBlocks.symm.contDiff.comp ((hh.comp (contDiff_fst.comp configBlocks.contDiff)).prodMk
    (contDiff_snd.comp configBlocks.contDiff))

theorem smooth_diskChart (a : DiskCoordinates Base) : ContDiff ℝ ∞ (diskChart a) :=
  (smooth_onBase smooth_chart).comp a.smooth_onVertices

theorem diskChart_injOn (a : DiskCoordinates Base) : InjOn (diskChart a) configurationInterior := by
  intro z hz z' hz' he
  have hq := congrArg parameter he
  rw [(diskChart_blocks a z).1,(diskChart_blocks a z').1] at hq
  have hp : parameter z = parameter z' := chart_injOn hz.1 hz'.1 hq
  apply configBlocks.injective
  apply Prod.ext hp
  funext i
  apply (a.map (parameter z)).injective
  have hv := congrFun (congrArg vertex he) i
  rwa [(diskChart_blocks a z).2,(diskChart_blocks a z').2, ← hp] at hv

theorem diskChart_image (a : DiskCoordinates Base) :
    diskChart a '' configurationInterior = diskConfigurations := by
  apply Subset.antisymm
  · rintro _ ⟨z,hz,rfl⟩
    change parameter _ ∈ openDisk ∧ Injective (vertex _)
    rw [(diskChart_blocks a z).1,(diskChart_blocks a z).2]
    exact ⟨chart_open hz.1,(a.map _).injective.comp hz.2⟩
  · intro w hw
    obtain ⟨q,hq,hqw⟩ := chart_surjOn hw.1
    let v := (a.map q).symm ∘ vertex w
    let z := configBlocks.symm (q,v)
    have hp : parameter z = q := parameter_blocks_symm _
    have hx : vertex z = v := vertex_blocks_symm _
    refine ⟨z,⟨hp ▸ hq,hx ▸ (a.map q).symm.injective.comp hw.2⟩,?_⟩
    apply configBlocks.injective
    refine Prod.ext ((diskChart_blocks a z).1.trans (by rwa [hp])) ?_
    change vertex _ = _
    simp [(diskChart_blocks a z).2,hp,hx,v]
    rfl

theorem det_diskChart_pos (a : DiskCoordinates Base) {r : ℝ} (hr : r < 1)
    (ha : ∀ q ∈ square, FixedOutside (a.map q) r) {z : Total} (hz : z ∈ configurationInterior) :
    0 < (fderiv ℝ (diskChart a) z).det := by
  rw [diskChart,fderiv_comp z ((smooth_onBase smooth_chart).differentiable (by simp) _)
    (a.smooth_onVertices.differentiable (by simp) _)]
  change 0 < LinearMap.det (_ ∘ₗ _)
  rw [LinearMap.det_comp]
  exact mul_pos (by
    change 0 < (fderiv ℝ (onBase chart) (a.onVertices z)).det
    rw [det_onBase (smooth_chart.differentiable (by simp) _),a.parameter_onVertices]
    exact det_chart_pos hz.1) (a.det_onVertices_pos hr ha z)

/-- Oriented change of variables directly on the frozen eighteen-dimensional space. -/
theorem integral_diskChart (a : DiskCoordinates Base) {r : ℝ} (hr : r < 1)
    (ha : ∀ q ∈ square, FixedOutside (a.map q) r) (f : Total → ℝ) :
    (∫ z in diskConfigurations, f z) =
      ∫ z in configurations, (fderiv ℝ (diskChart a) z).det * f (diskChart a z) := by
  rw [setIntegral_congr_set Submission.Obl.Configuration__tetrahedronSignedAreaFormula.configurations_ae_interior,
    ← diskChart_image a, integral_image_eq_integral_abs_det_fderiv_smul volume
      Submission.Obl.Configuration__tetrahedronSignedAreaFormula.open_configurationInterior.measurableSet (fun z _ ↦
        ((smooth_diskChart a).differentiable (by simp) z).hasFDerivAt.hasFDerivWithinAt)
      (diskChart_injOn a)]
  exact setIntegral_congr_fun Submission.Obl.Configuration__tetrahedronSignedAreaFormula.open_configurationInterior.measurableSet
    (fun _ hz ↦ by rw [abs_of_pos (det_diskChart_pos a hr ha hz),smul_eq_mul])

end
end Submission.Obl.Surgery__cutTorusClutchingPeriod
