import Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors.BoundedChart
import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.CutPanelMaps
import Mathlib.MeasureTheory.Function.JacobianOneDim

/- Adapted from this LOT tree, o003, x0014 at dbe9e41, PanelCoordinates.lean. -/

/-! # Four-point coordinate changes induced by the panel maps -/

namespace Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.PanelCoordinates

open Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors
open Set Filter Topology
open Submission.Lib Submission.Lib.TetrahedronIntegral Submission.Lib.TetrahedronTorus
open Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels
open scoped ContDiff Manifold

noncomputable section

abbrev Points := Fin 4 → E
abbrev Data := Base × Points

def pack : Data ≃L[ℝ] Total := LinearEquiv.toContinuousLinearEquiv {
  toFun := fun z ↦ packConfiguration z.1 z.2
  invFun := fun w ↦ (parameter w,vertex w)
  left_inv := fun z ↦ Prod.ext rfl (funext (vertex_packConfiguration z.1 z.2))
  right_inv := packConfiguration_eta
  map_add' := by intro x y; ext j; fin_cases j <;> rfl
  map_smul' := by intro c y; ext j; fin_cases j <;> rfl
}

def radialData (h : ℝ → ℝ) : Data → Data := Prod.map (Prod.map h id) id
def radial (h : ℝ → ℝ) : Total → Total := pack ∘ radialData h ∘ pack.symm

theorem radial_formula (h : ℝ → ℝ) (z : Total) : radial h z =
    packConfiguration (CutPanelMaps.base h (parameter z)) (vertex z) := rfl

theorem smooth_radial {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) : ContDiff ℝ ∞ (radial h) :=
  pack.contDiff.comp (((hh.prodMap contDiff_id).prodMap contDiff_id).comp pack.symm.contDiff)

theorem radial_projection (h : ℝ → ℝ) (e : Fin 6) :
    CutPanelMaps.pair h ∘ edgeProjection e = edgeProjection e ∘ radial h := by
  funext z
  simp [Function.comp_apply,edgeProjection,radial_formula,CutPanelMaps.pair]

theorem radial_det {h : ℝ → ℝ} {z : Total} (hh : DifferentiableAt ℝ h (parameter z).1) :
    (fderiv ℝ (radial h) z).det = deriv h (parameter z).1 := by
  let u := pack.symm z
  let A := ContinuousLinearMap.toSpanSingleton ℝ (deriv h (parameter z).1)
  let B := (A.prodMap (ContinuousLinearMap.id ℝ ℝ)).prodMap (ContinuousLinearMap.id ℝ Points)
  have hB : HasFDerivAt (radialData h) B u :=
    (hh.hasDerivAt.hasFDerivAt.prodMap u.1 (hasFDerivAt_id _)).prodMap u (hasFDerivAt_id _)
  have hD := pack.hasFDerivAt.comp z (hB.comp z pack.symm.hasFDerivAt)
  rw [show fderiv ℝ (radial h) z = _ from hD.fderiv]
  change LinearMap.det (pack.toLinearEquiv.toLinearMap ∘ₗ B.toLinearMap ∘ₗ pack.toLinearEquiv.symm.toLinearMap) = _
  rw [LinearMap.det_conj]
  change LinearMap.det ((A.toLinearMap.prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ)).prodMap (LinearMap.id : Points →ₗ[ℝ] Points)) = _
  rw [LinearMap.det_prodMap,LinearMap.det_prodMap,LinearMap.det_id,LinearMap.det_id,mul_one,mul_one]
  exact ContinuousLinearMap.det_toSpanSingleton _

def fiberData (T : CutTorus) (u : Data) : Data := (u.1,fun i ↦ T.clutch u.1.2 (u.2 i))
def fiber (T : CutTorus) : Total → Total := pack ∘ fiberData T ∘ pack.symm

theorem smooth_fiberData (T : CutTorus) : ContDiff ℝ ∞ (fiberData T) :=
  contDiff_fst.prodMk (contDiff_pi.mpr fun i ↦ T.smooth_clutch.comp
    ((contDiff_snd.comp contDiff_fst).prodMk ((contDiff_apply ℝ (fun _ : Fin 4 ↦ E) i).comp contDiff_snd)))

theorem smooth_fiber (T : CutTorus) : ContDiff ℝ ∞ (fiber T) :=
  pack.contDiff.comp ((smooth_fiberData T).comp pack.symm.contDiff)

theorem fiber_formula (T : CutTorus) (z : Total) : fiber T z =
    packConfiguration (parameter z) (fun i ↦ T.clutch (parameter z).2 (vertex z i)) := rfl

theorem fiber_projection (T : CutTorus) (e : Fin 6) :
    CutPanelMaps.fiberPair T ∘ edgeProjection e = edgeProjection e ∘ fiber T := by
  funext z
  simp [Function.comp_apply,edgeProjection,fiber_formula,CutPanelMaps.fiberPair]

theorem fiber_injective (T : CutTorus) : Function.Injective (fiber T) := by
  intro z w h
  have hq := congrArg Prod.fst (pack.injective h)
  change parameter z = parameter w at hq
  have he := congrArg Prod.snd (pack.injective h)
  have hy : vertex z = vertex w := by
    funext i
    have hi := congrFun he i
    change T.clutch (parameter z).2 (vertex z i) = T.clutch (parameter w).2 (vertex w i) at hi
    rw [hq] at hi
    exact (T.clutch _).injective hi
  exact pack.symm.injective (Prod.ext hq hy)

theorem fiber_surjective (T : CutTorus) : Function.Surjective (fiber T) := by
  intro z
  refine ⟨packConfiguration (parameter z) (fun i ↦ (T.clutch (parameter z).2).symm (vertex z i)),?_⟩
  rw [fiber_formula]
  simp only [parameter_packConfiguration,vertex_packConfiguration,Diffeomorph.apply_symm_apply,packConfiguration_eta]

theorem fiberData_derivative_injective (T : CutTorus) (u : Data) :
    Function.Injective (fderiv ℝ (fiberData T) u) := by
  let L := fderiv ℝ (fiberData T) u
  have hL := ((smooth_fiberData T).differentiable (by simp) u).hasFDerivAt
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨v,y⟩ hv
  change L (v,y) = 0 at hv
  have hbase : (ContinuousLinearMap.fst ℝ Base Points).comp L = ContinuousLinearMap.fst ℝ Base Points :=
    hL.fst.unique hasFDerivAt_fst
  have hv₀ : v = 0 := by
    have he := DFunLike.congr_fun hbase (v,y)
    change (L (v,y)).1 = v at he
    simpa [hv] using he.symm
  subst v
  let inverseSlice (Y : Points) : Points := fun i ↦ (T.clutch u.1.2).symm (Y i)
  have hi : ContDiff ℝ ∞ inverseSlice := by
    apply contDiff_pi.mpr
    intro i
    exact ((T.clutch u.1.2).symm.contMDiff.contDiff).comp (contDiff_apply ℝ (fun _ : Fin 4 ↦ E) i)
  have hvertical : HasFDerivAt (fiberData T ∘ Prod.mk u.1) (L.comp (ContinuousLinearMap.inr ℝ Base Points)) u.2 :=
    hL.comp u.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) u.1 u.2)
  have hback := (hi.differentiable (by simp) _).hasFDerivAt.comp u.2 hvertical.snd
  have he : inverseSlice ∘ (fun x : Points ↦ ((fiberData T ∘ Prod.mk u.1) x).2) = id := by
    funext Y i
    exact (T.clutch _).symm_apply_apply _
  rw [he] at hback
  have hy := DFunLike.congr_fun (hback.unique (hasFDerivAt_id _)) y
  change fderiv ℝ inverseSlice _ (L (0,y)).2 = y at hy
  rw [hv] at hy
  have hy₀ : y = 0 := by simpa using hy.symm
  simp [hy₀]

theorem fiber_det_ne (T : CutTorus) (z : Total) : (fderiv ℝ (fiber T) z).det ≠ 0 := by
  let u := pack.symm z
  let L := fderiv ℝ (fiberData T) u
  have hL := ((smooth_fiberData T).differentiable (by simp) u).hasFDerivAt
  have hD := pack.hasFDerivAt.comp z (hL.comp z pack.symm.hasFDerivAt)
  rw [show fderiv ℝ (fiber T) z = _ from hD.fderiv]
  change LinearMap.det (pack.toLinearEquiv.toLinearMap ∘ₗ L.toLinearMap ∘ₗ pack.toLinearEquiv.symm.toLinearMap) ≠ 0
  rw [LinearMap.det_conj,ne_eq,LinearMap.det_eq_zero_iff_ker_ne_bot,not_not]
  exact LinearMap.ker_eq_bot.mpr (fiberData_derivative_injective T u)

/-- The clutch fixes an open set of configurations where every vertex lies
outside the disk. Its everywhere nonzero Jacobian therefore has positive sign. -/
theorem fiber_det_pos (T : CutTorus) (z : Total) : 0 < (fderiv ℝ (fiber T) z).det := by
  let a : E := EuclideanSpace.single 0 (2:ℝ)
  have ha : 1 < ‖a‖ := by norm_num [a,EuclideanSpace.single]
  let Z := packConfiguration (0,1/2) (fun _ ↦ a)
  have hy : ∀ᶠ w in 𝓝 Z, ∀ i, 1 < ‖vertex w i‖ := by
    apply Filter.eventually_all.mpr
    intro i
    apply (continuousAt_const.eventually_lt (contDiff_vertex i).continuous.norm.continuousAt)
    simpa only [Z,vertex_packConfiguration] using ha
  have ht : ∀ᶠ w in 𝓝 Z, (parameter w).2 ∈ Ioo 0 1 :=
    ((contDiff_parameter.continuous.snd).continuousAt) (isOpen_Ioo.mem_nhds (by norm_num [Z]))
  have H : fiber T =ᶠ[𝓝 Z] id := by
    obtain ⟨c,hc,hfix⟩ := T.collar
    filter_upwards [hy,ht] with w hw hq
    rw [fiber_formula]
    have he (i : Fin 4) := (hfix ((0:ℝ),(parameter w).2) ⟨by simp, hq.1.le,hq.2.le⟩ (vertex w i) (hc.trans (hw i))).1
    exact (congrArg (packConfiguration (parameter w)) (funext he)).trans (packConfiguration_eta w)
  have hZ : (fderiv ℝ (fiber T) Z).det = 1 := by rw [H.fderiv_eq,fderiv_id]; exact LinearMap.det_id
  have hcont : Continuous (fun w ↦ (fderiv ℝ (fiber T) w).det) := ContinuousLinearMap.continuous_det.comp ((smooth_fiber T).continuous_fderiv (by simp))
  by_contra! h
  obtain ⟨w,hw⟩ := intermediate_value_univ z Z hcont (show (0:ℝ) ∈ Icc _ _ from ⟨h,by rw [hZ]; norm_num⟩)
  exact fiber_det_ne T w hw

def reflect (s : ℝ) : ℝ := 1-s
def opposite (T : CutTorus) : Total → Total := radial reflect ∘ fiber T
def oppositePair (T : CutTorus) : PairChart → PairChart := CutPanelMaps.pair reflect ∘ CutPanelMaps.fiberPair T

theorem smooth_reflect : ContDiff ℝ ∞ reflect := contDiff_const.sub contDiff_id
theorem smooth_opposite (T : CutTorus) : ContDiff ℝ ∞ (opposite T) :=
  (smooth_radial smooth_reflect).comp (smooth_fiber T)
theorem smooth_oppositePair (T : CutTorus) : ContDiff ℝ ∞ (oppositePair T) :=
  (CutPanelMaps.smooth_pair smooth_reflect).comp (CutPanelMaps.smooth_fiberPair T)

theorem opposite_det (T : CutTorus) (z : Total) : (fderiv ℝ (opposite T) z).det < 0 := by
  unfold opposite
  rw [fderiv_comp z ((smooth_radial smooth_reflect).differentiable (by simp) _) ((smooth_fiber T).differentiable (by simp) _)]
  change LinearMap.det (_ ∘ₗ _) < 0
  rw [LinearMap.det_comp]
  change (fderiv ℝ (radial reflect) (fiber T z)).det * (fderiv ℝ (fiber T) z).det < 0
  rw [radial_det (smooth_reflect.differentiable (by simp) _)]
  have hd (s : ℝ) : deriv reflect s = -1 := by
    have h : HasDerivAt reflect (0-1 : ℝ) s := (hasDerivAt_const s (1:ℝ)).sub (hasDerivAt_id s)
    simpa only [zero_sub] using h.deriv
  rw [hd]
  linarith [fiber_det_pos T z]

theorem opposite_projection (T : CutTorus) (i : Fin 6) :
    oppositePair T ∘ edgeProjection i = edgeProjection i ∘ opposite T := by
  unfold oppositePair opposite
  rw [Function.comp_assoc,fiber_projection,← Function.comp_assoc,radial_projection]
  rfl

end

end Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.PanelCoordinates
