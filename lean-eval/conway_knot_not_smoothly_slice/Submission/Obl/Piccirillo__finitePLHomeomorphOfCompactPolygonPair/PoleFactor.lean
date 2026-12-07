import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ConeFactor
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.PoleCone
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.RealizeFrame
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ShrinkPole

-- Adapted from same-tree o154/x0408, SinglePole.lean at 4ad14dd.
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.AxialGerm

open Set Metric Filter LeanEval.KnotTheory
open scoped Topology
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Radial (homogeneous_ext)

private theorem add_axis (s t : ℝ) : axialPoint s + axialPoint t = axialPoint (s+t) := by
  ext i
  fin_cases i <;> simp [axialPoint]

private noncomputable def axisTranslation (t : ℝ) := AffineEquiv.constVAdd ℝ R3 (axialPoint t)

private noncomputable def centerChart (t : ℝ) := (axisTranslation t).toContinuousAffineEquiv.toHomeomorph

private theorem center_apply (t : ℝ) (x : R3) : centerChart t x = x + axialPoint t := add_comm ..

private theorem center_symm_axis (t s : ℝ) : (centerChart t).symm (axialPoint s) = axialPoint (s-t) := by
  apply (centerChart t).symm_apply_eq.mpr
  rw [center_apply,add_axis,sub_add_cancel]

private theorem center_limit (t : ℝ) : Tendsto (centerChart t).symm (𝓝 (axialPoint t)) (𝓝 0) := by
  have z : axialPoint 0 = 0 := by ext i; fin_cases i <;> rfl
  simpa only [center_symm_axis,sub_self,z] using (centerChart t).symm.continuous.tendsto (axialPoint t)

private theorem translate_axial_support (t : ℝ) (W : R3 ≃ₜ R3) (sW : SupportedIn W univ)
    (lW : EqOn W id (range axialPoint)) :
    let e := centerChart t
    let H := (e.symm.trans W).trans e
    SupportedIn H univ ∧ EqOn H id (range axialPoint) := by
  dsimp only
  let e := centerChart t
  obtain ⟨K,cK,_,off⟩ := sW
  refine ⟨⟨e '' K,cK.image e.continuous,subset_univ _,?_⟩,?_⟩
  · intro x hx
    have out : e.symm x ∉ K := fun hk => hx ⟨_,hk,e.apply_symm_apply x⟩
    change e (W (e.symm x)) = x
    rw [off out,id_eq,e.apply_symm_apply]
  · rintro _ ⟨s,rfl⟩
    have h : e.symm (axialPoint s) ∈ range axialPoint := ⟨s-t,(center_symm_axis t s).symm⟩
    change e (W (e.symm (axialPoint s))) = axialPoint s
    rw [lW h,id_eq,e.apply_symm_apply]

/-- Factor an arbitrary line-fixing PL germ at a marked pole into a single
affine equivalence fixing the whole line and a line-fixing homeomorphism
supported in any given ball at the pole. -/
theorem factor_axial_pole (h : R3 ≃ₜ R3) (t : ℝ) (pl : Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.HasAffineFormulasAt h (axialPoint t))
    (axis : ∀ᶠ s in 𝓝 t, h (axialPoint s) = axialPoint s) {r : ℝ} (hr : 0 < r) :
    ∃ (A : R3 ≃ᵃ[ℝ] R3) (u : R3 ≃ₜ R3), EqOn A id (range axialPoint) ∧
      SupportedIn u (ball (axialPoint t) r) ∧ EqOn u id (range axialPoint) ∧
      ∀ᶠ x in 𝓝 (axialPoint t), h x = A (u x) := by
  let a := axialPoint t
  have ha : h a = a := mem_of_mem_nhds axis
  obtain ⟨M,cM,_,hom,near⟩ := conical_point_chart h a pl
  have z : axialPoint 0 = 0 := by ext i; fin_cases i <;> rfl
  have cax : Continuous axialPoint := by unfold axialPoint; fun_prop
  have ta : Tendsto axialPoint (𝓝 0) (𝓝 0) := z ▸ cax.tendsto 0
  have ts : Tendsto (fun s : ℝ => s+t) (𝓝 0) (𝓝 t) := by
    have c : Continuous (fun s : ℝ => s+t) := continuous_id.add continuous_const
    simpa only [zero_add] using c.tendsto 0
  have ax : (fun s => M (axialPoint s)) = axialPoint := by
    apply homogeneous_ext (fun c hc s => ?_) (fun c _ s => (axial_smul c s).symm)
    · filter_upwards [near.comp_tendsto ta,ts axis] with s hs he
      change M (axialPoint s) = h (axialPoint s+a)-h a at hs
      rw [hs,ha,show axialPoint s+a=axialPoint (s+t) from add_axis s t,he,←add_axis,add_sub_cancel_right]
    · change M (axialPoint (c*s)) = c • M (axialPoint s)
      rw [←axial_smul,hom c hc]
  obtain ⟨B,W,bv,sW,lW,factor⟩ := reduce_axial_cone M cM hom (by rintro _ ⟨s,rfl⟩; exact congrFun ax s)
  let E := axisTranslation t
  let e := centerChart t
  let A := (E.symm.trans B.toAffineEquiv).trans E
  let H := (e.symm.trans W).trans e
  have la : EqOn A id (range axialPoint) := by
    rintro _ ⟨s,rfl⟩
    have bs (d : ℝ) : B (axialPoint d) = axialPoint d := by
      rw [←show d • axialPoint 1 = axialPoint d by rw [axial_smul,mul_one],map_smul,bv]
    change e (B (e.symm (axialPoint s))) = axialPoint s
    rw [show e.symm (axialPoint s) = axialPoint (s-t) from center_symm_axis t s,bs,center_apply,add_axis,sub_add_cancel]
  obtain ⟨sH,lH⟩ := translate_axial_support t W sW lW
  obtain ⟨u,su,lu,eu⟩ := localize_fixed_line_germ H sH lH t hr
  refine ⟨A,u,la,su,lu,?_⟩
  filter_upwards [eu,near.comp_tendsto (center_limit t),(center_limit t).eventually factor] with x ux mx fx
  change M (e.symm x) = h (e.symm x+a)-h a at mx
  have plus : e.symm x+a = x := (center_apply t (e.symm x)).symm.trans (e.apply_symm_apply x)
  rw [plus,ha] at mx
  change u x = e (W (e.symm x)) at ux
  change h x = e (B (e.symm (u x)))
  rw [ux,e.symm_apply_apply,←show M (e.symm x) = B (W (e.symm x)) from fx,mx,center_apply,sub_add_cancel]

/-- For an affine equivalence fixing the axis pointwise, a positive
determinant suffices to realize its germ with arbitrarily small support. -/
theorem supported_axial_affine (A : R3 ≃ᵃ[ℝ] R3) (lA : EqOn A id (range axialPoint))
    (positive : 0 < A.linear.toLinearMap.det) (t : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ u : R3 ≃ₜ R3, SupportedIn u (ball (axialPoint t) r) ∧
      EqOn u id (range axialPoint) ∧ ⇑u =ᶠ[𝓝 (axialPoint t)] A := by
  let v := axialPoint 1
  have nv : v ≠ 0 := by intro e; have h := congrArg (fun x : R3 => x 1) e; norm_num [v,axialPoint] at h
  have z : axialPoint 0 = 0 := by ext i; fin_cases i <;> rfl
  have az : A 0 = 0 := z ▸ lA (mem_range_self 0)
  have linear (x : R3) : A x = A.linear x := by
    simpa only [vadd_eq_add,add_zero,az] using A.map_vadd (0:R3) x
  have bv : A.linear v = v := (linear v).symm.trans (lA (mem_range_self 1))
  obtain ⟨G,sG,line,ge⟩ := supported_fixed_vector_frame v nv A.linear bv positive
  have lG : EqOn G id (range axialPoint) := by
    rintro _ ⟨s,rfl⟩
    simpa only [v,axial_smul,mul_one,id_eq] using line s
  let e := centerChart t
  let H := (e.symm.trans G).trans e
  obtain ⟨sH,lH⟩ := translate_axial_support t G sG lG
  obtain ⟨u,su,lu,eu⟩ := localize_fixed_line_germ H sH lH t hr
  refine ⟨u,su,lu,?_⟩
  filter_upwards [eu,ge.comp_tendsto (center_limit t)] with x hx gx
  change u x = e (G (e.symm x)) at hx
  have val := A.map_vadd (axialPoint t) (e.symm x)
  change A (e.symm x+axialPoint t)=A.linear (e.symm x)+A (axialPoint t) at val
  rw [←show e (e.symm x) = e.symm x + axialPoint t from center_apply t _,e.apply_symm_apply,lA (mem_range_self t),id_eq] at val
  change u x = A x
  rw [hx,show G (e.symm x) = A.linear (e.symm x) from gx,center_apply,val]

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.AxialGerm
