-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/TangentChart.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.LinearGerm

open Set Filter Metric AffineMap
open scoped Topology
open Submission.Obl.Piccirillo__collarTriangulatedRegion
namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Radial

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A continuous selection among finitely many linear maps is positively
homogeneous, including when the chosen linear map is not unique. -/
theorem homogeneous_of_linear_selection {g : E → F} (hg : Continuous g)
    (S : Finset (E →ₗ[ℝ] F)) (hS : ∀ x, ∃ L ∈ S, g x = L x) :
    ∀ (a : ℝ), 0 ≤ a → ∀ x, g (a • x) = a • g x := by
  intro a ha x
  rcases ha.eq_or_lt with rfl | hpos
  · obtain ⟨L,_,hL⟩ := hS 0
    simp [hL]
  let f (u : ℝ) := u⁻¹ • g (u • x)
  have cf : ContinuousOn f (Ioi (0:ℝ)) := ((continuousOn_id (s := Ioi (0:ℝ))).inv₀
    (fun _ h => h.ne')).smul ((hg.comp (continuous_id.smul continuous_const)).continuousOn)
  have hs : f '' Ioi (0:ℝ) ⊆ (fun L : E →ₗ[ℝ] F => L x) '' (S : Set (E →ₗ[ℝ] F)) := by
    rintro _ ⟨u,hu,rfl⟩
    obtain ⟨L,hL,he⟩ := hS (u • x)
    exact ⟨L,hL,by simp only [f,he,map_smul,inv_smul_smul₀ (show 0 < u from hu).ne']⟩
  have hsub := (isPreconnected_Ioi.image f cf).isDiscrete_iff_subsingleton.mp
    (((S.finite_toSet.image _).subset hs).isDiscrete)
  have he := hsub (show f a ∈ _ from ⟨a,hpos,rfl⟩) (show f 1 ∈ _ from ⟨1,(zero_lt_one : (0:ℝ)<1),rfl⟩)
  simpa only [f,inv_one,one_smul,smul_inv_smul₀ hpos.ne'] using congrArg (fun y : F => a • y) he

/-- A finite affine germ has a global positively homogeneous representative,
with only the linear parts of its original formulas. -/
theorem extend_linear_germ [FiniteDimensional ℝ E] {f : E → F}
    (hc : Continuous f) (hf : Formulas f) (p : E) :
    ∃ g : E → F, Continuous g ∧ Formulas g ∧
      (∀ t : ℝ, 0 ≤ t → ∀ x, g (t • x) = t • g x) ∧
      (g =ᶠ[𝓝 0] fun x => f (x+p) - f p) := by
  classical
  obtain ⟨S,hS⟩ := linear_selections_near hc hf p
  obtain ⟨δ,hδ,hin⟩ := Metric.mem_nhds_iff.mp hS
  obtain ⟨r,hr,hray⟩ := linear_on_short_rays hc hf p
  let b := min δ 1
  have hb : 0 < b := lt_min hδ zero_lt_one
  let c (x : E) := b / (1+‖x‖)
  have hden (x : E) : 0 < 1+‖x‖ := by positivity
  have cp (x : E) : 0 < c x := div_pos hb (hden x)
  have c1 (x : E) : c x ≤ 1 := (div_le_one (hden x)).mpr ((min_le_right δ 1).trans (by linarith [norm_nonneg x]))
  have cc : Continuous c := continuous_const.div (continuous_const.add continuous_norm) (fun x => (hden x).ne')
  have cin (x : E) : c x • x + p ∈ ball p δ := by
    rw [mem_ball,dist_eq_norm,add_sub_cancel_right,norm_smul,Real.norm_eq_abs,abs_of_pos (cp x)]
    have hb' := mul_lt_mul_of_pos_left (show ‖x‖ < 1+‖x‖ by linarith) (cp x)
    exact hb'.trans_le ((div_mul_cancel₀ b (hden x).ne').le.trans (min_le_left δ 1))
  let g (x : E) := (c x)⁻¹ • (f (c x • x + p) - f p)
  have cg : Continuous g := (cc.inv₀ (fun x => (cp x).ne')).smul
    ((hc.comp ((cc.smul continuous_id).add continuous_const)).sub continuous_const)
  have gl (x : E) : ∃ L ∈ S, g x = L x := by
    obtain ⟨L,hL,he⟩ := hin (cin x)
    exact ⟨L,hL,by simp only [g,he,add_sub_cancel_right,map_smul,inv_smul_smul₀ (cp x).ne']⟩
  refine ⟨g,cg,⟨S.image LinearMap.toAffineMap,fun x => ?_⟩,homogeneous_of_linear_selection cg S gl,?_⟩
  · obtain ⟨L,hL,he⟩ := gl x
    exact ⟨L.toAffineMap,Finset.mem_image_of_mem _ hL,he⟩
  · filter_upwards [ball_mem_nhds (0:E) hr] with x hx
    have hy : x+p ∈ ball p r := by simpa [mem_ball,dist_eq_norm] using hx
    have he := hray (x+p) hy (c x) ⟨(cp x).le,c1 x⟩
    simp only [lineMap_apply_module',add_sub_cancel_right] at he
    change (c x)⁻¹ • (f (c x • x+p) - f p) = _
    rw [he,add_sub_cancel_right,inv_smul_smul₀ (cp x).ne']

/-- Homogeneous maps agreeing near the origin agree on every ray. -/
theorem homogeneous_ext {f g : E → F}
    (hf : ∀ t : ℝ, 0 ≤ t → ∀ x, f (t • x) = t • f x)
    (hg : ∀ t : ℝ, 0 ≤ t → ∀ x, g (t • x) = t • g x) (he : f =ᶠ[𝓝 0] g) :
    f = g := by
  obtain ⟨r,hr,hh⟩ := Metric.mem_nhds_iff.mp he
  funext x
  let t := r / (1+‖x‖)
  have hd : 0 < 1+‖x‖ := by positivity
  have ht : 0 < t := div_pos hr hd
  have hm : t • x ∈ ball (0:E) r := by
    rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos ht]
    exact (mul_lt_mul_of_pos_left (show ‖x‖ < 1+‖x‖ by linarith) ht).trans_eq (div_mul_cancel₀ r hd.ne')
  exact (smul_right_injective F ht.ne') ((hf t ht.le x).symm.trans ((hh hm).trans (hg t ht.le x)))

/-- A two-sided PL chart at any point agrees, after translation, with a
global homogeneous two-sided PL chart throughout a neighborhood of zero. -/
theorem tangent_chart [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (e : E ≃ₜ F) (he : AffineCharts e) (p : E) :
    ∃ g : E ≃ₜ F, AffineCharts g ∧ g 0 = 0 ∧
      (∀ t : ℝ, 0 ≤ t → ∀ x, g (t • x) = t • g x) ∧
      ((g : E → F) =ᶠ[𝓝 0] fun x => e (x+p)-e p) := by
  obtain ⟨u,uc,uf,uh,ue⟩ := extend_linear_germ e.continuous he.forward p
  obtain ⟨v,vc,vf,vh,ve⟩ := extend_linear_germ e.symm.continuous he.backward (e p)
  have u0 : u 0 = 0 := by simpa using uh 0 le_rfl (0:E)
  have v0 : v 0 = 0 := by simpa using vh 0 le_rfl (0:F)
  have h1 : v ∘ u = _root_.id := by
    apply homogeneous_ext (fun t ht x => by simp only [Function.comp_apply,uh t ht,vh t ht]) (fun _ _ _ => rfl)
    filter_upwards [ue,ve.comp_tendsto (u0 ▸ uc.continuousAt : Tendsto u (𝓝 0) (𝓝 0))] with x hx hv
    change v (u x) = x
    simp only [Function.comp_apply] at hv
    rw [hv,hx,sub_add_cancel,e.symm_apply_apply,e.symm_apply_apply,add_sub_cancel_right]
  have h2 : u ∘ v = _root_.id := by
    apply homogeneous_ext (fun t ht x => by simp only [Function.comp_apply,vh t ht,uh t ht]) (fun _ _ _ => rfl)
    filter_upwards [ve,ue.comp_tendsto (v0 ▸ vc.continuousAt : Tendsto v (𝓝 0) (𝓝 0))] with x hx hu
    change u (v x) = x
    simp only [Function.comp_apply] at hu
    rw [hu,hx,e.symm_apply_apply,sub_add_cancel,e.apply_symm_apply,add_sub_cancel_right]
  let g : E ≃ₜ F := {
    toFun := u, invFun := v, continuous_toFun := uc, continuous_invFun := vc
    left_inv := fun x => congrFun h1 x
    right_inv := fun x => congrFun h2 x }
  exact ⟨g,⟨uf,vf⟩,u0,uh,ue⟩

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Radial
