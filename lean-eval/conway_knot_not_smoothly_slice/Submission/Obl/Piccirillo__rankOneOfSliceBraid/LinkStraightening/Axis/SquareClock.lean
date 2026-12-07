-- Adapted from this LOT tree, o154/6b16d33 at 6b16d33, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/SquareClock.lean.
import Submission.Obl.Piccirillo__collarTriangulatedRegion.Formulas

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.SquareClock

open Set Metric Filter
open scoped Topology
open Submission.Obl.Piccirillo__collarTriangulatedRegion

abbrev V := Fin 2 → ℝ
abbrev Rim := sphere (0 : V) 1

noncomputable section

private def direction (x : ({0}ᶜ : Set V)) : Rim := (homeomorphUnitSphereProd V x).1

private theorem dir_val (x : ({0}ᶜ : Set V)) : (direction x : V) = ‖x.val‖⁻¹ • x.val := by
  simp [direction]

private theorem dir_cont : Continuous direction := (homeomorphUnitSphereProd V).continuous.fst

private def cone (f : Rim → Rim) (x : V) : V :=
  if h : x = 0 then 0 else ‖x‖ • (f (direction ⟨x,h⟩) : V)

private theorem cone_norm (f : Rim → Rim) (x : V) : ‖cone f x‖ = ‖x‖ := by
  by_cases h : x = 0
  · simp [cone,h]
  · have n := mem_sphere_zero_iff_norm.mp (f (direction ⟨x,h⟩)).2
    simp [cone,h,norm_smul,n]

private theorem cone_nonzero (f : Rim → Rim) {x : V} (h : x ≠ 0) : cone f x ≠ 0 :=
  norm_ne_zero_iff.mp ((cone_norm f x).symm ▸ (norm_ne_zero_iff.mpr h))

private theorem dir_cone (f : Rim → Rim) (x : V) (h : x ≠ 0) :
    direction ⟨cone f x,cone_nonzero f h⟩ = f (direction ⟨x,h⟩) := by
  apply Subtype.ext
  rw [dir_val,cone_norm]
  simp [cone,h,smul_smul]

private theorem cone_cont {f : Rim → Rim} (cf : Continuous f) : Continuous (cone f) := by
  have on : ContinuousOn (cone f) ({0}ᶜ : Set V) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact (continuous_subtype_val.norm.smul (continuous_subtype_val.comp (cf.comp dir_cont))).congr
      (fun x => by change ‖x.val‖ • _ = cone f x.val; simp [cone,show x.val ≠ 0 from x.2])
  apply continuous_iff_continuousAt.mpr
  intro x
  rcases eq_or_ne x 0 with rfl | h
  · rw [Metric.continuousAt_iff]
    intro d hd
    exact ⟨d,hd,fun y hy => by simpa only [show cone f 0 = 0 by simp [cone],dist_zero_right,cone_norm] using hy⟩
  · exact (on x h).continuousAt (isClosed_singleton.isOpen_compl.mem_nhds h)

/-- Radially extend a reparametrization of the boundary of a square. -/
def extend (e : Rim ≃ₜ Rim) : V ≃ₜ V where
  toFun := cone e
  invFun := cone e.symm
  left_inv x := by
    by_cases h : x = 0
    · simp [h,cone]
    · rw [cone,dite_eq_right (cone_nonzero e h),dir_cone e x h,e.symm_apply_apply,dir_val,cone_norm,smul_smul]
      simp [h]
  right_inv x := by
    by_cases h : x = 0
    · simp [h,cone]
    · rw [cone,dite_eq_right (cone_nonzero e.symm h),dir_cone e.symm x h,e.apply_symm_apply,dir_val,cone_norm,smul_smul]
      simp [h]
  continuous_toFun := cone_cont e.continuous
  continuous_invFun := cone_cont e.symm.continuous

@[simp] theorem extend_rim (e : Rim ≃ₜ Rim) (x : Rim) : extend e x = (e x : V) := by
  have h := ne_of_mem_sphere x.2 one_ne_zero
  have n := mem_sphere_zero_iff_norm.mp x.2
  have dir : direction ⟨x.val,h⟩ = x := Subtype.ext (by rw [dir_val,n,inv_one,one_smul])
  change cone e x = _
  rw [cone,dite_eq_right h,dir,n,one_smul]

theorem square_norm (x : V) : ‖x‖ = max |x 0| |x 1| := by
  apply le_antisymm _ (max_le (norm_le_pi_norm x 0) (norm_le_pi_norm x 1))
  apply (pi_norm_le_iff_of_nonneg ((abs_nonneg (x 0)).trans (le_max_left ..))).mpr
  intro j
  fin_cases j
  · exact le_max_left .. 
  · exact le_max_right ..

private theorem square_norm_formulas : Formulas (fun x : V => ‖x‖) := by
  have coord (i : Fin 2) : Formulas (fun x : V => x i) :=
    Formulas.affine (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i).toAffineMap
  rw [show (fun x : V => ‖x‖) = _ from funext square_norm]
  exact (coord 0).abs.max (coord 1).abs

/-- When the boundary clock selects from finite affine formulas near one
marked point, its radial extension has an ambient finite-affine germ
there. This holds also at the corners of the square. -/
theorem extend_germ (e : Rim ≃ₜ Rim) (p : Rim) (F : Finset (V →ᵃ[ℝ] V))
    (hp : ∀ᶠ x in 𝓝 p, ∃ A ∈ F, (e x : V) = A x) :
    ∃ G : Finset (V →ᵃ[ℝ] V), ∀ᶠ x in 𝓝 p.val, ∃ A ∈ G, extend e x = A x := by
  classical
  obtain ⟨L,hL⟩ := square_norm_formulas
  let piece (A : V →ᵃ[ℝ] V) (l : V →ᵃ[ℝ] ℝ) : V →ᵃ[ℝ] V :=
    A.linear.toAffineMap + ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (A 0)).toAffineMap.comp l
  let U := ({0}ᶜ : Set V)
  have nz := ne_of_mem_sphere p.2 one_ne_zero
  let p' : U := ⟨p.val,nz⟩
  have np := mem_sphere_zero_iff_norm.mp p.2
  have dp : direction p' = p := Subtype.ext (by rw [dir_val,np,inv_one,one_smul])
  have hh := dir_cont.continuousAt (x := p').tendsto (dp.symm ▸ hp)
  have lift : ∀ᶠ x in 𝓝 p.val, ∃ h : x ≠ 0, ∃ A ∈ F, (e (direction ⟨x,h⟩) : V) = A (direction ⟨x,h⟩) := by
    have op : IsOpen U := isClosed_singleton.isOpen_compl
    rw [← op.isOpenEmbedding_subtypeVal.map_nhds_eq p']
    apply Filter.eventually_map.mpr
    exact Filter.eventually_map.mp hh |>.mono fun x hx => ⟨x.2,hx⟩
  refine ⟨Finset.image₂ piece F L,?_⟩
  filter_upwards [lift] with x ⟨hx,A,hA,act⟩
  obtain ⟨l,hl,ex⟩ := hL x
  change ‖x‖ = l x at ex
  refine ⟨_,Finset.mem_image₂.mpr ⟨A,hA,l,hl,rfl⟩,?_⟩
  change cone e x = A.linear x + (l x) • A 0
  rw [cone,dite_eq_right hx,act,dir_val]
  have aff := A.map_vadd (0 : V) (‖x‖⁻¹ • x)
  simp only [vadd_eq_add,add_zero,A.linear.map_smul] at aff
  rw [aff,smul_add,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx),one_smul,ex]

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.SquareClock
