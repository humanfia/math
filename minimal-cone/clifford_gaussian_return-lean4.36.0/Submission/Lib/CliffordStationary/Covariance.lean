import Submission.Lib.CliffordStationary.Symmetry

/-! # Covariance of the moving-zero Jacobi expression -/
open CliffordGaussianReturn Submission.Lib.CliffordProfile Submission.Lib.CliffordReturn
open Submission.Lib.CliffordJacobi Set Filter
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordStationary
open CliffordPolynomial (jacobi)
open CliffordSamples (commute_dot)
variable {H V : Profile} {p : Point} {a : ℝ}


theorem move_spatial (S : Symm) (a : ℝ) (v : X) :
    move S a (v,0) = a • ((S.L v,0) : Point) := by
  refine Prod.ext rfl ?_
  simp [move_apply]

theorem spatial_move (S : Symm) (_ha : 0 < a) (hs : 0 < p.2)
    {F : Profile} (h₁ : DifferentiableAt ℝ F p) (h₂ : DifferentiableAt ℝ F (move S a p))
    {w : ℝ} (he : ∀ q : Point, 0 < q.2 → F (move S a q) = w * F q) (v : X) :
    a * dir (S.L v,0) F (move S a p) = w * dir (v,0) F p := by
  have hf : F ∘ move S a =ᶠ[𝓝 p] w • F := by
    filter_upwards [continuousAt_snd.eventually (lt_mem_nhds hs)] with q hq using he q hq
  have hd := hf.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp p h₂ (move S a).differentiableAt, (move S a).fderiv,
    (h₁.hasFDerivAt.const_smul w).fderiv] at hd
  have he' := DFunLike.congr_fun hd (v,0)
  rw [ContinuousLinearMap.comp_apply,move_spatial,map_smul] at he'
  exact he'

theorem gx_move (hh : Variation H) (S : Symm) (ha : 0 < a) (hs : 0 < p.2) :
    gx H (move S a p) = S.sign • S.L (gx H p) := by
  have h₁ := (regular_near hh.1 (point_ne hs)).self_of_nhds.differentiableAt (by simp)
  have h₂ := (regular_near hh.1 (point_ne (move_pos S ha hs))).self_of_nhds.differentiableAt (by simp)
  ext i
  have he := spatial_move S ha hs h₁ h₂ (signed hh S a ha) (S.L (axis i))
  rw [dir,dir] at he
  rw [S.inv,fderiv_dot,commute_dot,dot_of_axis,mul_assoc,fderiv_dot,← S.iso (S.L (axis i)),
    S.inv,commute_dot,dot_of_axis] at he
  exact mul_left_cancel₀ ha.ne' he

theorem ds_move (hh : Variation H) (S : Symm) (ha : 0 < a) (hs : 0 < p.2) :
    ds H (move S a p) = S.sign / a * ds H p := by
  have h₁ := (regular_near hh.1 (point_ne hs)).self_of_nhds.differentiableAt (by simp)
  have h₂ := (regular_near hh.1 (point_ne (move_pos S ha hs))).self_of_nhds.differentiableAt (by simp)
  have hf : H ∘ move S a =ᶠ[𝓝 p] (a * S.sign) • H := by
    filter_upwards [continuousAt_snd.eventually (lt_mem_nhds hs)] with q hq using signed hh S a ha q hq
  have hd := hf.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp p h₂ (move S a).differentiableAt, (move S a).fderiv,
    (h₁.hasFDerivAt.const_smul _).fderiv] at hd
  have he := DFunLike.congr_fun hd timeDir
  have ht : move S a timeDir = a^2 • timeDir := by simp [timeDir,move_apply,Prod.smul_mk]
  rw [ContinuousLinearMap.comp_apply,ht,map_smul] at he
  change a^2 * ds H (move S a p) = a * S.sign * ds H p at he
  apply mul_left_cancel₀ (pow_ne_zero 2 ha.ne')
  rw [he]
  field_simp

def spatial (F : Profile) (q : Point) : X →L[ℝ] X :=
  (fderiv ℝ (gx F) q).comp (ContinuousLinearMap.inl ℝ X ℝ)

theorem spatial_conjugate (hh : Variation H) (S : Symm) (ha : 0 < a) (hs : 0 < p.2) :
    spatial H (move S a p) = (S.sign/a) • (S.L.comp ((spatial H p).comp S.L)) := by
  have h₁ := gx_diff (regular_near hh.1 (point_ne hs)).self_of_nhds
  have h₂ := gx_diff (regular_near hh.1 (point_ne (move_pos S ha hs))).self_of_nhds
  have hf : gx H ∘ move S a =ᶠ[𝓝 p] (S.sign • S.L) ∘ gx H := by
    filter_upwards [continuousAt_snd.eventually (lt_mem_nhds hs)] with q hq using gx_move hh S ha hq
  have hd := hf.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp p h₂ (move S a).differentiableAt, (move S a).fderiv,
    fderiv_comp p (S.sign • S.L).differentiableAt h₁, (S.sign • S.L).fderiv] at hd
  apply ContinuousLinearMap.ext
  intro v
  have he := DFunLike.congr_fun hd (S.L v,0)
  rw [ContinuousLinearMap.comp_apply,move_spatial,S.inv,map_smul] at he
  apply (smul_right_injective X ha.ne')
  dsimp only
  rw [smul_apply,smul_smul,mul_div_cancel₀ _ ha.ne']
  exact he

def diag (A : X →L[ℝ] X) := ∑ i, A (axis i) i

theorem diag_comm (A B : X →L[ℝ] X) : diag (A.comp B) = diag (B.comp A) := by
  have hx (C : X →L[ℝ] X) (x : X) (i : Idx) : C x i = ∑ j, x j * C (axis j) i := by
    have he : ∑ j, x j • axis j = x := by
      ext j
      delta axis
      simp [Finset.sum_apply,Pi.single_apply]
    conv => lhs; rw [← he,map_sum]
    delta axis
    simp only [Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul]
  delta diag
  change (∑ i, A (B (axis i)) i) = ∑ i, B (A (axis i)) i
  rw [Finset.sum_congr rfl fun i _ => hx A (B (axis i)) i,
    Finset.sum_congr rfl fun i _ => hx B (A (axis i)) i,Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem diag_move (hh : Variation H) (S : Symm) (ha : 0 < a) (hs : 0 < p.2) :
    diag (spatial H (move S a p)) = S.sign / a * diag (spatial H p) := by
  rw [spatial_conjugate hh S ha hs]
  have he : ((spatial H p).comp S.L).comp S.L = spatial H p := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [ContinuousLinearMap.comp_apply,S.inv]
  have h := diag_comm S.L ((spatial H p).comp S.L)
  rw [he] at h
  rw [← h]
  delta diag
  delta axis
  simp only [smul_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]

theorem Q_move (hh : Variation H) (S : Symm) (ha : 0 < a) (hs : 0 < p.2) :
    Q H (move S a p) = Q H p := by
  delta Q
  rw [gx_move hh S ha hs,dot_left,dot_right,S.iso,← mul_assoc,S.sq,one_mul]

theorem equation_spatial (H : Profile) (p : Point) :
    equation 0 H p = Q H p * (diag (spatial H p) + 2 * ds H p) -
      dot (gx H p) (spatial H p (gx H p)) := by
  delta equation normalSq traceTerm normalTerm velocity
  delta axis
  simp only [mul_zero,zero_mul,add_zero,mul_one]
  rfl

theorem equation_move (hh : Variation H) (S : Symm) (ha : 0 < a) (hs : 0 < p.2) :
    equation 0 H (move S a p) = S.sign / a * equation 0 H p := by
  rw [equation_spatial,equation_spatial,Q_move hh S ha hs,diag_move hh S ha hs,
    ds_move hh S ha hs,spatial_conjugate hh S ha hs,gx_move hh S ha hs,smul_apply,
    map_smul,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,S.inv,dot_left,
    dot_right,dot_right,S.iso]
  linear_combination -(S.sign/a)*dot (gx H p) (spatial H p (gx H p))*S.sq

theorem R_move (hh : Variation H) (S : Symm) (ha : 0 < a) (hs : 0 < p.2) :
    R H (move S a p) = R H p / a^2 := by
  have h₁ := (smooth_eqn (regular_near hh.1 (point_ne hs))).differentiableAt (by simp)
  have h₂ := (smooth_eqn (regular_near hh.1 (point_ne (move_pos S ha hs)))).differentiableAt (by simp)
  have he := spatial_move S ha hs h₁ h₂ (fun q hq => equation_move hh S ha hq) (gx H p)
  have hv : (S.sign • S.L (gx H p), (0 : ℝ)) = S.sign • ((S.L (gx H p), 0) : Point) := by
    simp [Prod.smul_mk]
  delta R
  rw [gx_move hh S ha hs,hv,dir,map_smul,smul_eq_mul]
  rw [dir] at he
  field_simp at he ⊢
  linear_combination S.sign*he + dir (gx H p,0) (equation 0 H) p*S.sq

theorem variation_add_smul (hh : Variation H) (hv : Variation V) (t : ℝ) :
    Variation (H + t • V) := by
  refine ⟨hh.1.add (hv.1.const_smul t),?_,?_,?_⟩
  · intro x s h b hb
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hh.2.1 x s h b hb,hv.2.1 x s h b hb]
    ring
  · intro x y s h he
    simp only [Pi.add_apply,Pi.smul_apply,hh.2.2.1 x y s h he,hv.2.2.1 x y s h he]
  · intro x s h
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hh.2.2.2 x s h,hv.2.2.2 x s h]
    ring

theorem linear_move (hh : Variation H) (hv : Variation V) (S : Symm)
    (ha : 0 < a) (hs : 0 < p.2) :
    linear H V (move S a p) = S.sign / a * linear H V p := by
  have hm := point_ne (move_pos S ha hs)
  have he : (fun t : ℝ => equation 0 (H + t • V) (move S a p)) =
      fun t : ℝ => S.sign / a * equation 0 (H + t • V) p :=
    funext fun t => equation_move (variation_add_smul hh hv t) S ha hs
  rw [← deriv_equation (regular_near hh.1 hm).self_of_nhds (regular_near hv.1 hm).self_of_nhds,
    he,deriv_const_mul_field,deriv_equation (regular_near hh.1 (point_ne hs)).self_of_nhds
      (regular_near hv.1 (point_ne hs)).self_of_nhds]

theorem jacobi_move (hh : Variation H) (hv : Variation V) (S : Symm)
    (ha : 0 < a) (hs : 0 < p.2) :
    jacobi H V (move S a p) = S.sign / a * jacobi H V p := by
  delta jacobi
  rw [linear_move hh hv S ha hs,signed hv S a ha p hs,Q_move hh S ha hs,R_move hh S ha hs]
  field_simp
