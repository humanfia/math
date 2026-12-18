import Submission.Obl.Clifford__gaussianProfile.Normal

/-! # A single direction for all allowed first jets at a fixed point -/
open Filter Set Metric CliffordGaussianReturn
open scoped ContDiff Topology
open Submission.Lib.CliffordProfile Submission.Lib.CliffordJacobi
open Submission.Lib.CliffordGraph Submission.Lib.CliffordElliptic
open Submission.Lib.CliffordStationary (mass)
open Submission.Lib.CliffordAngular
open Submission.Obl.Clifford__uniformDisplacementCharts
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianProfile.Tilt

open Regularity.Normal
abbrev First := OneJet Base
variable {o : Point} {δ : ℝ} {j : First} {v : X}

theorem d_radius (hs : 0 ≤ o.2) (hm : mass o = 1) (hv : dot o.1 v = 0) :
    fderiv ℝ rad o (v,0) = 0 := by
  let b (x : X) : Point := (x,o.2)
  have hb := (hasFDerivAt_id (𝕜 := ℝ) o.1).prodMk (hasFDerivAt_const o.2 o.1)
  have hd := ((rad_smooth (annulus_ne (unit_mem hs hm))).differentiableAt
    (by simp)).hasFDerivAt.comp o.1 (f := b) hb
  have he : rad ∘ b = fun x => Real.sqrt (Mode.radius x + o.2) :=
    funext fun _ => rad_eq hs
  have ha := ((Mode.radius_smooth.differentiable (by simp) o.1).hasFDerivAt.add_const
    o.2).sqrt (show Mode.radius o.1 + o.2 ≠ 0 from hm.trans_ne one_ne_zero)
  have h := DFunLike.congr_fun (hd.unique (he.symm ▸ ha)) v
  change fderiv ℝ rad o (v,0) = _ at h
  rw [h,smul_apply,show fderiv ℝ Mode.radius o.1 v = 0 by unfold Mode.radius; rw [dot_deriv,hv,mul_zero],
    smul_zero]

private theorem quotient {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : E → ℝ} {p : E} {A B : E →L[ℝ] ℝ}
    (ha : HasFDerivAt a A p) (hb : HasFDerivAt b B p) (h : b p ≠ 0) :
    HasFDerivAt (fun x => a x / b x) (a p • (-((b p)^2)⁻¹ • B) + (b p)⁻¹ • A) p := by
  simp only [div_eq_mul_inv]
  exact ha.fun_mul ((hasDerivAt_inv h).comp_hasFDerivAt p hb)

theorem d_coord (hs : 0 ≤ o.2) (hm : mass o = 1) (hv : dot o.1 v = 0) :
    fderiv ℝ coord o (v,0) = (-2*o.1 4*v 4,v 4) := by
  have hr := ((rad_smooth (annulus_ne (unit_mem hs hm))).differentiableAt
    (by simp)).hasFDerivAt
  have hh := hasFDerivAt_fst (𝕜 := ℝ) (p := o)
  have ha := ((Mode.radius_smooth.differentiable (by simp) o.1).hasFDerivAt.comp o hh)
  have hb := (hasFDerivAt_apply (𝕜 := ℝ) 4 o.1).comp o hh
  have hne := (norm_rad hs hm).trans_ne one_ne_zero
  have hd := (quotient (ha.sub (hb.pow 2)) (hr.pow 2) (pow_ne_zero 2 hne)).prodMk (quotient hb hr hne)
  have he : (Mode.radius ∘ (Prod.fst (α := X) (β := ℝ)) -
      fun x => (((fun f : X => f 4) ∘ Prod.fst) x)^2) = fun x => q x.1 := by
    ext x
    change dot x.1 x.1 - x.1 4 ^ 2 = _
    rw [dot_q,add_sub_cancel_right]
  rw [he] at hd
  rw [show fderiv ℝ coord o = _ from hd.fderiv]
  ext <;> simp [ContinuousLinearMap.comp_apply,norm_rad hs hm,d_radius hs hm hv,
    show fderiv ℝ Mode.radius o.1 v = 0 by unfold Mode.radius; rw [dot_deriv,hv,mul_zero]]

theorem tangent (hs : 0 ≤ o.2) (hm : mass o = 1) (hv : dot o.1 v = 0) (j : First) :
    normal (o,j,(v,0)) (v,0) =
      2 * dot (Mode.refl o.1) v + j.2 (-2*o.1 4*v 4,v 4) := by
  have hr := ((rad_smooth (annulus_ne (unit_mem hs hm))).differentiableAt
    (by simp)).hasFDerivAt
  let p := (o,j.1)
  have hh := hasFDerivAt_fst (𝕜 := ℝ) (p := p)
  have hf := (hasFDerivAt_fst (𝕜 := ℝ) (p := o)).comp p hh
  have ha := (Mode.bX_smooth.differentiable (by simp) o.1).hasFDerivAt.comp p hf
  have hb := hr.comp p hh
  have hd := (quotient ha hb ((norm_rad hs hm).trans_ne one_ne_zero)).add
    (hb.mul (hasFDerivAt_snd (𝕜 := ℝ) (p := p)))
  change fderiv ℝ graph p ((v,0),j.2 (fderiv ℝ coord o (v,0))) = _
  rw [show fderiv ℝ graph p = _ from hd.fderiv,d_coord hs hm hv]
  simp [p,ContinuousLinearMap.comp_apply,norm_rad hs hm,d_radius hs hm hv,Mode.bX_deriv]


def Safe (δ : ℝ) (p : Point) (j : First) : Prop :=
  graph (p,j.1) = 0 ∧ δ * |(coord p).2| ≤ (coord p).1 ∧
  ∀ σ : ℝ, |σ| = 1 → δ ≤ |j.1 - σ*(coord p).1| +
      |j.2 (-2*(coord p).2,1) + 2*σ*(coord p).2|

theorem side_guard (hd : 0 < δ) (hs : 0 ≤ o.2) (hm : mass o = 1)
    (hj : Safe δ o j) (σ : ℝ) (hσ : |σ| = 1) (hL : L o.1 = -σ * q o.1) :
    j.2 (-2*o.1 4,1) + 2*σ*o.1 4 ≠ 0 := by
  have hz := hj.1
  simp only [graph,norm_rad hs hm,div_one,one_mul,hL,neg_mul,neg_add_eq_zero] at hz
  have hh := hj.2.2 σ hσ
  simp only [coord,norm_rad hs hm,one_pow,div_one,← hz,sub_self,abs_zero,zero_add] at hh
  exact abs_pos.mp (hd.trans_le hh)

theorem pick (hd : 0 < δ) (hs : 0 ≤ o.2) (hm : mass o = 1)
    (h₁ : o.1 1 = 0) (h₃ : o.1 3 = 0) :
    ∃ w : X, w 1 = 0 ∧ w 3 = 0 ∧ w ≠ 0 ∧
      ∀ j : First, Safe δ o j → normal (o,j,(w,0)) (w,0) ≠ 0 := by
  by_cases hb : A o.1 * B o.1 ≠ 0
  · refine ⟨exchange o.1,by simp [exchange,h₁],by simp [exchange,h₃],?_,fun j _ => ?_⟩
    · intro he
      have := exchange_diff o.1
      rw [he,show dot (Mode.refl o.1) 0 = 0 by simp [dot],mul_zero] at this
      exact mul_ne_zero (by norm_num) hb this.symm
    · rw [tangent hs hm (exchange_tangent _),exchange_diff,
        show exchange o.1 4 = 0 from rfl,mul_zero,show ((0,0):Base) = 0 from rfl,
        map_zero,add_zero]
      exact mul_ne_zero (by norm_num) hb
  obtain ⟨σ,hσ,hL⟩ : ∃ σ : ℝ, |σ| = 1 ∧ L o.1 = -σ * q o.1 := by
    rcases mul_eq_zero.mp (not_ne_iff.mp hb) with ha|ha
    · exact ⟨1,abs_one,by simp [L,q,ha]⟩
    · exact ⟨-1,by simp,by simp [L,q,ha]⟩
  by_cases hq : q o.1 = 0
  · refine ⟨axis 4,by simp [axis],by simp [axis],by simp [axis],fun j hj => ?_⟩
    have ht := hj.2.1
    simp only [coord,norm_rad hs hm,div_one,one_pow,hq] at ht
    have hy : o.1 4 = 0 := abs_nonpos_iff.mp (nonpos_of_mul_nonpos_right ht hd)
    have hx := side_guard hd hs hm hj σ hσ hL
    rw [tangent hs hm ((dot_of_axis _ _).trans hy),dot_of_axis,Mode.refl_apply]
    simpa [hy,axis] using hx
  · refine ⟨tilt o.1,by simp [tilt,h₁],by simp [tilt,h₃],
      fun he => hq (congrFun he 4),fun j hj => ?_⟩
    rw [tangent hs hm (tilt_tangent _),tilt_diff,hL,show tilt o.1 4 = q o.1 from rfl,
      show (-2*o.1 4*q o.1,q o.1) = q o.1 • ((-2*o.1 4,1) : Base) by
        ext <;> simp [mul_comm],map_smul,smul_eq_mul]
    convert mul_ne_zero hq (side_guard hd hs hm hj σ hσ hL) using 1
    ring

structure Direction (e : X) : Prop where
  unit : dot e e = 1
  free : e 1 = 0 ∧ e 3 = 0

theorem Direction.bound (h : Direction v) : ‖v‖ ≤ 1 := by
  nlinarith [norm_sq_le v,h.unit]

theorem select (hd : 0 < δ) (hs : 0 ≤ o.2) (hm : mass o = 1)
    (h₁ : o.1 1 = 0) (h₃ : o.1 3 = 0) :
    ∃ v : X, Direction v ∧ ∀ j : First, Safe δ o j → normal (o,j,(v,0)) (v,0) ≠ 0 := by
  obtain ⟨w,hw,hw',hn,h⟩ := pick hd hs hm h₁ h₃
  have hp := (dot_nonneg w).lt_of_ne (Ne.symm (mt (dot_eq_zero _).mp hn))
  have hr := (Real.sqrt_pos.mpr hp).ne'
  let a := (Real.sqrt (dot w w))⁻¹
  refine ⟨a • w,⟨?_,by simp [hw,hw']⟩,fun j hj => ?_⟩
  · rw [dot_left,dot_right,← mul_assoc,← sq,inv_pow,Real.sq_sqrt hp.le,inv_mul_cancel₀ hp.ne']
  · change normal (o,j,(w,0)) (a • w,0) ≠ 0
    rw [show (a • w,(0:ℝ)) = a • (w,(0:ℝ)) by simp,map_smul,smul_eq_mul]
    exact mul_ne_zero (inv_ne_zero hr) (h j hj)

end Submission.Obl.Clifford__gaussianProfile.Tilt
