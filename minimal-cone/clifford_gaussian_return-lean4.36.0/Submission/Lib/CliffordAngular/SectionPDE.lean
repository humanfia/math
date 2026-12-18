import Submission.Lib.CliffordAngular.Coordinates
import Submission.Lib.CliffordJets

/-! # A polynomial operator on the compact section

Evaluate a lifted section at the points (y,1−|y|²). The resulting
expression involves only the section polynomial and its first two
derivatives, without derivatives of the weighted normalization.
-/
open Filter Set CliffordGaussianReturn
open scoped ContDiff Topology
open Submission.Lib.CliffordProfile Submission.Lib.CliffordPolynomial
  Submission.Lib.CliffordJets
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordAngular.SectionPDE
open Submission.Lib.CliffordAngular.Affine Submission.Lib.CliffordSamples
abbrev Point := X × ℝ
def drift (P : X → ℝ) (x : X) := P x - dot x (grad P x)
def field (P : X → ℝ) (x : X) := grad P x + drift P x • x

variable {q : Point} {P : X → ℝ}

theorem near_pos (hq : 0 < dot q.1 q.1 + q.2) :
    ∀ᶠ p in 𝓝 q, 0 < dot p.1 p.1 + p.2 := by
  have hc : Continuous (fun p : Point => dot p.1 p.1 + p.2) := by delta dot; fun_prop
  exact (hc.tendsto _).eventually (lt_mem_nhds hq)

theorem radius_d (hq : 0 < dot q.1 q.1 + q.2) (v : Point) :
    fderiv ℝ radius q v = dot (normalize q) v.1 + v.2 / (2 * radius q) := by
  have hd := ((Mode.radius_smooth.differentiable (by simp) q.1).hasFDerivAt.comp q
    (hasFDerivAt_fst (𝕜 := ℝ))).fun_add (hasFDerivAt_snd (𝕜 := ℝ))
  have he : fderiv ℝ radius q = _ := (hd.sqrt hq.ne').fderiv
  have hr : fderiv ℝ Mode.radius q.1 v.1 = 2 * dot q.1 v.1 := dot_deriv _ _
  have hp : radius q ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
  rw [he,Submission.Lib.CliffordJets.normalize,dot_left]
  change (1 / (2 * radius q)) * (fderiv ℝ Mode.radius q.1 v.1 + v.2) = _
  rw [hr]
  field_simp

theorem normalize_d (hq : 0 < dot q.1 q.1 + q.2) (v : Point) :
    radius q • fderiv ℝ normalize q v = v.1 - fderiv ℝ radius q v • normalize q := by
  have he : (fun p => radius p • normalize p) =ᶠ[𝓝 q] Prod.fst := by
    filter_upwards [near_pos hq] with p hp
    exact smul_inv_smul₀ (show radius p ≠ 0 from (Real.sqrt_pos.mpr hp).ne') p.1
  have hd := ((radius_smooth hq).differentiableAt (by simp)).hasFDerivAt.fun_smul
    ((normalize_smooth hq).differentiableAt (by simp)).hasFDerivAt
  exact eq_sub_iff_add_eq.mpr (DFunLike.congr_fun
    ((hd.congr_of_eventuallyEq he.symm).unique hasFDerivAt_fst) v)

theorem lift_d (hp : ContDiff ℝ ∞ P) (hq : 0 < dot q.1 q.1 + q.2) (v : Point) :
    fderiv ℝ (lift P) q v = dot v.1 (grad P (normalize q)) +
      fderiv ℝ radius q v * drift P (normalize q) := by
  have hd := ((radius_smooth hq).differentiableAt (by simp)).hasFDerivAt.fun_mul
    (((hp.differentiable (by simp) _).hasFDerivAt).comp q
      ((normalize_smooth hq).differentiableAt (by simp)).hasFDerivAt)
  rw [show fderiv ℝ (lift P) q = _ from hd.fderiv]
  change radius q * fderiv ℝ P (normalize q) (fderiv ℝ normalize q v) +
    P (normalize q) * fderiv ℝ radius q v = _
  rw [← smul_eq_mul,← map_smul,normalize_d hq,map_sub,map_smul,grad_eval,grad_eval,
    smul_eq_mul,drift]
  ring


theorem single_dot (x : X) (i : Fin 5) : dot x (Pi.single i 1) = x i := dot_of_axis _ _

theorem lift_gradient (hp : ContDiff ℝ ∞ P) (hq : 0 < dot q.1 q.1 + q.2) :
    gx (lift P) q = field P (normalize q) := by
  funext i
  change fderiv ℝ (lift P) q (axis i,0) = _
  rw [lift_d hp hq,radius_d hq]
  have h : dot (axis i) (grad P (normalize q)) = grad P (normalize q) i :=
    (commute_dot _ _).trans (dot_of_axis _ _)
  delta axis at h ⊢
  simp only [h,single_dot,zero_div,add_zero,field,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem lift_space (hp : ContDiff ℝ ∞ P) (hq : 0 < dot q.1 q.1 + q.2) :
    2 * radius q * ds (lift P) q = drift P (normalize q) := by
  have hr : radius q ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
  delta ds
  rw [lift_d hp hq,radius_d hq]
  have h (v : X) : dot 0 v = 0 := by simp [dot_def]
  have h' (v : X) : dot v 0 = 0 := by simp [dot_def]
  simp only [h,h',zero_add]
  field_simp

theorem section_fields (hp : ContDiff ℝ ∞ P) (x : X) :
    gx (lift P) (embed x) = field P x ∧ ds (lift P) (embed x) = drift P x / 2 := by
  have hg := lift_gradient hp (pos_embed x)
  have hs := lift_space hp (pos_embed x)
  rw [normalize_embed] at hg
  rw [normalize_embed,radius_embed] at hs
  exact ⟨hg,by linarith⟩

theorem drift_smooth (hp : ContDiff ℝ ∞ P) : ContDiff ℝ ∞ (drift P) := by
  have hg : ContDiff ℝ ∞ (grad P) := contDiff_pi.mpr fun i =>
    (hp.fderiv_right (by simp)).clm_apply (contDiff_const (c := axis i))
  exact hp.sub (ContDiff.sum fun i _ =>
    (contDiff_apply ℝ _ i).mul (contDiff_pi.mp hg i))

theorem drift_d (hp : ContDiff ℝ ∞ P) (x v : X) :
    fderiv ℝ (drift P) x v = -dot x (fderiv ℝ (grad P) x v) := by
  have hg := (grad_diff (hp.contDiffAt (x := x))).hasFDerivAt
  have h := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    (hasFDerivAt_apply (𝕜 := ℝ) i x).fun_mul
      ((hasFDerivAt_apply (𝕜 := ℝ) i (grad P x)).comp x hg)
  have hd := (hp.differentiable (by simp) x).hasFDerivAt.fun_sub h
  rw [show fderiv ℝ (drift P) x = _ from hd.fderiv]
  simp only [sum_apply,add_apply,smul_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply,smul_eq_mul,Function.comp_apply,_root_.sub_apply,
    grad_eval P,Finset.sum_add_distrib,dot_def]
  simp_rw [mul_comm (grad P x _) (v _)]
  ring


def factor (x : X) (v : Point) := dot x v.1 + v.2 / 2
def projected (x : X) (v : Point) := v.1 - factor x v • x

theorem section_d (x : X) (v : Point) :
    fderiv ℝ radius (embed x) v = factor x v ∧
    fderiv ℝ normalize (embed x) v = projected x v := by
  have hr := radius_d (pos_embed x) v
  rw [normalize_embed,radius_embed,mul_one] at hr
  have hn := normalize_d (pos_embed x) v
  rw [radius_embed,one_smul,hr,normalize_embed] at hn
  exact ⟨hr,hn⟩

theorem field_d (hp : ContDiff ℝ ∞ P) (x v : X) :
    fderiv ℝ (field P) x v = fderiv ℝ (grad P) x v + drift P x • v -
      (dot x (fderiv ℝ (grad P) x v)) • x := by
  have hg := (grad_diff (hp.contDiffAt (x := x))).hasFDerivAt
  have hd := ((drift_smooth hp).differentiable (by simp) x).hasFDerivAt
  rw [show fderiv ℝ (field P) x = _ from (hg.fun_add (hd.fun_smul (hasFDerivAt_id x))).fderiv]
  simp only [add_apply,smul_apply,ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply,id_eq,drift_d hp,neg_smul]
  abel

theorem section_gx_d (hp : ContDiff ℝ ∞ P) (x : X) (v : Point) :
    fderiv ℝ (gx (lift P)) (embed x) v =
    fderiv ℝ (grad P) x (projected x v) + drift P x • projected x v -
      dot x (fderiv ℝ (grad P) x (projected x v)) • x := by
  have he : gx (lift P) =ᶠ[𝓝 (embed x)] field P ∘ normalize :=
    (near_pos (pos_embed x)).mono fun _ h => lift_gradient hp h
  have hf : DifferentiableAt ℝ (field P) (normalize (embed x)) :=
    (grad_diff hp.contDiffAt).add (((drift_smooth hp).differentiable (by simp) _).smul
      differentiableAt_id)
  rw [he.fderiv_eq,fderiv_comp _ hf
    ((normalize_smooth (pos_embed x)).differentiableAt (by simp)),
    ContinuousLinearMap.comp_apply,normalize_embed,(section_d x v).2,field_d hp]

theorem section_ds_d (hp : ContDiff ℝ ∞ P) (x : X) (v : Point) :
    2 * fderiv ℝ (ds (lift P)) (embed x) v =
    -dot x (fderiv ℝ (grad P) x (projected x v)) - drift P x * factor x v := by
  have he : (fun p => 2 * radius p * ds (lift P) p) =ᶠ[𝓝 (embed x)] drift P ∘ normalize :=
    (near_pos (pos_embed x)).mono fun _ h => lift_space hp h
  have hr := ((radius_smooth (pos_embed x)).differentiableAt (by simp)).hasFDerivAt
  have hn := ((normalize_smooth (pos_embed x)).differentiableAt (by simp)).hasFDerivAt
  have hf := (ds_diff (lift_near hp x).self_of_nhds).hasFDerivAt
  have hd := (((drift_smooth hp).differentiable (by simp) _).hasFDerivAt).comp _ hn
  have hg := ((hr.const_mul 2).fun_mul hf).congr_of_eventuallyEq he.symm
  have hu := DFunLike.congr_fun (hg.unique hd) v
  simp only [add_apply,smul_apply,ContinuousLinearMap.comp_apply,smul_eq_mul,
    radius_embed,normalize_embed,(section_fields hp x).2,(section_d x v).1,
    (section_d x v).2,drift_d hp] at hu
  linarith only [hu]


theorem hess_sum (A : X →L[ℝ] X) (x : X) :
    ∑ i, x i * dot x (A (Pi.single i 1)) = dot x (A x) := by
  have he : (∑ i, x i • axis i) = x := by
    delta axis
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  calc
    _ = dot x (A (∑ i, x i • axis i)) := by
      delta axis
      rw [map_sum]
      simp only [map_smul,dot_def,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    _ = _ := by rw [he]

theorem axis_diag (hp : ContDiff ℝ ∞ P) (x : X) (i : Fin 5) :
    fderiv ℝ (gx (lift P)) (embed x) (axis i,0) i =
      fderiv ℝ (grad P) x (axis i) i - x i * (fderiv ℝ (grad P) x x i)
        + drift P x * (1 - x i * x i) -
        x i * dot x (fderiv ℝ (grad P) x (axis i)) + (x i * x i) * hess P x x := by
  have he : projected x (axis i,0) = axis i - x i • x := by
    delta axis
    simp only [projected,factor,single_dot,zero_div,add_zero]
  have ha : axis i i = 1 := by delta axis; simp
  rw [section_gx_d hp,he,map_sub,map_smul,dot_diff,dot_right,hess]
  delta axis at ha ⊢
  simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,ha]
  ring

theorem section_diag (hp : ContDiff ℝ ∞ P) (x : X) :
    (∑ i, fderiv ℝ (gx (lift P)) (embed x) (axis i,0) i) = trace P x +
      (dot x x - 2) * hess P x x + (5 - dot x x) * drift P x := by
  rw [Finset.sum_congr rfl (fun i _ => axis_diag hp x i)]
  have he := hess_sum (fderiv ℝ (grad P) x) x
  delta axis
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ← Finset.mul_sum,← Finset.sum_mul,he]
  delta trace axis
  simp only [dot_def,hess,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul]
  ring

theorem section_trace (hp : ContDiff ℝ ∞ P) (x : X) (l : ℝ) :
    traceTerm l (lift P) (embed x) = trace P x +
      (dot x x + l * (embed x).2 - 2) * hess P x x +
      (6+l-dot x x-l*(embed x).2) * drift P x := by
  have he := section_ds_d hp x (0,1)
  have ht : factor x (0,1) = 1/2 := by simp [factor,dot_def]
  rw [projected,ht] at he
  change (2 : ℝ) * _ = -dot x (fderiv ℝ (grad P) x ((0:X) - (1/2:ℝ) • x)) - _ at he
  rw [zero_sub,map_neg,map_smul,← neg_smul,dot_right] at he
  delta traceTerm
  rw [section_diag hp,(section_fields hp x).2,hess]
  linear_combination 2*l*(embed x).2 * he


def scalar (l : ℝ) (P : X → ℝ) (x : X) :=
  dot x (field P x) + l * (embed x).2 * drift P x

theorem section_normal (hp : ContDiff ℝ ∞ P) (x : X) (l : ℝ) :
    normalTerm l (lift P) (embed x) =
      hess P x (field P x - scalar l P x • x) +
      drift P x * (dot (field P x) (field P x) +
        l^2 * (embed x).2 * drift P x^2 - scalar l P x^2) := by
  let v := velocity l (lift P) (embed x)
  have h₁ : v.1 = field P x := (section_fields hp x).1
  have h₂ : factor x v = scalar l P x := by
    rw [factor,h₁,scalar]
    change dot x (field P x) + 4*l*(embed x).2*ds (lift P) (embed x)/2 = _
    rw [(section_fields hp x).2]
    ring
  have h₃ : projected x v = field P x - scalar l P x • x := by rw [projected,h₁,h₂]
  have he := section_ds_d hp x v
  rw [h₂] at he
  change dot (gx (lift P) (embed x)) (fderiv ℝ (gx (lift P)) (embed x) v) +
    4*l*(embed x).2*ds (lift P) (embed x) *
    (fderiv ℝ (ds (lift P)) (embed x) v + 2*l*ds (lift P) (embed x)^2) = _
  rw [(section_fields hp x).1,(section_fields hp x).2,section_gx_d hp,
    dot_diff,dot_add_right,dot_right,dot_right,commute_dot (field P x) x]
  have hd : dot (field P x) (projected x v) =
      dot (field P x) (field P x) - scalar l P x * dot x (field P x) := by
    rw [h₃,dot_diff,dot_right,commute_dot x (field P x)]
  have hh : hess P x (field P x - scalar l P x • x) =
      dot (field P x) (fderiv ℝ (grad P) x (projected x v)) -
      scalar l P x * dot x (fderiv ℝ (grad P) x (projected x v)) := by
    rw [hess,← h₃]
    conv_lhs => arg 1; rw [h₃]
    rw [commute_dot _ (fderiv ℝ (grad P) x _),dot_diff,dot_right]
    rw [commute_dot _ (field P x),commute_dot _ x]
  rw [hd,hh,scalar]
  rw [scalar] at he
  linear_combination l * (embed x).2 * drift P x * he

def residual (l : ℝ) (P : X → ℝ) (x : X) :=
  let r := dot x x
  let s := 1 - r
  let g := field P x
  let d := drift P x
  let c := dot x g + l*s*d
  (dot g g + l*s*d^2) *
    (trace P x + (r+l*s-2)*hess P x x + (6+l-r-l*s)*d) -
    (hess P x (g - c • x) + d*(dot g g + l^2*s*d^2 - c^2))

theorem on_section (hp : ContDiff ℝ ∞ P) (x : X) (l : ℝ) :
    equation l (lift P) (embed x) = residual l P x := by
  have hn : normalSq l (lift P) (embed x) =
      dot (field P x) (field P x) + l * (embed x).2 * drift P x^2 := by
    delta normalSq
    rw [(section_fields hp x).1,(section_fields hp x).2]
    ring
  delta equation
  rw [hn,section_trace hp,section_normal hp]
  rfl

end Submission.Lib.CliffordAngular.SectionPDE
