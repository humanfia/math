import Submission.Obl.Clifford__displacementSpatialBounds.Metric
import Submission.Obl.Clifford__interiorJetBounds.Frame
import Submission.Lib.CliffordAngular.Coordinates

/-! # Differentiation of the Euclidean minimal graph equation -/
open Set Filter CliffordGaussianReturn
open scoped ContDiff Topology
open Submission.Lib.CliffordProfile Submission.Lib.CliffordJacobi
open Submission.Lib.CliffordElliptic
open Submission.Lib.CliffordAngular.Affine (grad_eval dot_add)
open Submission.Obl.Clifford__interiorJetBounds.Frame (dot_comm)
open Submission.Obl.Clifford__displacementSpatialBounds.Flow (metric metric_apply metric_ell denom_pos)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianProfile.Curvature

abbrev Fun := X → ℝ
def Smooth (u : Fun) (x : X) := ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ u y
def lap (u : Fun) (x : X) := ∑ i : Idx, dd u x (axis i) (axis i)
def pair (u f : Fun) (x : X) := fderiv ℝ f x (grad u x)
def form (u f h : Fun) (x : X) := dd u x (grad f x) (grad h x)
def denom (u : Fun) (x : X) := 1 + pair u u x
def minimal (u : Fun) (x : X) := denom u x * lap u x - form u u u x
def lin (u f : Fun) (x : X) := denom u x * lap f x - form f u u x +
  2 * pair u f x * lap u x - 2 * form u u f x

variable {u f h : Fun} {x : X}

theorem pair_eq (u f : Fun) (x : X) : pair u f x = dot (grad u x) (grad f x) :=
  grad_eval ..

theorem denom_pos' (u : Fun) (x : X) : 0 < denom u x := by
  rw [denom,pair_eq]
  exact denom_pos _

theorem Smooth.atPt (h : Smooth u x) : ContDiffAt ℝ ∞ u x := h.self_of_nhds

theorem Smooth.d (h : Smooth u x) (w : X) : Smooth (dir w u) x :=
  h.mono fun _ hy => dir_smooth hy w

theorem Smooth.symm (h : Smooth u x) (v w : X) : dd u x v w = dd u x w v :=
  (h.atPt.isSymmSndFDerivAt (by simp)).eq _ _

theorem Smooth.hess (h : Smooth u x) (v w : X) :
    fderiv ℝ (dir w u) x v = dd u x v w := dir_dir h.atPt v w

theorem Smooth.g (h : Smooth u x) : ContDiffAt ℝ ∞ (grad u) x := by
  exact contDiffAt_pi.mpr (fun i => dir_smooth h.atPt (axis i))

theorem Smooth.gg (h : Smooth u x) (w : X) :
    fderiv ℝ (grad u) x w = grad (dir w u) x := by
  have he := (h.g.differentiableAt (by simp)).hasFDerivAt
  ext i
  exact ((hasFDerivAt_apply (𝕜 := ℝ) i (grad u x)).comp x he).fderiv.symm
    |> (fun hh => (DFunLike.congr_fun hh w).trans (commute h.atPt w (axis i)))

theorem Smooth.lap_sm (h : Smooth u x) : ContDiffAt ℝ ∞ (lap u) x := by
  exact ContDiffAt.sum fun i _ =>
    ((deriv_smooth (deriv_smooth h.atPt)).clm_apply contDiffAt_const).clm_apply contDiffAt_const

theorem pair_sm (hu : Smooth u x) (hf : Smooth f x) : ContDiffAt ℝ ∞ (pair u f) x :=
  (deriv_smooth hf.atPt).clm_apply hu.g

theorem den_sm (hu : Smooth u x) : ContDiffAt ℝ ∞ (denom u) x :=
  contDiffAt_const.add (pair_sm hu hu)

theorem dir_lap (hu : Smooth u x) (w : X) :
    fderiv ℝ (lap u) x w = lap (dir w u) x := by
  have hd := ((deriv_smooth (deriv_smooth hu.atPt)).differentiableAt (by simp)).hasFDerivAt
  have h (i : Idx) := (hd.clm_apply (hasFDerivAt_const (𝕜 := ℝ) (axis i) x)).clm_apply
    (hasFDerivAt_const (𝕜 := ℝ) (axis i) x)
  unfold lap
  rw [(HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => h i)).fderiv]
  simp only [sum_apply,add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply,_root_.zero_apply,map_zero,zero_add]
  exact Finset.sum_congr rfl fun i _ =>
    DFunLike.congr_fun (DFunLike.congr_fun (diff_dd hu w) _) _

theorem dir_pair (hu : Smooth u x) (hf : Smooth f x) (w : X) :
    fderiv ℝ (pair u f) x w = pair (dir w u) f x + pair u (dir w f) x := by
  have hd := ((deriv_smooth hf.atPt).differentiableAt (by simp)).hasFDerivAt.clm_apply
    (hu.g.differentiableAt (by simp)).hasFDerivAt
  unfold pair
  rw [hd.fderiv,add_apply,ContinuousLinearMap.comp_apply,hu.gg,hf.hess,hf.symm _ w]
  rfl

theorem dir_form (hu : Smooth u x) (hf : Smooth f x) (hh : Smooth h x) (w : X) :
    fderiv ℝ (form u f h) x w = form u f (dir w h) x + form u (dir w f) h x +
      form (dir w u) f h x := by
  have hd := (((deriv_smooth (deriv_smooth hu.atPt)).differentiableAt (by simp)).hasFDerivAt.clm_apply
    (hf.g.differentiableAt (by simp)).hasFDerivAt).clm_apply
    (hh.g.differentiableAt (by simp)).hasFDerivAt
  unfold form
  rw [hd.fderiv]
  simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
    hf.gg,hh.gg,← diff_dd hu w,dd,add_assoc]

theorem form_sm (hu : Smooth u x) (hf : Smooth f x) (hh : Smooth h x) :
    ContDiffAt ℝ ∞ (form u f h) x :=
  ((deriv_smooth (deriv_smooth hu.atPt)).clm_apply hf.g).clm_apply hh.g

theorem pair_sym (u f : Fun) (x : X) : pair u f x = pair f u x := by
  rw [pair_eq,pair_eq,dot_comm]

theorem form_sym (hu : Smooth u x) (f h : Fun) : form u f h x = form u h f x :=
  hu.symm _ _

theorem dir_den (hu : Smooth u x) (w : X) :
    fderiv ℝ (denom u) x w = 2 * pair u (dir w u) x := by
  unfold denom
  rw [fderiv_const_add,dir_pair hu hu,pair_sym _ u,two_mul]

theorem dir_minimal (hu : Smooth u x) (w : X) :
    fderiv ℝ (minimal u) x w = lin u (dir w u) x := by
  have ha := (den_sm hu).differentiableAt (by simp)
  have hb := hu.lap_sm.differentiableAt (by simp)
  have hc := (form_sm hu hu hu).differentiableAt (by simp)
  unfold minimal lin
  rw [fderiv_fun_sub (ha.fun_mul hb) hc,fderiv_fun_mul ha hb]
  simp only [sub_apply,add_apply,smul_apply,smul_eq_mul,dir_den hu,dir_lap hu,dir_form hu hu hu]
  rw [form_sym hu (dir w u)]
  ring

theorem dir_lin (hu : Smooth u x) (hf : Smooth f x) (w : X) :
    fderiv ℝ (lin u f) x w = lin u (dir w f) x +
    (2 * pair u (dir w u) x * lap f x - 2 * form f u (dir w u) x +
      2 * pair (dir w u) f x * lap u x + 2 * pair u f x * lap (dir w u) x -
      2 * form u (dir w u) f x - 2 * form (dir w u) u f x) := by
  have ha := (den_sm hu).differentiableAt (by simp)
  have hb := hf.lap_sm.differentiableAt (by simp)
  have hc := (form_sm hf hu hu).differentiableAt (by simp)
  have hd := (pair_sm hu hf).differentiableAt (by simp)
  have he := hu.lap_sm.differentiableAt (by simp)
  have hi := (form_sm hu hu hf).differentiableAt (by simp)
  unfold lin
  rw [fderiv_fun_sub (((ha.fun_mul hb).fun_sub hc).fun_add ((hd.const_mul 2).fun_mul he)) (hi.const_mul 2),
    fderiv_fun_add ((ha.fun_mul hb).fun_sub hc) ((hd.const_mul 2).fun_mul he),
    fderiv_fun_sub (ha.fun_mul hb) hc,fderiv_fun_mul ha hb,fderiv_fun_mul (hd.const_mul 2) he,
    fderiv_const_mul hd,fderiv_const_mul hi]
  simp only [sub_apply,add_apply,smul_apply,smul_eq_mul,dir_den hu,dir_lap hu,
    dir_lap hf,dir_pair hu hf,dir_form hu hu hf,dir_form hf hu hu]
  rw [form_sym hf (dir w u)]
  ring

def Minimal (u : Fun) (x : X) : Prop := Smooth u x ∧ ∀ᶠ y in 𝓝 x, minimal u y = 0

theorem Minimal.first (h : Minimal u x) (w : X) : lin u (dir w u) x = 0 := by
  have he : minimal u =ᶠ[𝓝 x] fun _ => 0 := h.2
  rw [← dir_minimal h.1,he.fderiv_eq,fderiv_fun_const]
  rfl

theorem Minimal.trace (h : Minimal u x) :
    form u u u x = denom u x * lap u x :=
  (sub_eq_zero.mp h.2.self_of_nhds).symm

theorem Minimal.second (h : Minimal u x) (w : X) :
    lin u (dir w (dir w u)) x =
    4 * form (dir w u) u (dir w u) x - 4 * pair u (dir w u) x * lap (dir w u) x +
    2 * form u (dir w u) (dir w u) x - 2 * pair (dir w u) (dir w u) x * lap u x := by
  have hh : lin u (dir w u) =ᶠ[𝓝 x] fun _ => 0 :=
    (h.1.and h.2).eventually_nhds.mono fun _ hy =>
      Minimal.first ⟨hy.mono fun _ hz => hz.1,hy.mono fun _ hz => hz.2⟩ w
  have hf := dir_lin h.1 (h.1.d w) w
  rw [hh.fderiv_eq,fderiv_fun_const,Pi.zero_apply,_root_.zero_apply] at hf
  linear_combination -hf

end Submission.Obl.Clifford__gaussianProfile.Curvature
