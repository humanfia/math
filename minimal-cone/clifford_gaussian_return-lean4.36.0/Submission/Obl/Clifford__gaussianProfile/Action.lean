import Submission.Obl.Clifford__gaussianProfile.Principal

/-! # Product rules and the slope barrier for the linearization -/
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

variable {u f h : Fun} {x w : X} {k : ℝ}

/-- The second-order part of the operator. -/
def symbol (u : Fun) (x : X) : Symb X :=
  (2 * denom u x) • metric (grad u x)

def pairing (u : Fun) (x : X) (f h : Fun) :=
  symbol u x ((fderiv ℝ f x).smulRight (fderiv ℝ h x))

theorem symbol_eq (u : Fun) (x : X) (A : Hess X) :
    symbol u x A = denom u x * (∑ i : Idx, A (axis i) (axis i)) - A (grad u x) (grad u x) := by
  rw [symbol,smul_apply,smul_eq_mul,metric_apply,denom,pair_eq]
  have ha := denom_pos (grad u x)
  field_simp

theorem cross_eq (u : Fun) (x : X) (f h : Fun) :
    pairing u x f h = denom u x * pair f h x - pair u f x * pair u h x := by
  rw [pairing,symbol_eq,pair_eq]
  simp only [ContinuousLinearMap.smulRight_apply]
  rfl

theorem lin_eq (u f : Fun) (x : X) : lin u f x =
    symbol u x (dd f x) + 2 * pair u f x * lap u x - 2 * form u u f x := by
  rw [lin,symbol_eq]
  rfl

theorem lin_max (u : Fun) (h : ContDiffAt ℝ ∞ f x) (hm : IsLocalMax f x) :
    lin u f x ≤ 0 := by
  have he := (metric_ell (grad u x)).1 _ (max_dd h hm)
  rw [lin_eq,symbol,smul_apply,smul_eq_mul]
  have hg : grad f x = 0 := by ext i; simp [grad,hm.fderiv_eq_zero]
  simpa only [form,pair,hg,hm.fderiv_eq_zero,_root_.zero_apply,mul_zero,
    zero_mul,map_zero,sub_zero,add_zero] using
      mul_nonpos_of_nonneg_of_nonpos (mul_pos zero_lt_two (denom_pos' u x)).le he

theorem lin_add (u : Fun) (hf : ContDiffAt ℝ ∞ f x) (hh : ContDiffAt ℝ ∞ h x) (a : ℝ) :
    lin u (fun y => f y + a * h y) x = lin u f x + a * lin u h x := by
  have he : symbol u x (dd (fun y => f y + a * h y) x) =
      symbol u x (dd f x) + a * symbol u x (dd h x) :=
    op_add hf hh (symbol u) a
  have hd : fderiv ℝ (fun y => f y + a * h y) x = fderiv ℝ f x + a • fderiv ℝ h x := by
    rw [fderiv_fun_add (hf.differentiableAt (by simp))
      ((hh.differentiableAt (by simp)).const_mul _),fderiv_const_mul (hh.differentiableAt (by simp))]
  have hg : grad (fun y => f y + a * h y) x = grad f x + a • grad h x := by
    ext i
    simp only [grad,hd,add_apply,smul_apply,Pi.add_apply,Pi.smul_apply]
  rw [lin_eq,lin_eq,lin_eq,he]
  simp only [form,pair,hd,hg,add_apply,smul_apply,map_add,map_smul,smul_eq_mul]
  ring

theorem lin_mul (u : Fun) (hf : ContDiffAt ℝ ∞ f x) (hh : ContDiffAt ℝ ∞ h x) :
    lin u (fun y => f y * h y) x =
      f x * lin u h x + h x * lin u f x + 2 * pairing u x f h := by
  have hd := fderiv_fun_mul (hf.differentiableAt (by simp)) (hh.differentiableAt (by simp))
  have hg : grad (fun y => f y * h y) x = f x • grad h x + h x • grad f x := by
    ext i
    simp only [grad,hd,add_apply,smul_apply,Pi.add_apply,Pi.smul_apply]
  rw [lin_eq,lin_eq,lin_eq,dd_mul hf hh]
  simp only [map_add,map_smul,smul_eq_mul]
  rw [← pairing,← pairing,cross_eq,cross_eq,pair_sym h f]
  simp only [form,pair,hd,hg,add_apply,smul_apply,map_add,map_smul,smul_eq_mul]
  ring

theorem lin_const (u : Fun) (x : X) (c : ℝ) : lin u (fun _ => c) x = 0 := by
  have hg : grad (fun _ : X => c) x = 0 := by ext; simp [grad]
  simp [lin_eq,dd,pair,form,hg]

theorem lin_sum (u : Fun) {F : Idx → Fun} (h : ∀ i, ContDiffAt ℝ ∞ (F i) x) :
    lin u (fun y => ∑ i, F i y) x = ∑ i, lin u (F i) x := by
  have he : symbol u x (dd (fun y => ∑ i, F i y) x) =
      ∑ i, symbol u x (dd (F i) x) :=
    op_sum _ (fun i _ => h i) (symbol u)
  have hd := fderiv_fun_sum (u := Finset.univ) fun i _ => (h i).differentiableAt (by simp)
  have hg : grad (fun y => ∑ i, F i y) x = ∑ i, grad (F i) x := by
    ext j
    simp only [grad,hd,sum_apply,Finset.sum_apply]
  simp only [lin_eq,he,pair,form,hd,hg,sum_apply,map_sum,Finset.mul_sum,Finset.sum_mul,
    Finset.sum_sub_distrib,Finset.sum_add_distrib]

def power (u : Fun) (x : X) :=
  ∑ i : Idx, dir (axis i) u x * dir (axis i) u x

theorem power_eq (u : Fun) (x : X) : power u x = dot (grad u x) (grad u x) := rfl

theorem power_sm (h : Smooth u x) : ContDiffAt ℝ ∞ (power u) x :=
  ContDiffAt.sum fun _ _ => (h.d _).atPt.mul (h.d _).atPt

theorem slope_strict (h : Minimal u x) (ht : dd u x w w ≠ 0) :
    0 < lin u (power u) x := by
  unfold power
  rw [lin_sum (F := fun i y => dir (axis i) u y * dir (axis i) u y) u
    (fun i => (h.1.d _).atPt.mul (h.1.d _).atPt)]
  have hi : ∃ i, fderiv ℝ (dir (axis i) u) x ≠ 0 := by
    by_contra! h'
    have hh : grad (dir w u) x = 0 := by
      ext i
      change fderiv ℝ (dir w u) x (axis i) = 0
      rw [h.1.hess,h.1.symm,← h.1.hess,h' i]
      rfl
    apply ht
    rw [← h.1.hess,grad_eval,hh,dot_comm]
    simp [dot]
  have he (i : Idx) : lin u (fun y => dir (axis i) u y * dir (axis i) u y) x =
      2 * pairing u x (dir (axis i) u) (dir (axis i) u) := by
    rw [lin_mul u (h.1.d _).atPt (h.1.d _).atPt,h.first]
    ring
  have hp (i : Idx) (hn : fderiv ℝ (dir (axis i) u) x ≠ 0) :
      0 < pairing u x (dir (axis i) u) (dir (axis i) u) := by
    rw [pairing,symbol,smul_apply,smul_eq_mul]
    exact mul_pos (mul_pos zero_lt_two (denom_pos' u x)) ((metric_ell _).2 _ hn)
  simp only [he]
  apply Finset.sum_pos'
  · intro i _
    by_cases hf : fderiv ℝ (dir (axis i) u) x = 0
    · simp [pairing,hf]
    exact (mul_pos zero_lt_two (hp i hf)).le
  obtain ⟨i,hi⟩ := hi
  exact ⟨i,Finset.mem_univ _,mul_pos zero_lt_two (hp i hi)⟩

theorem Principal.cross_dir (h : Principal u x w k) (hu : Smooth u x) (f : Fun) :
    pairing u x (dir w u) f = k * denom u x * dir w f x := by
  rw [cross_eq,h.cross hu,pair,h.gradient hu,map_smul,map_add,map_smul]
  simp only [smul_eq_mul,pair,dir]
  ring

end Submission.Obl.Clifford__gaussianProfile.Curvature
