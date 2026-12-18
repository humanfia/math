import Submission.Lib.CliffordEnergy
import Submission.Lib.CliffordWindowBounds

/-! # Removing the angular divergence before estimating the Hessian

With e = 1-z² we have L = 1 + ∂z (z e b²) + z² N. In particular the
Hessian of N is smooth at z = 0. This identity extracts the entire
vanishing factor even for graphs that do not satisfy the equation. -/

open Submission.Lib.CliffordAngular.Angular
open Submission.Lib.CliffordTriangle
open Submission.Lib.CliffordTriangle.Triangle
open Submission.Lib.CliffordWindow
open Submission.Lib.CliffordEnergy
open MeasureTheory Set Filter
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordGaussianLower.Normalize

def lin (x : Space) :=
  let z := x.1
  let b := x.2.1
  let c := x.2.2.2
  1+b^2+2*z*(1-z^2)*b*c

def remainder (x : Space) :=
  let z := x.1
  let b := x.2.1
  let a := x.2.2.1
  let c := x.2.2.2
  (1+b^2)^2*(a^2-b^2)+4*(1-z^2)*(1+z^2*b^2)*c^2

def normal (x : Space) := 3*x.2.1^2 + remainder x / (lag x + lin x)
def matrix := fderiv ℝ (fderiv ℝ normal)

theorem decompose (x : Space) : mass x = lin x ^ 2 + x.1^2 * remainder x := by
  dsimp only [mass,Cylinder.area,lin,remainder]
  ring

theorem lin_smooth : ContDiff ℝ ∞ lin := by delta lin; fun_prop
theorem mass_smooth : ContDiff ℝ ∞ mass := by delta mass Cylinder.area; fun_prop

theorem lin_lower {x : Space} (hz : |x.1| ≤ 1) (hc : |x.2.2.2| ≤ 1/2) : 3/4 ≤ lin x := by
  have he : |1-x.1^2| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith [abs_le.mp hz]
  have hu : |x.1 * (1-x.1^2) * x.2.2.2| ≤ 1/2 := by
    rw [abs_mul,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ((mul_le_of_le_one_left (abs_nonneg _) hz).trans he)).trans hc
  have ht := sq_le_sq' (abs_le.mp hu).1 (abs_le.mp hu).2
  dsimp only [lin]
  linarith only [ht,sq_nonneg (x.2.1 + x.1*(1-x.1^2)*x.2.2.2)]

theorem normal_smooth {x : Space} (hx : 0 < mass x) (hl : 0 < lin x) :
    ContDiffAt ℝ ∞ normal x := by
  have hn : lag x + lin x ≠ 0 := (add_pos (Real.sqrt_pos.mpr hx) hl).ne'
  have he : ContDiff ℝ ∞ remainder := by delta remainder; fun_prop
  exact (contDiffAt_const.mul (contDiffAt_snd.fst.pow 2)).add
    (he.contDiffAt.div ((lag_smooth hx).add lin_smooth.contDiffAt) hn)

theorem lag_eq {x : Space} (hx : 0 < mass x) (hl : 0 < lin x) :
    lag x = 1 + (1-3*x.1^2)*x.2.1^2 + 2*x.1*(1-x.1^2)*x.2.1*x.2.2.2 +
      x.1^2 * normal x := by
  have hn : lag x + lin x ≠ 0 := (add_pos (Real.sqrt_pos.mpr hx) hl).ne'
  have hd : lag x - lin x = x.1^2 * (remainder x / (lag x + lin x)) := by
    rw [← mul_div_assoc,eq_div_iff hn,mul_comm,← sq_sub_sq]
    delta lag
    rw [Real.sq_sqrt hx.le,decompose]
    ring
  dsimp only [normal]
  rw [mul_add,← hd]
  dsimp only [lin]
  ring

variable {A : ℝ × ℝ → ℝ} {p : Point}

theorem angular_bound (ha : Data A) (hw : Window A) (hp : p ∈ closedStrip) :
    |(base A p).2.2.2| ≤ 1/2 := by
  rcases hp.1.1.eq_or_lt with h|h
  · delta base vel
    simp only [← h,Real.sqrt_zero,zero_mul,abs_zero]
    norm_num
  have hz : |p.2| ≤ 1 := abs_le.mpr hp.2
  have hc := Submission.Lib.CliffordWindowBounds.center_ang h hp.1.2 hz
  have hy := Submission.Lib.CliffordWindowBounds.coord_mem hp.1
  have hr := Real.sqrt_le_one.mpr hy.2
  have he := (hw p.1 p.2 h hp.1.2 hz).2.2
  delta base
  rw [vel_eq (amp_smooth ha) h]
  change |dt (shape A) (p.1,p.2)| ≤ 1 / 2
  linarith [abs_le.mp he,abs_le.mp hc, abs_sub_abs_le_abs_sub
    (dt (shape A) (p.1,p.2)) (dt center (p.1,p.2))]

theorem lin_pos (ha : Data A) (hw : Window A) (hp : p ∈ closedStrip) :
    0 < lin (base A p) :=
  lt_of_lt_of_le (by norm_num : (0:ℝ) < 3/4)
    (lin_lower (abs_le.mpr hp.2) (angular_bound ha hw hp))

theorem hess_eq (x v : Space) (hx : 0 < mass x) (hl : 0 < lin x) (hv : v.1 = 0) :
    hess x v v = 2*(1-3*x.1^2)*v.2.1^2 + 4*x.1*(1-x.1^2)*v.2.1*v.2.2.2 +
      x.1^2 * matrix x v v := by
  let g := fun s : ℝ => x + s • v
  have hg (s : ℝ) : HasDerivAt g v s := by
    simpa only [one_smul] using ((hasDerivAt_id' s).smul_const v).const_add x
  have he : g 0 = x := by simp [g]
  have hr : ∀ᶠ s in 𝓝 (0:ℝ), 0 < mass (g s) ∧ 0 < lin (g s) := by
    have h : 0 < mass (g 0) ∧ 0 < lin (g 0) := he.symm ▸ And.intro hx hl
    exact ((mass_smooth.continuous.continuousAt.comp (hg 0).continuousAt).eventually
      (lt_mem_nhds h.1)).and ((lin_smooth.continuous.continuousAt.comp
      (hg 0).continuousAt).eventually (lt_mem_nhds h.2))
  let a := 1-3*x.1^2
  let k := 2*x.1*(1-x.1^2)
  let b := fun s : ℝ => x.2.1+s*v.2.1
  let c := fun s : ℝ => x.2.2.2+s*v.2.2.2
  have hb (s : ℝ) : HasDerivAt b v.2.1 s := by
    simpa only [one_mul] using ((hasDerivAt_id' s).mul_const v.2.1).const_add x.2.1
  have hc (s : ℝ) : HasDerivAt c v.2.2.2 s := by
    simpa only [one_mul] using ((hasDerivAt_id' s).mul_const v.2.2.2).const_add x.2.2.2
  have hs : lag ∘ g =ᶠ[𝓝 (0:ℝ)]
      (fun s => 1 + a*(b s*b s) + k*b s*c s + x.1^2 * normal (g s)) := by
    filter_upwards [hr] with s hm
    have hz : (g s).1 = x.1 := by simp [g,hv]
    rw [Function.comp_apply,lag_eq hm.1 hm.2,hz,pow_two (g s).2.1]
    rfl
  let t := fun s => fderiv ℝ normal (g s) v
  have hs' : deriv (lag ∘ g) =ᶠ[𝓝 (0:ℝ)] fun s =>
      a*(v.2.1*b s+b s*v.2.1)+(k*v.2.1*c s+k*b s*v.2.2.2) + x.1^2*t s := by
    refine hs.deriv.trans ?_
    filter_upwards [hr] with s hm
    have hh := ((normal_smooth hm.1 hm.2).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s
      (hg s)
    exact ((((((hb s).fun_mul (hb s)).const_mul a).const_add 1).fun_add
      (((hb s).const_mul k).fun_mul (hc s))).fun_add (hh.const_mul (x.1^2))).deriv
  have hm := hr.self_of_nhds
  have hf := (normal_smooth hm.1 hm.2).fderiv_right (m := ∞) (by simp)
  have hd := ((hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 (hg 0)).clm_apply
    (hasDerivAt_const (0:ℝ) v)
  rw [he,map_zero,add_zero] at hd
  have ht : HasDerivAt t (matrix x v v) 0 := hd
  have hu := ((((hb 0).const_mul v.2.1).fun_add ((hb 0).mul_const v.2.1)).const_mul a).fun_add
    (((hc 0).const_mul (k*v.2.1)).fun_add (((hb 0).const_mul k).mul_const v.2.2.2))
  rw [← second_line x v hx]
  change deriv (deriv (lag ∘ g)) 0 = _
  rw [hs'.deriv_eq,(hu.fun_add (ht.const_mul _)).deriv]
  dsimp only [a,k]
  ring

end Submission.Lib.CliffordGaussianLower.Normalize
