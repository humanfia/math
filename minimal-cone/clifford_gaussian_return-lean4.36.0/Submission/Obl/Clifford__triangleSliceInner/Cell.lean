-- Adapted from LOT o022, x0063 commit 96ecac0, Clifford__angularGaussian/Cell.lean
import Submission.Obl.Clifford__triangleSliceInner.IntegerPoly

/-! # Radial estimates on one closed subinterval -/

open Set Filter
open scoped Topology
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__triangleSliceInner.Road.Cell
open Submission.Obl.Clifford__triangleSliceInner.Road.Poly

def tau (c : Cell) (r : ℝ) := (r-c.a)/(c.b-r)

def read (c : Cell) (f : Cubic) (r : ℝ) :=
  f.hom (r-c.a) (c.b-r) / (100000000*(c.b-c.a)^3)

def mult (c : Cell) (r : ℝ) :=
  c.p.hom (r-c.a) (c.b-r) / c.q.hom (r-c.a) (c.b-r)

def rate (c : Cell) (r : ℝ) :=
  let t := c.tau r
  let p := eval t c.p.enc
  let q := eval t c.q.enc
  let d := eval t (diff c.p.enc)*q - p*eval t (diff c.q.enc)
  d/q^2 * ((55000*(1+t))^2/c.D)

variable {c : Cell} {r : ℝ}

theorem mult_cont (hc : c.check) : ContinuousOn c.mult (Icc c.a c.b) := by
  have he (f : Cubic) : Continuous (fun s => f.hom (s-c.a) (c.b-s)) := by
    unfold Cubic.hom
    fun_prop
  refine (he _).continuousOn.div (he _).continuousOn ?_
  intro s hs
  exact (Cubic.hom_pos (pos hc) (sub_nonneg.mpr hs.1) (sub_nonneg.mpr hs.2)
    (by linarith [width hc])).ne'

theorem mult_a (hc : c.check) : c.mult c.a = (c.p.a : ℝ)/c.q.a := by
  have hw := sub_pos.mpr (width hc)
  simp only [mult,Cubic.hom,sub_self,mul_zero,zero_pow (by decide : 2 ≠ 0),
    zero_pow (by decide : 3 ≠ 0),zero_mul,add_zero]
  exact mul_div_mul_right _ _ (pow_ne_zero 3 hw.ne')

theorem mult_b (hc : c.check) : c.mult c.b = (c.p.d : ℝ)/c.q.d := by
  have hw := sub_pos.mpr (width hc)
  simp only [mult,Cubic.hom,sub_self,mul_zero,zero_pow (by decide : 2 ≠ 0),
    zero_pow (by decide : 3 ≠ 0),zero_add]
  exact mul_div_mul_right _ _ (pow_ne_zero 3 hw.ne')

theorem D_pos (hc : c.check) : 0 < c.D := by
  have h := width hc
  dsimp only [D,a,b] at *
  linarith

theorem mult_eq (hr : r < c.b) :
    c.mult r = eval (c.tau r) c.p.enc / eval (c.tau r) c.q.enc := by
  have h := sub_pos.mpr hr
  rw [mult,Cubic.hom_eval _ _ h,Cubic.hom_eval _ _ h,mul_div_mul_left _ _ (pow_ne_zero 3 h.ne')]
  rfl

theorem norm_tau (hr : r < c.b) : (1+c.tau r)*(c.b-r) = c.b-c.a := by
  unfold tau
  field_simp [(sub_pos.mpr hr).ne']
  ring

theorem read_eq (hr : r < c.b) (f : Cubic) :
    c.read f r = eval (c.tau r) f.enc / (100000000*(1+c.tau r)^3) := by
  rw [read,Cubic.hom_eval _ _ (sub_pos.mpr hr),← norm_tau hr,mul_pow,← mul_assoc]
  rw [mul_comm (100000000 * _)]
  exact mul_div_mul_left _ _ (pow_ne_zero 3 (sub_pos.mpr hr).ne')

theorem tau_deriv (hc : c.check) (hr : r < c.b) :
    HasDerivAt c.tau ((55000*(1+c.tau r))^2/c.D) r := by
  have he := sub_pos.mpr hr
  have hw := sub_pos.mpr (width hc)
  have hd : c.D = 55000^2*(c.b-c.a) := by unfold D b a; ring
  have hh := ((hasDerivAt_id' r).sub_const c.a).fun_div
    ((hasDerivAt_id' r).const_sub c.b) he.ne'
  have hx : 1+c.tau r = (c.b-c.a)/(c.b-r) := (eq_div_iff he.ne').mpr (norm_tau hr)
  refine hh.congr_deriv ?_
  rw [hd,hx]
  field_simp
  ring

theorem mult_deriv (hc : c.check) (hr : r ∈ Ico c.a c.b) : HasDerivAt c.mult (c.rate r) r := by
  have ht : 0 ≤ c.tau r := div_nonneg (sub_nonneg.mpr hr.1) (sub_nonneg.mpr hr.2.le)
  have he := ((eval_diff (c.tau r) c.p.enc).fun_div (eval_diff _ c.q.enc)
    (Cubic.eval_pos (pos hc) ht).ne').comp r (tau_deriv hc hr.2)
  apply he.congr_of_eventuallyEq
  filter_upwards [Iio_mem_nhds hr.2] with s hs
  exact mult_eq hs

theorem R_eq (hr : r < c.b) : c.R (c.tau r) = r*(55000*(1+c.tau r)) := by
  have h := norm_tau hr
  rw [R]
  unfold b a at h
  linarith

theorem S_eq (hr : r < c.b) : c.S (c.tau r) = (1-r)*(55000*(1+c.tau r)) := by
  have h := R_eq hr
  unfold R at h
  unfold S
  linarith

private theorem algebra {r p q d w g j A K D : ℝ} (hr : r < 1)
    (hq : 0 < q) (ha : 0 < A) (hk : 0 < K) (hd : 0 < D)
    (he : 0 ≤ D * ((w*q*q + 2*(g*p*q) - j*p*p)*((1-r)*A)) -
      K * (D*((4*((1-r)*A)-r*A)*p*q) + 2*((r*A)*((1-r)*A)*((1-r)*A)*d))) :
    2*r*(1-r)*(d/q^2 * (A^2/D)) + (4-r/(1-r))*(p/q) ≤
      w/K + 2*(g/K)*(p/q) - j/K*(p/q)^2 := by
  have hs := sub_pos.mpr hr
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_left _ ha
  field_simp
  linarith only [he]

theorem bound (hc : c.check) (hr : r ∈ Ico c.a c.b) (hu : r < 1) :
    2*r*(1-r)*c.rate r + (4-r/(1-r))*c.mult r ≤
      c.read c.W r + 2*c.read c.G r*c.mult r - c.read c.J r*(c.mult r)^2 := by
  have ht : 0 ≤ c.tau r := div_nonneg (sub_nonneg.mpr hr.1) (sub_nonneg.mpr hr.2.le)
  have he := raw hc ht
  dsimp only at he
  rw [R_eq hr.2,S_eq hr.2,← mul_assoc (100000000:ℝ)] at he
  rw [mult_eq hr.2,read_eq hr.2,read_eq hr.2,read_eq hr.2]
  exact algebra hu (Cubic.eval_pos (pos hc) ht) (by positivity) (by positivity) (D_pos hc) he

end Submission.Obl.Clifford__triangleSliceInner.Road.Cell
