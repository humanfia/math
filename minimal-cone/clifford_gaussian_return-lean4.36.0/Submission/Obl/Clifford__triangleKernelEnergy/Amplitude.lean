import Submission.Obl.Clifford__triangleKernelEnergy.Reparam
import Submission.Lib.CliffordEven.Square

/-! # The even amplitude associated to an odd fixed displacement

Divide by both axes before applying the positive Jacobian multiplier.
A positive extension of 1 + r A² avoids division by zero outside r ≥ 0.
-/

open Submission.Lib.CliffordAngular.Angular
open Submission.Lib.CliffordWindow
open Submission.Lib.CliffordTriangle.Triangle
open Submission.Lib.CliffordEnergy (Point amp amp_smooth)
open Filter Set Real
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__triangleKernelEnergy.Motion

variable {A D V : ℝ × ℝ → ℝ} {p : Point}

theorem divide (hd : ContDiff ℝ ∞ D) (h0 : ∀ z, D (0,z) = 0) :
    ∃ U : Function2, ContDiff ℝ ∞ U ∧ ∀ r z, r * U (r,z) = D (r,z) := by
  obtain ⟨f,hf,he⟩ := Submission.Lib.CliffordEven.Seeley.divide_axis
    (f := fun x => D (x.1,x.2.1)) (hd.comp (contDiff_fst.prodMk contDiff_snd.fst))
      (fun _ => h0 _)
  refine ⟨fun x => 2*f (x.1,x.2,0),contDiff_const.mul
    (hf.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))),fun r z => ?_⟩
  rw [← he (r,z,0)]
  dsimp only [smul_eq_mul]
  ring

theorem divide_both (hd : ContDiff ℝ ∞ D) (ho : ∀ r z, D (r,-z) = -D (r,z))
    (h0 : ∀ z, D (0,z) = 0) :
    ∃ V : Function2, ContDiff ℝ ∞ V ∧ (∀ r z, V (r,-z) = V (r,z)) ∧
      ∀ r z, D (r,z) = r*z*V (r,z) := by
  obtain ⟨u,hu,he⟩ := divide hd h0
  let g : Function2 := fun x => (u (x.2,x.1)-u (x.2,-x.1))/2
  have hg : ContDiff ℝ ∞ g :=
    ((hu.comp (contDiff_snd.prodMk contDiff_fst)).sub
      (hu.comp (contDiff_snd.prodMk contDiff_fst.neg))).div_const 2
  obtain ⟨v,hv,hv'⟩ := divide hg (by simp [g])
  refine ⟨fun x => (v (x.2,x.1)+v (-x.2,x.1))/2,
    ((hv.comp (contDiff_snd.prodMk contDiff_fst)).add
      (hv.comp (contDiff_snd.neg.prodMk contDiff_fst))).div_const 2,
    fun r z => by simp [add_comm],fun r z => ?_⟩
  have ha := hv' z r
  have hb := hv' (-z) r
  simp only [g,neg_neg] at ha hb
  dsimp only
  linear_combination -r/2*ha + r/2*hb - 1/2*he r z + 1/2*he r (-z) + 1/2*ho r z

def guard (x : ℝ) := 1 + smoothTransition (1+x) * x

theorem guard_pos (x : ℝ) : 0 < guard x := by
  unfold guard
  rcases le_or_gt (1+x) 0 with h|h
  · rw [smoothTransition.zero_of_nonpos h]; norm_num
  rcases le_total 0 x with hx|hx
  · exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg (smoothTransition.nonneg _) hx)
  linarith [mul_le_mul_of_nonpos_right (smoothTransition.le_one (1+x)) hx]

def amplitude (A V : Function2) (x : Point) :=
  -dt (time A) (x.1,x.1*x.2) * V x / guard (x.1*amp A x^2)

theorem amp_regular (ha : Data A) (hv : ContDiff ℝ ∞ V) :
    ContDiff ℝ ∞ (amplitude A V) := by
  have hh : ContDiff ℝ ∞ guard :=
    contDiff_const.add ((smoothTransition.contDiff.comp
      (contDiff_const.add contDiff_id)).mul contDiff_id)
  exact ((((dt_smooth (time_smooth ha)).comp (contDiff_fst.prodMk
      (contDiff_fst.mul contDiff_snd))).neg.mul hv).div
      (hh.comp (contDiff_fst.mul ((amp_smooth ha).pow 2))) (fun _ => (guard_pos _).ne'))

theorem slope_even (ha : Data A) (r q : ℝ) :
    dt (time A) (r,-q) = dt (time A) (r,q) := by
  have h := (time_deriv ha r (-q)).comp q (hasDerivAt_id' q).neg
  have he : (fun t => time A (r,-t)) = fun t => -time A (r,t) := by
    funext t
    simp only [time,ha.even,neg_mul]
  have h' := (time_deriv ha r q).neg
  have ht : HasDerivAt (fun t => time A (r,-t)) (dt (time A) (r,-q)*(-1)) q := h
  rw [he] at ht
  linarith [ht.unique h']

theorem amp_even (ha : Data A) (hv : ∀ r z, V (r,-z) = V (r,z)) (r z : ℝ) :
    amplitude A V (r,-z) = amplitude A V (r,z) := by
  simp only [amplitude,amp,hv,mul_neg,slope_even ha,ha.even]

theorem detect (ha : Data A) (hd : ContDiff ℝ ∞ D)
    (he : ∀ r z, D (r,z) = r*z*V (r,z))
    (hz : ∀ x ∈ strip, amplitude A V x = 0)
    (r z : ℝ) (hr : 0 < r) (hr' : r ≤ 1) (ht : |z| ≤ 1) : D (r,z) = 0 := by
  have hh : EqOn D (fun _ => 0) strip := by
    intro p hp
    have hj := hz p hp
    rw [amplitude,div_eq_zero_iff] at hj
    have he' := hj.resolve_right (guard_pos _).ne'
    have hv := (mul_eq_zero.mp he').resolve_left (neg_ne_zero.mpr (ha.slope _).ne')
    rw [he p.1 p.2,hv,mul_zero]
  have hm : (r,z) ∈ closure strip := by
    rw [strip,closure_prod_eq,closure_Ioo (by norm_num : (0:ℝ) ≠ 1),
      closure_Ioo (by norm_num : (-1:ℝ) ≠ 1)]
    exact ⟨⟨hr.le,hr'⟩,abs_le.mp ht⟩
  exact hh.closure hd.continuous continuous_const hm

def velocity (A V : Function2) (p : Point) := -p.2 * V p / (1 + shape A p ^ 2)

theorem vel_regular (ha : Data A) (hv : ContDiff ℝ ∞ V) (p : Point) (hp : p ∈ strip) :
    ContDiffAt ℝ ∞ (velocity A V) p :=
  (contDiffAt_snd.neg.mul hv.contDiffAt).div
    (contDiffAt_const.add ((shape_smooth ha _ _ hp.1.1).pow 2))
    (by dsimp; positivity)

theorem slope_T (ha : Data A) (r z : ℝ) (hr : 0 < r) :
    dt (T A) (r,z) = √r * dt (time A) (r,r*z) := by
  have hx := (Euler.dZ ((T_smooth ha r z hr).differentiableAt (by simp))).const_mul (√r)
  have hy := (time_deriv ha r (r*z)).comp z ((hasDerivAt_id' z).const_mul r)
  have he : (fun t => √r * T A (r,t)) = fun t => time A (r,r*t) :=
    funext fun t => time_T r t hr
  rw [he] at hx
  apply mul_left_cancel₀ (Real.sqrt_pos.mpr hr).ne'
  rw [hx.unique hy,mul_one,← mul_assoc,← pow_two,Real.sq_sqrt hr.le]
  ring

open Submission.Lib.CliffordTriangle.Cylinder hiding strip

theorem jacobian (ha : Data A) (hp : p ∈ strip) :
    dt (Q A) p + 2*shape A p * dt (T A) p = 1+shape A p^2 := by
  change (jet (Q A) p).b + 2*shape A p*(jet (T A) p).b = _
  rw [jet_T ha p.1 p.2 hp.1.1,jet_Q ha p.1 p.2 hp.1.1]
  dsimp only [latitude,block,Submission.Lib.CliffordTriangle.Cylinder.prod,tAxis,jet]
  ring

theorem first_component (ha : Data A) (V : Function2) (hp : p ∈ strip) :
    p.2 * variation (amplitude A V) p = dt (T A) p * velocity A V p := by
  have hs : guard (p.1 * amp A p ^ 2) = 1 + shape A p ^ 2 := by
    rw [guard,smoothTransition.one_of_one_le (by
      exact le_add_of_nonneg_right (mul_nonneg hp.1.1.le (sq_nonneg _))),one_mul,
      shape,mul_pow,Real.sq_sqrt hp.1.1.le]
    rfl
  rw [variation,amplitude,hs,velocity,slope_T ha p.1 p.2 hp.1.1]
  ring

theorem second_component (ha : Data A) (he : ∀ r z, D (r,z) = r*z*V (r,z))
    (hp : p ∈ strip) :
    -2 * p.2 * shape A p * variation (amplitude A V) p =
      dt (Q A) p * velocity A V p + D p / p.1 := by
  have hh : (1+shape A p^2) * velocity A V p = -(D p / p.1) := by
    rw [velocity,he p.1 p.2]
    have hr := hp.1.1.ne'
    have hx : 1+shape A p^2 ≠ 0 := by positivity
    field_simp
  linear_combination -2*shape A p*first_component ha V hp -
    velocity A V p*jacobian ha hp - hh

end Submission.Obl.Clifford__triangleKernelEnergy.Motion
