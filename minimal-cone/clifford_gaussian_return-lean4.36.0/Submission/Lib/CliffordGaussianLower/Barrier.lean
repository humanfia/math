import Submission.Lib.CliffordGaussianLower.Slice
import Submission.Lib.CliffordSlice

/-! # A quadratic angular flux on one radial section

The scaled running moment w has w(1) = m and z w' = h v - 3w. The
parameter t later takes the value g m. The comparison in the interior
does not depend on g or its derivative. -/

open Submission.Lib.CliffordAngular.Angular
open Submission.Lib.CliffordEnergy
open Submission.Lib.CliffordWindow
open Submission.Lib.CliffordSlice
open MeasureTheory Set Filter
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordGaussianLower.Barrier

def h (r z : ℝ) : ℝ :=
  let k := 1/8 + 2*r*(1-r)
  3*(1-k) + 9*k*z^6
def hdot (r z : ℝ) : ℝ := 4*r*(1-r)*(1-2*r)*(9*z^6-3)

theorem kernel_eq (r z : ℝ) : kernel r z = z^2 * h r z := by
  dsimp only [kernel,h]
  ring
theorem rate_eq (r z : ℝ) : rate r z = z^2 * hdot r z := by
  delta rate hdot
  ring

def running (r : ℝ) (v : ℝ → ℝ) (z : ℝ) :=
  ∫ x in (0:ℝ)..1, x^2 * h r (x*z) * v (x*z)

theorem interval_eq (f : ℝ → ℝ) :
    (∫ z in (0:ℝ)..1, f z) = ∫ z in Ioo (0:ℝ) 1, f z := by
  rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]

variable {r z t : ℝ} {v n : ℝ → ℝ}

theorem running_one (r : ℝ) (v : ℝ → ℝ) : running r v 1 = moment r v := by
  delta moment
  simp only [running,interval_eq,kernel_eq,mul_one]

theorem running_cont (r : ℝ) (hv : Continuous v) : Continuous (running r v) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  delta Function.uncurry h
  fun_prop

theorem primitive (r : ℝ) (v : ℝ → ℝ) (z : ℝ) :
    z^3 * running r v z = ∫ y in (0:ℝ)..z, kernel r y * v y := by
  by_cases hz : z = 0
  · simp [hz]
  have hh := intervalIntegral.integral_comp_mul_right (a := 0) (b := 1)
    (fun y => kernel r y * v y) hz
  rw [zero_mul,one_mul,smul_eq_mul] at hh
  calc
    _ = z * ∫ x in (0:ℝ)..1, kernel r (x*z) * v (x*z) := by
      rw [running,← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro x _
      dsimp only
      rw [kernel_eq]
      ring
    _ = _ := by rw [hh, mul_inv_cancel_left₀ hz]

theorem running_deriv (r : ℝ) (hv : Continuous v) (hz : 0 < z) :
    HasDerivAt (running r v) ((h r z * v z - 3 * running r v z)/z) z := by
  have hc : Continuous (fun y => kernel r y * v y) := by delta kernel; fun_prop
  have he := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 z)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  refine ((he.div ((hasDerivAt_id' z).fun_pow 3) (pow_ne_zero 3 hz.ne')).congr_deriv
    ?_).congr_of_eventuallyEq ?_
  · rw [← primitive,kernel_eq]
    field_simp
    ring
  · filter_upwards [Ioi_mem_nhds hz] with u hu
    dsimp only [Pi.div_apply]
    rw [← primitive,mul_div_cancel_left₀ _ (pow_ne_zero 3 (ne_of_gt hu))]

structure Field where
  p : ℝ → ℝ
  q : ℝ → ℝ
  c : ℝ → ℝ
  d : ℝ → ℝ
  e : ℝ → ℝ
  j : ℝ → ℝ

def Regular (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Icc 0 1) ∧ ∀ z ∈ Ioo (0:ℝ) 1, DifferentiableAt ℝ f z

structure Good (B : Field) : Prop where
  p : Regular B.p
  q : Regular B.q
  c : Regular B.c
  d : Regular B.d
  e : Regular B.e
  j : Regular B.j
  p1 : B.p 1 = 0
  q1 : B.q 1 = 0
  d1 : B.d 1 = 0

def part (B : Field) (z v w t : ℝ) :=
  B.p z*v^2 + 2*B.q z*v*w + B.c z*w^2 + 2*B.d z*v*t + 2*B.e z*w*t + B.j z*t^2

def flux (B : Field) (r t : ℝ) (v : ℝ → ℝ) (z : ℝ) :=
  2*z*(1-z^2)*(v z)^2 + z^3 * part B z (v z) (running r v z) t

/-- Normalized cost of the angular flux together with the transport term. -/
def cost (B : Field) (r z v n l w t : ℝ) :=
  (3*B.p z + z*deriv B.p z + 2*h r z*B.q z)*v^2 +
  2*(z*deriv B.q z + h r z*B.c z)*v*w + (z*deriv B.c z - 3*B.c z)*w^2 +
  2*z*(B.p z*v+B.q z*w+B.d z*t)*l + 2*t*((3*B.d z+z*deriv B.d z+h r z*B.e z+hdot r z)*v +
    z*deriv B.e z*w + h r z*n) + (3*B.j z+z*deriv B.j z)*t^2

def slope (B : Field) (r z v n l w t : ℝ) :=
  2*(1-3*z^2)*v^2 + 4*z*(1-z^2)*v*l +
  z^2 * cost B r z v n l w t - 2*t*(kernel r z*n + rate r z*v)

variable {B : Field}

theorem flux_cont (hB : Good B) (r t : ℝ) (hv : Continuous v) :
    ContinuousOn (flux B r t v) (Icc 0 1) := by
  have hw := running_cont r hv
  have hp := hB.p.1
  have hq := hB.q.1
  have hc := hB.c.1
  have hd := hB.d.1
  have he := hB.e.1
  have hj := hB.j.1
  have V := hv.continuousOn (s := Icc (0:ℝ) 1)
  have W := hw.continuousOn (s := Icc (0:ℝ) 1)
  have U := ((hp.mul (V.pow 2)).add ((((continuousOn_const (c := (2:ℝ))).mul hq).mul V).mul W)).add
    (hc.mul (W.pow 2))
  have Y := ((U.add ((((continuousOn_const (c := (2:ℝ))).mul hd).mul V).mul (continuousOn_const (c := t)))).add
    ((((continuousOn_const (c := (2:ℝ))).mul he).mul W).mul (continuousOn_const (c := t)))).add (hj.mul (continuousOn_const (c := t^2)))
  exact (((continuousOn_const.mul continuousOn_id).mul
    (continuousOn_const.sub (continuousOn_id.pow 2))).mul (V.pow 2)).add
    ((continuousOn_id.pow 3).mul Y)

theorem flux_one (hB : Good B) (r g : ℝ) (v : ℝ → ℝ) :
    flux B r (g*moment r v) v 1 =
      (B.c 1+2*B.e 1*g+B.j 1*g^2) * (moment r v)^2 := by
  rw [flux,running_one,part,hB.p1,hB.q1,hB.d1]
  ring

theorem flux_zero (B : Field) (r t : ℝ) (v : ℝ → ℝ) : flux B r t v 0 = 0 := by
  simp [flux]

set_option maxHeartbeats 800000 in
theorem flux_deriv (hB : Good B) (r t n : ℝ) (hv : Differentiable ℝ v)
    (hz : z ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (flux B r t v) (slope B r z (v z) n (deriv v z) (running r v z) t) z := by
  have Z := hasDerivAt_id' z
  have V := (hv z).hasDerivAt
  have W := running_deriv r hv.continuous hz.1
  have P := (hB.p.2 z hz).hasDerivAt
  have Q := (hB.q.2 z hz).hasDerivAt
  have C := (hB.c.2 z hz).hasDerivAt
  have D := (hB.d.2 z hz).hasDerivAt
  have E := (hB.e.2 z hz).hasDerivAt
  have J := (hB.j.2 z hz).hasDerivAt
  have U := ((P.fun_mul (V.fun_pow 2)).fun_add (((Q.const_mul 2).fun_mul V).fun_mul W)).fun_add
    (C.fun_mul (W.fun_pow 2))
  have Y := ((U.fun_add (((D.const_mul 2).fun_mul V).mul_const t)).fun_add
    (((E.const_mul 2).fun_mul W).mul_const t)).fun_add (J.mul_const (t^2))
  have X := ((Z.const_mul 2).fun_mul ((Z.fun_pow 2).const_sub 1)).fun_mul (V.fun_pow 2)
  refine (X.fun_add ((Z.fun_pow 3).fun_mul Y)).congr_deriv ?_
  rw [slope,cost,kernel_eq,rate_eq]
  have hh := hz.1.ne'
  field_simp
  ring

open Submission.Lib.CliffordTriangle

/-- Pointwise matrix inequality on the open angular interval, with strictness
only needed in one direction. -/
def Dominates (B : Field) (r z : ℝ) (x : Space) : Prop :=
  ∀ v n l w t : ℝ, let H := Normalize.matrix x (0,v,n,l) (0,v,n,l)
                  cost B r z v n l w t ≤ H ∧ (H ≤ cost B r z v n l w t → v = 0)

def Riccati (B : Field) (r g g' : ℝ) : Prop :=
  2*r*(1-r)*g' + (4-r/(1-r))*g ≤ B.c 1 + 2*B.e 1*g + B.j 1*g^2

def density (A : Function2) (r : ℝ) (v n : ℝ → ℝ) (z : ℝ) :=
  hess (base A (r,z)) (0,v z,n z,deriv v z) (0,v z,n z,deriv v z)

def advance (r : ℝ) (v n : ℝ → ℝ) (z : ℝ) := kernel r z*n z + rate r z*v z

variable {A : Function2}

theorem density_cont (ha : Triangle.Data A) (hr : r ∈ Icc (0:ℝ) 1)
    (hv : ContDiff ℝ ∞ v) (hn : Continuous n) : ContinuousOn (density A r v n) (Icc 0 1) := by
  have hd : Continuous (deriv v) := hv.continuous_deriv (by simp)
  have hu : Continuous (fun z => ((0,v z,n z,deriv v z) : Space)) := by fun_prop
  intro z hz
  have hi : (r,z) ∈ closedStrip := ⟨hr,le_trans (by norm_num) hz.1,hz.2⟩
  have he : ContDiffAt ℝ ∞ hess (base A (r,z)) :=
    ((lag_smooth (mass_pos ha hi)).fderiv_right (m := ∞) (by simp)).fderiv_right (by simp)
  have hb : Continuous (fun z => base A (r,z)) :=
    (base_cont ha).comp (continuous_const.prodMk continuous_id)
  exact ((he.continuousAt.comp (f := fun y => base A (r,y)) (x := z) hb.continuousAt).clm_apply hu.continuousAt
    |>.clm_apply hu.continuousAt).continuousWithinAt

theorem advance_cont (r : ℝ) (hv : Continuous v) (hn : Continuous n) :
    Continuous (advance r v n) := by
  delta advance kernel rate
  fun_prop

theorem gap (ha : Triangle.Data A) (hw : Window A) (hr : r ∈ Icc (0:ℝ) 1)
    (hz : z ∈ Ioo (0:ℝ) 1) (v n : ℝ → ℝ) (B : Field) (t : ℝ) :
    density A r v n z - 2*t*advance r v n z -
      slope B r z (v z) (n z) (deriv v z) (running r v z) t =
    z^2 * (Normalize.matrix (base A (r,z)) (0,v z,n z,deriv v z) (0,v z,n z,deriv v z) -
      cost B r z (v z) (n z) (deriv v z) (running r v z) t) := by
  have hi : (r,z) ∈ closedStrip := ⟨hr,le_trans (by norm_num) hz.1.le,hz.2.le⟩
  rw [density,Normalize.hess_eq _ _ (mass_pos ha hi) (Normalize.lin_pos ha hw hi) (by rfl)]
  delta base
  dsimp only [advance,slope]
  ring

theorem comparison (ha : Triangle.Data A) (hw : Window A) (hr : r ∈ Icc (0:ℝ) 1)
    (hB : Good B) (hdom : ∀ z ∈ Ioo (0:ℝ) 1, Dominates B r z (base A (r,z)))
    (hv : ContDiff ℝ ∞ v) (hn : Continuous n) (t : ℝ) :
    flux B r t v 1 ≤ slice A r v n - 2*t*transport r v n ∧
    (slice A r v n - 2*t*transport r v n ≤ flux B r t v 1 →
      ∀ z ∈ Ioo (0:ℝ) 1, v z = 0) := by
  have hd := density_cont ha hr hv hn
  have hc := advance_cont r hv.continuous hn
  have hy : ContinuousOn (fun z => density A r v n z - 2*t*advance r v n z) (Icc 0 1) := hd.sub (continuousOn_const (c := 2*t) |>.mul hc.continuousOn)
  have hi := Slice.compare zero_le_one hy (flux_cont hB r t hv.continuous)
  have he : (∫ z in (0:ℝ)..1, density A r v n z - 2*t*advance r v n z) =
      slice A r v n - 2*t*transport r v n := by
    rw [intervalIntegral.integral_sub (g := fun z => 2*t*advance r v n z) (hd.intervalIntegrable_of_Icc zero_le_one)
      ((continuous_const.mul hc).intervalIntegrable 0 1),intervalIntegral.integral_const_mul,
      interval_eq,interval_eq]
    rfl
  specialize hi (by
    intro z hz
    refine ⟨_,flux_deriv hB r t (n z) (hv.differentiable (by simp)) hz,sub_nonneg.mp ?_⟩
    rw [gap ha hw hr hz]
    exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr ((hdom z hz) _ _ _ _ _).1))
  rw [flux_zero,sub_zero,he] at hi
  refine ⟨hi.1,fun hle z hz => ?_⟩
  have heq := (hi.2 hle z hz).unique (flux_deriv hB r t (n z) (hv.differentiable (by simp)) hz)
  have he0 := sub_eq_zero.mpr heq
  rw [gap ha hw hr hz] at he0
  exact ((hdom z hz) _ _ _ (running r v z) t).2
    (sub_eq_zero.mp ((mul_eq_zero.mp he0).resolve_left (pow_ne_zero 2 hz.1.ne'))).le

theorem section_bound (ha : Triangle.Data A) (hw : Window A) (hr : r ∈ Icc (0:ℝ) 1)
    (hB : Good B) (hdom : ∀ z ∈ Ioo (0:ℝ) 1, Dominates B r z (base A (r,z)))
    {g g' : ℝ} (hg : Riccati B r g g') (hv : ContDiff ℝ ∞ v) (hn : Continuous n) :
    lower r g g' v n ≤ slice A r v n ∧
      (slice A r v n = lower r g g' v n → ∀ z ∈ Ioo (0:ℝ) 1, v z = 0) := by
  have hi := comparison ha hw hr hB hdom hv hn (g*moment r v)
  rw [flux_one hB] at hi
  have hh := mul_le_mul_of_nonneg_right hg (sq_nonneg (moment r v))
  delta lower
  constructor
  · linarith only [hi.1,hh]
  · intro he
    apply hi.2
    linarith only [he,hh]

theorem certificate (ha : Triangle.Data A) (hw : Window A) {a b : ℝ}
    (ha0 : 0 ≤ a) (hb1 : b ≤ 1)
    (g : ℝ → ℝ) (hg : ContinuousOn g (Icc a b))
    (hs : ∀ r ∈ Ioo a b, ∃ B : Field, ∃ d : ℝ, Good B ∧
      (∀ z ∈ Ioo (0:ℝ) 1, Dominates B r z (base A (r,z))) ∧
      HasDerivWithinAt g d (Ici r) r ∧ Riccati B r (g r) d) :
    Certificate A a b := by
  refine ⟨g,hg,?_⟩
  intro r hr
  obtain ⟨B,d,hB,hd,hg',hp⟩ := hs r hr
  exact ⟨d,hg',fun _ _ hv hn =>
    section_bound ha hw ⟨ha0.trans hr.1.le,hr.2.le.trans hb1⟩ hB hd hp hv hn⟩

end Submission.Lib.CliffordGaussianLower.Barrier
