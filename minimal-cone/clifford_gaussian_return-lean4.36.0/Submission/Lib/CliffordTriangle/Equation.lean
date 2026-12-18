import Submission.Lib.CliffordTriangle.Inverse

/-! # On the fixed strip for all scales -/
open Filter Set CliffordGaussianReturn
open scoped ContDiff Topology
open Submission.Lib.CliffordAngular.Angular
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordTriangle.Triangle
open Cylinder

def shape (A : Function2) (x : ℝ × ℝ) :=
  √x.1 * A (x.1,x.1*x.2)
def T (A : Function2) (x : ℝ × ℝ) := x.2 * shape A x
def Q (A : Function2) (x : ℝ × ℝ) := x.2 * (1 - shape A x * shape A x)

def op (l r z : ℝ) (p : Jet) :=
  strip (radial l r) (driftR l r) (halfDeriv l r) (rAxis r)
    (latitude z p) (block z p)
def Equation (l : ℝ) (A : Function2) : Prop :=
  ∀ r z : ℝ, 0 < r → r ≤ 1 → |z| ≤ 1 → op l r z (jet (shape A) (r,z)) = 0

theorem jet_diff (f : Function2) (p : ℝ × ℝ) :
    let J := jet f p
    jet (fun x => 1 - f x) p = ⟨1-J.y,-J.a,-J.b,-J.c,-J.d,-J.e⟩ := by
  delta jet dr dt
  simp only [fderiv_const_sub,neg_apply,fderiv_fun_neg,neg_add]

variable {A G : Function2} (h : Data A)
include h

theorem shape_smooth (r z : ℝ) (hr : 0 < r) :
    ContDiffAt ℝ ∞ (shape A) (r,z) := by
  have hf := h.smooth.contDiffAt (x := (r,r*z))
  exact (contDiffAt_fst.sqrt hr.ne').mul (hf.comp (f := fun p : ℝ × ℝ => (p.1,p.1*p.2)) (r,z) (contDiffAt_fst.prodMk
    (contDiffAt_fst.mul contDiffAt_snd)))

theorem T_smooth (r z : ℝ) (hr : 0 < r) : ContDiffAt ℝ ∞ (T A) (r,z) :=
  contDiffAt_snd.mul (shape_smooth h r z hr)

theorem jet_T (r z : ℝ) (hr : 0 < r) :
    jet (T A) (r,z) = latitude z (jet (shape A) (r,z)) := by
  delta T
  rw [jet_prod contDiffAt_snd (shape_smooth h r z hr),jet_snd]
  rfl

theorem jet_Q (r z : ℝ) (hr : 0 < r) :
    jet (Q A) (r,z) = block z (jet (shape A) (r,z)) := by
  have hs := shape_smooth h r z hr
  have hl : ContDiffAt ℝ ∞ (fun x => 1 - shape A x * shape A x) (r,z) :=
    contDiffAt_const.sub (hs.mul hs)
  delta Q
  rw [jet_prod contDiffAt_snd hl,jet_snd,jet_diff,jet_prod hs hs]
  rfl

theorem T_positive (r z : ℝ) (hr : 0 < r) : 0 < dt (T A) (r,z) := by
  have hs : HasDerivAt (fun s => T A (r,s)) (dt (T A) (r,z)) z :=
    ((T_smooth h r z hr).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt z
      ((hasDerivAt_const z r).prodMk (hasDerivAt_id' z))
  have hp : (fun s => T A (r,s)) = fun s => time A (r,r*s) / √r := by
    ext s
    simp only [T,shape,time]
    rw [eq_div_iff (Real.sqrt_pos.mpr hr).ne']
    linear_combination (s*A (r,r*s)) * Real.sq_sqrt hr.le
  rw [hp] at hs
  have hh := ((time_deriv h r (r*z)).comp z ((hasDerivAt_id' z).const_mul r)).div_const (√r)
  rw [hs.unique hh]
  exact div_pos (mul_pos (h.slope _) (by simpa)) (Real.sqrt_pos.mpr hr)

omit h in
theorem time_T (r z : ℝ) (hr : 0 < r) :
    √r * T A (r,z) = time A (r,r*z) := by
  simp only [T,shape,time]
  linear_combination (z*A (r,r*z)) * Real.sq_sqrt hr.le

variable (he : ∀ x, G (chart A x) = target A x) (hg : ContDiff ℝ ∞ G)

include he

omit h in
theorem normal_T (r z : ℝ) (hr : 0 < r) :
    normal G (r,T A (r,z)) = Q A (r,z) := by
  have hc : G (r,time A (r,r*z)) = (r*z)*(1-r*A (r,r*z)^2) := he (r,r*z)
  simp only [normal,time_T r z hr,hc,Q,shape]
  rw [div_eq_iff hr.ne']
  linear_combination (r*z*A (r,r*z)^2) * Real.sq_sqrt hr.le

include hg
theorem op_eq (l r z : ℝ) (hr : 0 < r) :
    op l r z (jet (shape A) (r,z)) = dt (T A) (r,z)^3 *
      compact l r (T A (r,z)) (jet (normal G) (r,T A (r,z))) := by
  have e : (fun p : ℝ × ℝ => normal G (p.1,T A p)) =ᶠ[𝓝 (r,z)] Q A := by
    filter_upwards [continuousAt_fst (p := (r,z)) (Ioi_mem_nhds hr)] with p hp
    exact normal_T he p.1 p.2 hp
  have hc := strip_for_graph (R := Prod.fst) (T := T A) (p := normal G)
    (z := (r,z)) (normal_smooth hg hr) contDiffAt_fst (T_smooth h r z hr)
    (radial l r) (driftR l r) (halfDeriv l r)
  have ha : dr Prod.fst (r,z) = 1 := by delta dr; simp [fderiv_fst]
  have hb : dt Prod.fst (r,z) = 0 := by delta dt; simp [fderiv_fst]
  rw [jet_congr e,jet_fst,jet_T h r z hr,jet_Q h r z hr,ha,hb,zero_mul,one_mul,sub_zero] at hc
  exact hc


theorem residual (l r z : ℝ) (hr : 0 < r) :
    r * op l r z (jet (shape A) (r,z)) =
    dt (T A) (r,z)^3 * value l (jet G (chart A (r,r*z))) r (time A (r,r*z))
      (G (chart A (r,r*z))) := by
  have e := normal_eq hg l (Real.sqrt_pos.mpr hr) (T A (r,z))
  rw [Real.sq_sqrt hr.le,time_T _ _ hr] at e
  rw [op_eq h he hg _ _ _ hr]
  change _ = _ * value _ (jet G (r,_)) _ _ (G (r,_))
  rw [e]
  ring

theorem solution_iff (l : ℝ) :
    Equation l A ↔
    ∀ r t, r ≤ 1 → |G (r,t)| ≤ r-t^2 → value l (jet G (r,t)) r t (G (r,t)) = 0 := by
  constructor
  · intro sol r t hr1 ht
    by_cases hr : 0 < r
    · obtain ⟨⟨s,q⟩,hh⟩ := chart_surjective h (r,t)
      change (s,time A (s,q)) = (r,t) at hh
      rcases Prod.mk.inj hh with ⟨rfl,rfl⟩
      have hq := (domain h he s q hr1).mp ht
      obtain ⟨z,rfl⟩ : ∃ z : ℝ, q = s*z := ⟨q/s,(mul_div_cancel₀ _ hr.ne').symm⟩
      have hz : |z| ≤ 1 := by
        rw [abs_mul,abs_of_pos hr] at hq
        exact le_of_mul_le_mul_left (by rwa [mul_one]) hr
      have e := residual h he hg l s z hr
      rw [sol s z hr hr1 hz,mul_zero] at e
      exact (mul_eq_zero.mp e.symm).resolve_left (pow_ne_zero _ (T_positive h s z hr).ne')
    · have hz := (abs_nonneg _).trans ht
      have h₀ : r = 0 := by nlinarith
      have h' : t = 0 := by nlinarith
      subst r t
      exact center hg (center_zero h he) l
  · intro sol r z hr hr1 hz
    have hq : |r*z| ≤ r := by
      rw [abs_mul,abs_of_pos hr]
      exact mul_le_of_le_one_right hr.le hz
    have ht := (domain h he r (r*z) hr1).mpr hq
    have e := residual h he hg l r z hr
    exact (mul_eq_zero.mp (e.trans (mul_eq_zero_of_right _
      (sol r (time A (r,r*z)) hr1 ht)))).resolve_left hr.ne'

omit he hg in
theorem produces {l : ℝ} (sol : Equation l A) :
    ∃ G : Function2, (ContDiff ℝ ∞ G ∧ ∀ r t : ℝ, G (r,-t) = -G (r,t)) ∧
      (0 < dt G (0,0) ∧ ∀ r t, 0 < r → r ≤ 1 → |G (r,t)| ≤ r-t^2 →
        0 < gram (dt G (r,t)) r t (G (r,t))) ∧
      (∀ r t, r ≤ 1 → |G (r,t)| ≤ r-t^2 →
        value l (jet G (r,t)) r t (G (r,t)) = 0) ∧
      (∀ x, G (chart A x) = target A x) := by
  obtain ⟨g,hg,he⟩ := exists_G h
  exact ⟨g,⟨hg,odd h he⟩,⟨positive_center h he hg,regular h he hg⟩,
    (solution_iff h he hg l).mp sol,he⟩

end Submission.Lib.CliffordTriangle.Triangle
