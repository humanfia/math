import Submission.Lib.CliffordTriangle.Equation

/-! # The Gaussian angular problem from a single function on a fixed strip

Adapted from: here:o015

Hold T fixed when displacing Q. At either axis the perturbed surface
need not have its endpoint at the old parameter value. We therefore
use the angular equation at the original parameters, with no extra
Dirichlet condition at z = ±1.
-/
open Filter Set CliffordGaussianReturn
open scoped ContDiff Topology
open Submission.Lib.CliffordAngular.Angular
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordTriangle.Triangle
open Cylinder

def back (A U : Function2) (p : ℝ × ℝ) := U (chart A (p.1,p.1*p.2))
def shifted (A S : Function2) (a : ℝ) (p : ℝ × ℝ) :=
  Q A p + a * (S p / p.1)

def fixedOp (l : ℝ) (A S : Function2) (r z a : ℝ) :=
  strip (radial l r) (driftR l r) (halfDeriv l r) (rAxis r)
    (jet (T A) (r,z)) (jet (shifted A S a) (r,z))

def LinearTest (l : ℝ) (A : Function2) : Prop :=
  ∀ S : Function2, ContDiff ℝ ∞ S → (∀ r z, S (r,-z) = -S (r,z)) →
    (∀ z, S (0,z) = 0) →
    (∀ r z, 0 < r → r ≤ 1 → |z| ≤ 1 → deriv (fixedOp l A S r z) 0 = 0) →
    ∀ r z, 0 < r → r ≤ 1 → |z| ≤ 1 → S (r,z) = 0

variable {A G U : Function2} (h : Data A)
    (he : ∀ x, G (chart A x) = target A x) (hg : ContDiff ℝ ∞ G)

include h in
theorem back_smooth (hu : ContDiff ℝ ∞ U) : ContDiff ℝ ∞ (back A U) :=
  hu.comp ((chart_smooth h).comp (contDiff_fst.prodMk (contDiff_fst.mul contDiff_snd)))

include h in
theorem back_odd (hu : ∀ r t, U (r,-t) = -U (r,t)) (r z : ℝ) :
    back A U (r,-z) = -back A U (r,z) := by
  simp only [back,chart,time,mul_neg,h.even,neg_mul,hu]

include he in
theorem shifted_back (a r z : ℝ) (hr : 0 < r) :
    normal (G + a • U) (r,T A (r,z)) = shifted A (back A U) a (r,z) := by
  have hm := normal_T he r z hr
  simp only [normal,time_T r z hr] at hm ⊢
  simp only [shifted,back,chart,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_div,
    mul_div_assoc,hm]

include h he hg

theorem fixed_eq (l : ℝ) (hu : ContDiff ℝ ∞ U) (r z a : ℝ) (hr : 0 < r) :
    r * fixedOp l A (back A U) r z a = dt (T A) (r,z)^3 *
      value l (jet (G+a • U) (chart A (r,r*z))) r (time A (r,r*z))
        ((G+a • U) (chart A (r,r*z))) := by
  have hs : ContDiff ℝ ∞ (G+a • U) := hg.add (contDiff_const.smul hu)
  have e : (fun p : ℝ × ℝ => normal (G+a • U) (p.1,T A p)) =ᶠ[𝓝 (r,z)]
      shifted A (back A U) a := by
    filter_upwards [continuousAt_fst (p := (r,z)) (Ioi_mem_nhds hr)] with p hp
    exact shifted_back he a p.1 p.2 hp
  have hc := strip_for_graph (R := Prod.fst) (T := T A) (p := normal (G+a • U))
    (z := (r,z)) (normal_smooth hs hr) contDiffAt_fst (T_smooth h r z hr)
    (radial l r) (driftR l r) (halfDeriv l r)
  have ha : dr Prod.fst (r,z) = 1 := by delta dr; simp [fderiv_fst]
  have hb : dt Prod.fst (r,z) = 0 := by delta dt; simp [fderiv_fst]
  rw [jet_congr e,jet_fst,ha,hb,zero_mul,one_mul,sub_zero] at hc
  have hf := normal_eq hs l (Real.sqrt_pos.mpr hr) (T A (r,z))
  rw [Real.sq_sqrt hr.le,time_T _ _ hr] at hf
  change fixedOp l A (back A U) r z a =
    dt (T A) (r,z)^3 * compact l r (T A (r,z)) (jet (normal (G+a • U)) (r,T A (r,z))) at hc
  rw [hc,mul_left_comm]
  exact congrArg (dt (T A) (r,z)^3 * ·) hf.symm

theorem kernel {l : ℝ} (hl : LinearTest l A) (hu : ContDiff ℝ ∞ U)
    (ho : ∀ r t, U (r,-t) = -U (r,t))
    (hz : ∀ r t, r ≤ 1 → |G (r,t)| ≤ r-t^2 →
      deriv (fun a : ℝ => value l (jet (G+a • U) (r,t)) r t ((G+a • U) (r,t))) 0 = 0)
    (r t : ℝ) (hr1 : r ≤ 1) (ht : |G (r,t)| ≤ r-t^2) : U (r,t) = 0 := by
  have h₀ : U (0,0) = 0 := by
    have h1 := ho 0 0
    rw [neg_zero] at h1
    linarith
  have hs : ∀ z, back A U (0,z) = 0 := by simp [back,chart,time,h₀]
  have ht' (s z : ℝ) (hsa : 0 < s) (hsb : s ≤ 1) (hz' : |z| ≤ 1) :
      deriv (fixedOp l A (back A U) s z) 0 = 0 := by
    have hq : |s*z| ≤ s := by
      rw [abs_mul,abs_of_pos hsa]
      exact mul_le_of_le_one_right hsa.le hz'
    have hy := hz s (time A (s,s*z)) hsb ((domain h he s (s*z) hsb).mpr hq)
    have e := congrArg (fun f : ℝ → ℝ => deriv f 0)
      (funext fun a => fixed_eq h he hg l hu s z a hsa)
    rw [deriv_const_mul_field,deriv_const_mul_field] at e
    exact (mul_eq_zero.mp (e.trans (mul_eq_zero_of_right _ hy))).resolve_left hsa.ne'
  have hu' := hl _ (back_smooth h hu) (back_odd h ho) hs ht'
  by_cases hr : 0 < r
  · obtain ⟨⟨s,q⟩,hh⟩ := chart_surjective h (r,t)
    change (s,time A (s,q)) = (r,t) at hh
    rcases Prod.mk.inj hh with ⟨rfl,rfl⟩
    have hq := (domain h he s q hr1).mp ht
    obtain ⟨z,rfl⟩ : ∃ z : ℝ, q = s*z := ⟨q/s,(mul_div_cancel₀ _ hr.ne').symm⟩
    rw [abs_mul,abs_of_pos hr] at hq
    exact hu' s z hr hr1 (le_of_mul_le_mul_left (by rwa [mul_one]) hr)
  · have he' := (abs_nonneg _).trans ht
    have e : r = 0 := by nlinarith
    have d : t = 0 := by nlinarith
    subst r t
    exact h₀


omit he hg in
theorem gaussian (sol : Equation 0 A) (hl : LinearTest 0 A) :
    ∃ G : Function2, ((ContDiff ℝ ∞ G ∧ ∀ r t : ℝ, G (r,-t) = -G (r,t)) ∧
      (0 < dt G (0,0) ∧ ∀ r t, 0 < r → r ≤ 1 → |G (r,t)| ≤ r-t^2 →
        0 < gram (dt G (r,t)) r t (G (r,t))) ∧
      (∀ r t, r ≤ 1 → |G (r,t)| ≤ r-t^2 →
        value 0 (jet G (r,t)) r t (G (r,t)) = 0)) ∧
      (∀ U : Function2, (ContDiff ℝ ∞ U ∧ ∀ r t, U (r,-t) = -U (r,t)) →
        (∀ r t, r ≤ 1 → |G (r,t)| ≤ r-t^2 →
          deriv (fun a : ℝ => value 0 (jet (G+a • U) (r,t)) r t ((G+a • U) (r,t))) 0 = 0) →
        ∀ r t, r ≤ 1 → |G (r,t)| ≤ r-t^2 → U (r,t) = 0) := by
  obtain ⟨F,hf,hc,hz,he⟩ := produces h sol
  exact ⟨F,⟨hf,hc,hz⟩,fun _ hu => kernel h he hf.1 hl hu.1 hu.2⟩

end Submission.Lib.CliffordTriangle.Triangle
