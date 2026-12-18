import Submission.Lib.CliffordGraph
import Submission.Lib.CliffordImplicit

/-! # A smooth factor relating a perturbed defining function to its graph -/
open CliffordGaussianReturn Submission.Lib.CliffordProfile
open Submission.Lib.CliffordAngular.Angular
open Submission.Lib.CliffordImplicit (Block Triple)
open Set Filter
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__angularPerturbation.Transfer

def dq (B : Block) (p : Triple) : ℝ := fderiv ℝ B p (0,0,1)
def average (A : Function2) (B : Block) (p : Triple) : ℝ :=
  ∫ θ : ℝ in 0..1, dq B (p.1,p.2.1,A (p.1,p.2.1) + θ * (p.2.2 - A (p.1,p.2.1)))

def factor (A : Function2) (B : Block) (e : ℝ) (p : Triple) : ℝ :=
  -(1 + e * average A B p)

variable {A G : ℝ × ℝ → ℝ} {B : Triple → ℝ} {e : ℝ}

theorem dq_smooth (hb : ContDiff ℝ ∞ B) : ContDiff ℝ ∞ (dq B) :=
  (hb.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem factor_smooth (ha : ContDiff ℝ ∞ A) (hb : ContDiff ℝ ∞ B) (e : ℝ) :
    ContDiff ℝ ∞ (factor A B e) := by
  let g := fun z : Triple × ℝ =>
    (z.1.1,z.1.2.1,A (z.1.1,z.1.2.1) + z.2 * (z.1.2.2 - A (z.1.1,z.1.2.1)))
  have h : ContDiff ℝ ∞ g := by unfold g; fun_prop
  have ht : ContDiff ℝ ∞ (average A B) :=
    ((dq_smooth hb).comp h).parametric_intervalIntegral
  exact (contDiff_const.add (contDiff_const.mul ht)).neg

theorem average_mul (hb : ContDiff ℝ ∞ B) (A : Function2) (r t q : ℝ) :
    (q - A (r,t)) * average A B (r,t,q) = B (r,t,q) - B (r,t,A (r,t)) := by
  let a := A (r,t)
  let f := fun θ : ℝ => (r,t,a + θ * (q - a))
  have hf : Continuous f := by unfold f; fun_prop
  have hd (θ : ℝ) : HasDerivAt (B ∘ f) ((q-a) * dq B (f θ)) θ := by
    have hh : HasDerivAt f ((q-a) • ((0,0,1) : Triple)) θ := by
      simp only [Prod.smul_mk,mul_zero,smul_eq_mul,mul_one]
      apply (hasDerivAt_const θ r).prodMk
      apply (hasDerivAt_const θ t).prodMk
      simpa using (((hasDerivAt_id' θ).mul_const (q-a)).const_add a)
    have h := (hb.differentiable (by simp) (f θ)).hasFDerivAt.comp_hasDerivAt θ hh
    rw [map_smul,smul_eq_mul] at h
    exact h
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun θ _ => hd θ) ((continuous_const.mul ((dq_smooth hb).continuous.comp hf)).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at hi
  have h₁ : f 1 = (r,t,q) := by simp [f]
  have h₀ : f 0 = (r,t,A (r,t)) := by simp [f,a]
  rw [Function.comp_apply,Function.comp_apply,h₁,h₀] at hi
  exact hi

theorem factor_mul (hb : ContDiff ℝ ∞ B)
    (hi : ∀ r t, A (r,t) = G (r,t) - e * B (r,t,A (r,t))) (r t q : ℝ) :
    factor A B e (r,t,q) * (A (r,t) - q) = q - G (r,t) + e * B (r,t,q) := by
  delta factor
  linear_combination e * average_mul hb A r t q - hi r t

theorem factor_ne (hsmall : ∀ p, |e| * ‖iteratedFDeriv ℝ 1 B p‖ < 1)
    (A : Function2) (r t : ℝ) : factor A B e (r,t,A (r,t)) ≠ 0 := by
  let p : Triple := (r,t,A (r,t))
  have hd : |e * dq B p| < 1 := by
    have hh := hsmall p
    rw [norm_iteratedFDeriv_one] at hh
    rw [abs_mul]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (abs_nonneg e)) hh
    have he : ‖((0,0,1) : Triple)‖ = 1 := by norm_num [Prod.norm_def]
    simpa only [he,mul_one,Real.norm_eq_abs,dq] using (fderiv ℝ B p).le_opNorm (0,0,1)
  have h : average A B p = dq B p := by simp [average,p,intervalIntegral.integral_const]
  change -(1 + e * average A B p) ≠ 0
  rw [h]
  linarith [(abs_lt.mp hd).1]

end Submission.Obl.Clifford__angularPerturbation.Transfer
