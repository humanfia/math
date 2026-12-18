import Submission.Lib.CliffordTransport
import Submission.Obl.Clifford__angularPerturbation.Transfer
import Submission.Obl.Clifford__angularPerturbation.Representation

/-! # The prescribed equation for ambient defining functions -/
open CliffordGaussianReturn Submission.Lib.CliffordProfile Submission.Lib.CliffordReturn
open Submission.Lib.CliffordGraph Submission.Lib.CliffordJets
open Submission.Lib.CliffordPolynomial (embed lift)
open Submission.Lib.CliffordJacobi
open Submission.Lib.CliffordStationary (gx_smooth dir_mul_zero)
open Submission.Lib.CliffordImplicit (Block Triple)
open Submission.Lib.CliffordAngularProfile
open Submission.Obl.Clifford__angularPerturbation
open Filter Set
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__prescribedLocalStep

def force (f : Scalar) (U : Profile) (p : Point) :=
  f (coord p) / rad p * (√(Q U p))^3

def Forced (f : Scalar) (t : ℝ) (U : Profile) :=
  ∀ p : Point, 0 ≤ p.2 → p ≠ 0 → U p = 0 → equation 0 U p = t * force f U p

variable {H M U V : Profile} {f g G A : Scalar} {t e : ℝ} {p : Point} {B : Block}

theorem forced_mul (hh : ContDiffAt ℝ ∞ H p) (hu : ContDiffAt ℝ ∞ U p)
    (hm : ContDiffAt ℝ ∞ M p) (hs : 0 ≤ p.2) (hn : p ≠ 0) (hz : H p = 0)
    (hp : 0 < M p) (he : ∀ y : Point, 0 ≤ y.2 → y ≠ 0 → U y = (M * H) y)
    (hw : Forced f t U) : equation 0 H p = t * force f H p := by
  have hzero : U p = 0 := by rw [he p hs hn,Pi.mul_apply,hz,mul_zero]
  have h₁ : ContDiffAt ℝ ∞ (M*H) p := hm.mul hh
  have h₂ : gx U p = gx (M*H) p := by
    apply at_closed_face (gx_smooth hu).continuousAt (gx_smooth h₁).continuousAt hs
    intro y hy
    have hh' : U =ᶠ[𝓝 y] M*H := by
      filter_upwards [continuousAt_snd.eventually (lt_mem_nhds hy)] with z hz
      exact he _ hz.le (point_ne hz)
    delta gx
    rw [hh'.fderiv_eq]
  have h₃ : gx (M*H) p = M p • gx H p :=
    funext fun i => dir_mul_zero hm hh hz (space i)
  have hq : Q U p = M p ^ 2 * Q H p := by
    delta Q
    rw [h₂,h₃,dot_left,dot_right,pow_two,mul_assoc]
  have h := hw p hs hn hzero
  rw [Transfer.equation_closed 0 hu h₁ hs (fun y hy => he _ hy.le (point_ne hy)),
    Transfer.equation_mul 0 hm hh hz] at h
  delta force at h ⊢
  rw [hq,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hp.le] at h
  apply mul_left_cancel₀ (pow_ne_zero 3 hp.ne')
  rw [h]
  ring

theorem transfer (hg : ContDiff ℝ ∞ G) (ha : ContDiff ℝ ∞ A) (hv : Variation V)
    (hb : ContDiff ℝ ∞ B) (he : ∀ x : X, dot x x ≤ 1 → V (embed x) = B (dot x x,x 4,L x))
    (hs : ∀ p, |e| * ‖iteratedFDeriv ℝ 1 B p‖ < 1)
    (hi : ∀ r y, A (r,y) = G (r,y) - e * B (r,y,A (r,y)))
    (hw : Forced f t (profile (change G) + e • V)) :
    Prescribed f t (change A) := by
  intro z hz
  let x := (chart (change A) z).1
  let m := -Transfer.mult A B e
  have hemb : embed x = chart (change A) z := by
    have hr : dot x x = z.1 + z.2^2 := by rw [dot_q,(chart_q hz).1]; rfl
    exact Prod.ext rfl (congrArg (fun r : ℝ => 1-r) hr)
  have hm : ContDiffAt ℝ ∞ m (chart (change A) z) := by
    rw [← hemb]
    exact (Transfer.mult_smooth ha hb e x).neg
  have hmpos : 0 < m (chart (change A) z) := by
    rw [← hemb]
    let w : Triple := (dot x x,x 4,L x)
    have hq : L x = A (dot x x,x 4) := by
      have hr : dot x x = z.1 + z.2^2 := by rw [dot_q,(chart_q hz).1]; rfl
      rw [hr,(chart_q hz).2]
      delta change
      rw [neg_neg]
      rfl
    have hs' := hs w
    rw [norm_iteratedFDeriv_one] at hs'
    have hd : |e * Transfer.dq B w| < 1 := by
      rw [abs_mul]
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) hs'
      have hn : ‖((0,0,1):Triple)‖ = 1 := by norm_num [Prod.norm_def]
      simpa only [hn,mul_one,Real.norm_eq_abs,Transfer.dq] using (fderiv ℝ B w).le_opNorm (0,0,1)
    have hav : Transfer.average A B w = Transfer.dq B w := by
      simp [Transfer.average,w,hq,intervalIntegral.integral_const]
    change 0 < -Transfer.factor A B e (Transfer.args (normalize (embed x)))
    rw [normalize_embed]
    change 0 < - -(1 + e * Transfer.average A B w)
    rw [hav]
    linarith [(abs_lt.mp hd).1]
  have heq (y : Point) (hy : 0 ≤ y.2) (hne : y ≠ 0) :
      (profile (change G) + e • V) y = (m * profile (change A)) y := by
    rw [Transfer.factor_profile hv hb he hi y hy hne,Pi.mul_apply,Pi.mul_apply,
      profile_eq _ hy hne,change_angular]
    exact (neg_mul_neg _ _).symm
  have hn := chart_ne hz
  have hu : ContDiffAt ℝ ∞ (profile (change G) + e • V) (chart (change A) z) :=
    (profile_smooth hn (smooth_change hg)).add
      ((regular_near hv.1 hn).self_of_nhds.const_smul e)
  have h := forced_mul (profile_smooth hn (smooth_change ha)) hu hm (chart_nonneg hz)
    hn (chart_zero hz) hmpos heq hw
  delta defect
  rw [force] at h
  rw [residual_eq (smooth_change ha) hz,chart_coord hz,norm_rad (chart_nonneg hz) (chart_mass hz),
    div_one] at h
  rw [h]
  ring

end Submission.Obl.Clifford__prescribedLocalStep
