import Submission.Obl.Clifford__trialAmplitudeJets.TransferField

/-! # Matching the analytic fields on real inputs -/

open Set Metric Filter
open scoped ContDiff Topology ComplexOrder
open Submission.Lib.CliffordEllipse.Ellipse (Space Plane emb)
open Submission.Lib.CliffordHessianBoxes (Kc V)
open Submission.Lib.CliffordBernsteinFit (Data)
open Submission.Lib.CliffordJetTransport (band)
open Submission.Lib.CliffordTrialChart (X K Model K_pos X_smooth)
open Submission.Lib.CliffordTriangle.Triangle (time)
open Submission.Lib.CliffordFixed (U G)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__trialAmplitudeJets.Transfer

variable {p : Plane} {a : Plane → ℝ} {P : Space → ℂ}

theorem derivative_match (hp : p ∈ interior band)
    (hs : ContDiffAt ℂ ∞ P (emb p)) (ha : ContDiff ℝ ∞ a)
    (he : ∀ q ∈ interior band, P (emb q) = (a (X q) : ℂ)) (v : Plane) :
    fderiv ℂ P (emb p) (Y (emb p) (emb v)) = (fderiv ℝ a (X p) v : ℂ) := by
  have hx := ((X_smooth (interior_subset hp)).differentiableAt (by simp)).hasFDerivAt
  have h₁ := (((hs.differentiableAt (by simp)).hasFDerivAt.restrictScalars ℝ).comp p
    emb.hasFDerivAt)
  have h₂ := Complex.ofRealCLM.hasFDerivAt.comp p
    (((ha.differentiable (by simp)) (X p)).hasFDerivAt.comp p hx)
  have eq : (P ∘ emb) =ᶠ[𝓝 p] (Complex.ofRealCLM ∘ (a ∘ X)) := by
    filter_upwards [isOpen_interior.mem_nhds hp] with q hq
    exact he q hq
  have h := h₁.unique (h₂.congr_of_eventuallyEq eq)
  rw [Y_real]
  have hv := DFunLike.congr_fun h (Lift.Y p v)
  change fderiv ℂ P (emb p) (emb (Lift.Y p v)) =
    (fderiv ℝ a (X p) ((fderiv ℝ X p).comp (Lift.Y p) v) : ℂ) at hv
  rwa [Lift.Y_right (interior_subset hp),ContinuousLinearMap.id_apply] at hv

theorem Kc_real (s : ℝ) : Kc (s:ℂ) = (K s:ℂ) := by
  delta Kc V K
  push_cast
  rfl

theorem regular_center (hp : p ∈ band) : Regular (emb p).1 :=
  regular hp (mem_closedBall_self (by norm_num))

theorem derivative_eval (ha : ContDiff ℝ ∞ a) (x u v : Plane) :
    fderiv ℝ (fun q => fderiv ℝ a q v) x u = fderiv ℝ (fderiv ℝ a) x u v := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ a) := ha.fderiv_right (by simp)
  have h := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x
    (hd.differentiable (by simp) x).hasFDerivAt
  exact DFunLike.congr_fun h.fderiv u

theorem time_hessian (ha : ContDiff ℝ ∞ a) (x u v : Plane) :
    fderiv ℝ (fderiv ℝ (time a)) x u v =
      u.2 * fderiv ℝ a x v + v.2 * fderiv ℝ a x u +
      x.2 * fderiv ℝ (fderiv ℝ a) x u v := by
  have ht : ContDiff ℝ ∞ (time a) := contDiff_snd.mul ha
  have hd : ContDiff ℝ ∞ (fderiv ℝ a) := ha.fderiv_right (by simp)
  have e : (fun q => fderiv ℝ (time a) q v) =
      fun q => q.2 * fderiv ℝ a q v + a q * v.2 := by
    funext q
    have h := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.fun_mul
      (ha.differentiable (by simp) q).hasFDerivAt
    exact DFunLike.congr_fun h.fderiv v
  have hv := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x
    (hd.differentiable (by simp) x).hasFDerivAt
  have h := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.fun_mul hv).fun_add
    ((ha.differentiable (by simp) x).hasFDerivAt.mul_const v.2)
  rw [← derivative_eval ht,e]
  refine (DFunLike.congr_fun h.fderiv u).trans ?_
  change x.2 * fderiv ℝ (fderiv ℝ a) x u v + fderiv ℝ a x v * u.2 +
    v.2 * fderiv ℝ a x u = _
  ring

variable (d : Data P) (ha : Model U a)
include d ha

theorem B_real (hp : p ∈ band) : B P (emb p) = (a (X p) : ℂ) := by
  have hk : 0 ≤ (K p.1:ℂ) := Complex.nonneg_iff.mpr ⟨by simpa using (K_pos hp).le,rfl⟩
  change Complex.sqrt (Kc (p.1:ℂ)) * P (p.1,p.2) = _
  rw [Kc_real,Complex.sqrt_of_nonneg hk,Complex.ofReal_re,d.agree,ha.value p hp,
    Complex.ofReal_mul]
  rfl

theorem A₁_real (hp : p ∈ interior band) (v : Plane) :
    A₁ P (emb v) (emb p) = (fderiv ℝ a (X p) v : ℂ) := by
  have hx := regular_center (interior_subset hp)
  rw [A₁,← B_deriv d hx]
  exact derivative_match hp (smooth_B d hx) ha.amplitude.1
    (fun _ h => B_real d ha (interior_subset h)) v

theorem A₂_real (hp : p ∈ interior band) (u v : Plane) :
    A₂ P (emb u) (emb v) (emb p) = (fderiv ℝ (fderiv ℝ a) (X p) u v : ℂ) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ a) := ha.amplitude.1.fderiv_right (by simp)
  rw [← derivative_eval ha.amplitude.1]
  exact derivative_match hp (smooth_A₁ d (regular_center (interior_subset hp)) _)
    (hd.clm_apply contDiff_const) (fun _ h => A₁_real d ha h v) u

theorem T₂_real (hp : p ∈ interior band) (u v : Plane) :
    T₂ P (emb u) (emb v) (emb p) =
      (fderiv ℝ (fderiv ℝ (time a)) (X p) u v : ℂ) := by
  rw [T₂,A₁_real d ha hp,A₁_real d ha hp,A₂_real d ha hp,time_hessian ha.amplitude.1]
  push_cast
  have hk : Kc (emb p).1 = (K p.1:ℂ) := Kc_real _
  rw [hk,show (↑(X p).2 : ℂ) = ↑p.2 / (K p.1:ℂ) from Complex.ofReal_div _ _]
  rfl

end Submission.Obl.Clifford__trialAmplitudeJets.Transfer
