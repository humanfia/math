import Submission.Obl.Clifford__stripDrivenStep.Projection

/-! The prescribed forcing as a lower order coefficient of the sphere equation. -/
open Set Filter CliffordGaussianReturn
open scoped Topology ContDiff
open Submission.Lib.CliffordRound Submission.Lib.CliffordProfile
open Submission.Lib.CliffordSupport.Quadratic
open Submission.Lib.CliffordStripDrive (Solves)
open Submission.Lib.CliffordAngular.Angular (coordinates)
open Submission.Obl.Clifford__roundOperator (Model Geo vec)
open Submission.Lib.CliffordRotations (smooth_scale)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__stripDrivenStep

variable {k : ℕ} {A f V : Shape} {P : Pt k} {a t e : ℝ} {u : Fn k}

def forceOp (M : Model k) (f : Shape) (t : ℝ) : Operator k where
  A := M.op.A
  B z := M.op.B z - (t+z.1) * f (coordinates (partX (M.point z))) *
    cube (M.slope (M.point z) z.2.2.1 z.2.2.2)

theorem force_sm {M : Model k} (h : M.Chart e) (hf : ContDiff ℝ ∞ f) (hp : P ∈ shell k) :
    ∀ᶠ z in 𝓝 ((0,P,0,0) : Args k), ContDiffAt ℝ ∞ (forceOp M f t).B z := by
  let w : Args k := (0,P,0,0)
  let v (z : Args k) := M.slope (M.point z) z.2.2.1 z.2.2.2
  have hs : ∀ᶠ z in 𝓝 w, ContDiffAt ℝ ∞ M.point z := by
    have ht : ContDiff ℝ ∞ (fun z : Args k => (z.2.1,z.2.2.1)) := by fun_prop
    filter_upwards [(ht.continuous.tendsto w).eventually (h.sm P hp)] with z hz
    exact hz.comp z ht.contDiffAt
  have hv : ∀ᶠ z in 𝓝 w, ContDiffAt ℝ ∞ v z := by
    filter_upwards [hs,hs.self_of_nhds.continuousAt.eventually (h.good₀ hp)] with z hz h₁
    exact h₁.1.sm_slope hz contDiffAt_snd.snd.fst contDiffAt_snd.snd.snd
  have hd : ContDiff ℝ ∞ (fun x : W k => dot x x) := by unfold dot; fun_prop
  have hn : dot (v w) (v w) ≠ 0 := by
    have h₀ : v w = grad M.F (M.sectionMap P) := by
      change M.slope (M.sectionMap P) 0 0 = _
      simp [Model.slope]
    rw [ne_eq,dot_eq_zero,h₀]
    exact h.nonzero hp
  have hq : ContDiff ℝ ∞ (fun x : W k => coordinates (partX x)) := by
    unfold coordinates Submission.Lib.CliffordAngular.Mode.radius partX dot
    fun_prop
  filter_upwards [h.coeffs hp,hs,hv,
    (hd.contDiffAt.comp w hv.self_of_nhds).continuousAt.eventually (eventually_ne_nhds hn)]
    with z hz h₁ h₂ h₃
  exact hz.2.sub (((contDiffAt_const.add contDiffAt_fst).mul
    (hf.contDiffAt.comp z (hq.contDiffAt.comp z h₁))).mul
    (((hd.contDiffAt.comp z h₂).sqrt h₃).pow 3))

theorem force_eval {M : Model k} (h : M.Chart e) (hz : ∀ y, M.D y = 0) (hp : P ∈ shell k)
    (hu : Smooth u) (hc : |u P| < 1) (r : ℝ) :
    applyOp (forceOp M f t) r u P =
    curvature (M.field u) (M.γ (P,u P)) -
      (t+r)*f (coordinates (partX (M.γ (P,u P)))) * cube (grad (M.field u) (M.γ (P,u P))) := by
  rw [Model.grad_field (h.good _ hp _ hc) hu,h.proj _ hp _ hc]
  have he := h.eval hp hu hc r
  rw [hz,mul_zero,sub_zero] at he
  rw [← he]
  simp only [applyOp,forceOp,Model.point,add_sub_assoc]

namespace Tube
variable (C : Tube A)

def op (k : ℕ) (e : ℝ) (f : Shape) (t : ℝ) := forceOp (C.model k e) f t

theorem eval (h : Center A) (he : Width C e) (hk : 2 ≤ k) (hp : P ∈ shell k)
    (hu : Smooth u) (hr : Reads u V) (hc : |(a • u) P| < 1) (r : ℝ) :
    applyOp (C.op k e f t) r (a • u) P =
    law k f (t+r) (C.level (e*a) V) (sect A P (-e*((a • u) P))) := by
  have h₁ := C.field_eq h he hk hp (he.bound hc) hr a
  have h₂ : grad ((C.model k e).field (a • u)) (sect A P (-e*((a • u) P))) =
      grad (lifted k (C.level (e*a) V)) (sect A P (-e*((a • u) P))) :=
    congrArg vec (h₁.fderiv_eq (𝕜 := ℝ))
  rw [op,force_eval (C.chart h he hk) (fun _ => rfl) hp (smooth_scale _ hu) hc,law]
  erw [Geo.curvature_congr h₁,h₂]
  rfl

theorem zero (h : Center A) (he : Width C e) (hk : 2 ≤ k) (hp : P ∈ shell k)
    (hs : Solves k f t A) : applyOp (C.op k e f t) 0 0 P = 0 := by
  have hu : Smooth (0 : Fn k) := fun _ _ => contDiffAt_const
  have hr : Reads (0 : Fn k) 0 := fun _ _ => by simp [T]
  have h₀ := C.eval (t := t) (f := f) (a := 0) h he hk hp hu hr (by simp) 0
  have hz : C.level 0 0 = C.height := by ext; simp [level]
  simp only [zero_smul,Pi.zero_apply,mul_zero,hz,add_zero] at h₀
  have hb := center_bend h (coord_mem hp)
  have hx := sect_frame hb
  rw [frame_zero] at hx
  have h₁ : ∀ᶠ s in 𝓝 (coord P), C.height (data A s) = 0 :=
    (C.near_center (coord_mem hp)).mono fun _ h => congrArg (fun z => z.2.2) h
  have hd : normalSlope C.height (coord P) (A (coord P)) = 1 := C.height_deriv h (coord_mem hp)
  rw [h₀,law_eq hk _ h.amp.1 (h.slope (coord_mem hp)) (coord_mem hp) C.height_sm h₁
    (hd.symm ▸ zero_lt_one) (sect_orbit hk hp hb) hx,hs _ (coord_mem hp),mul_zero]

end Tube
end Submission.Obl.Clifford__stripDrivenStep
