import Submission.Obl.Clifford__prescribedRoundOperator.RoundScale

/-! # The lifted spatial gradient and the prescribed source -/
open CliffordGaussianReturn hiding disk
open Filter Set
open scoped ContDiff Topology
open Submission.Lib.CliffordProfile Submission.Lib.CliffordReturn
open Submission.Lib.CliffordGauge (InBall unitSection Point tube)
open Submission.Lib.CliffordRound Submission.Lib.CliffordSobolev
open Submission.Lib.CliffordStationary (Symm flip flip_apply)
open Submission.Lib.CliffordGraph (Scalar SmoothOdd coord rad rad_pos rad_smooth coord_smooth)
open Submission.Lib.CliffordJacobi (regular_near)
open Submission.Lib.CliffordPrescribedPath (residual OnPath Detected Allowed)
open Submission.Obl.Clifford__roundOperator
open Submission.Obl.Clifford__interiorJetBounds
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__prescribedRoundOperator.Round

variable {H V B : Profile} {δ e t a b r s : ℝ} {J : Y → X} {k N : ℕ}

variable {f : Scalar} {p p' : Pt k} {x : W k} {u : Fn k} {y : Y} {θ : ℝ}

def charge (f : Scalar) (q : Point) (v : X) :=
  f (coord q) / rad q * (Real.sqrt (dot v v))^3

def extra (M : Model k) (f : Scalar) (z : Args k) :=
  charge f (orbit (scale k) (M.point z)) (partX (M.slope (M.point z) z.2.2.1 z.2.2.2))

def source (f : Scalar) (F : W k → ℝ) (x : W k) :=
  charge f (orbit (scale k) x) (partX (grad F x))

theorem fibre_gradient (C : Geo H δ J k e) (hv : InBall H δ V) (hy : y ∈ disk)
    (hs : |s| < 2*e) : gx (H+e • V) (C.atHeight y s) ≠ 0 := by
  let c (r : ℝ) := C.atHeight y r
  have hc : DifferentiableAt ℝ c s :=
    ((C.ht_sm hy hs).self_of_nhds.comp (f := fun r => (y,r)) s
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  have h₂ : (deriv c s).2 = 0 :=
    ((ContinuousLinearMap.snd ℝ X ℝ).hasFDerivAt.comp_hasDerivAt s hc.hasDerivAt).unique
      (hasDerivAt_const s (base J y).2)
  have hq := (regular_near (var_add (varH C.hh) hv.1 e).1 (C.ne hy hs)).self_of_nhds
  have he : (H+e • V) ∘ c =ᶠ[𝓝 s] fun r => r + e * V (base J y) := by
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds hs)] with r hr
    exact congrArg₂ (· + ·) (C.val hy hr) (congrArg (e * ·) (C.trace hy hr hv))
  have hder : fderiv ℝ (H+e • V) (c s) (deriv c s) = 1 :=
    ((hq.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (f := c) s
      hc.hasDerivAt).unique (((hasDerivAt_id' s).add_const _).congr_of_eventuallyEq he)
  intro h
  have h' : gx (H+e • V) (c s) = 0 := h
  rw [show deriv c s = ((deriv c s).1,(0:ℝ)) from Prod.ext rfl h₂, fderiv_dot, h'] at hder
  simp [dot] at hder

theorem power_smooth {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {w : A}
    (hf : SmoothOdd f) {q : A → Point} {v : A → X}
    (hq : ContDiffAt ℝ ∞ q w) (hv : ContDiffAt ℝ ∞ v w) (hn : q w ≠ 0) (hx : v w ≠ 0) :
    ContDiffAt ℝ ∞ (fun z => charge f (q z) (v z)) w := by
  have hs := (hf.1.contDiffAt.comp _ ((coord_smooth hn).comp w hq)).div
    ((rad_smooth hn).comp w hq) (rad_pos hn).ne'
  have hd : ContDiffAt ℝ ∞ (fun z => dot (v z) (v z)) w :=
    ContDiffAt.sum fun i _ => (contDiffAt_pi.mp hv i).mul (contDiffAt_pi.mp hv i)
  exact hs.mul ((hd.sqrt (mt (dot_eq_zero _).mp hx)).pow 3)

theorem extra_value {M : Model k} (h : M.Chart e) (hp : p ∈ shell k) (hu : Smooth u)
    (hs : |u p| < 1) (r : ℝ) :
    extra M f (r,p,u p,fun i => rot i u p) = source f (M.field u) (M.γ (p,u p)) := by
  rw [source, Model.grad_field (h.good _ hp _ hs) hu, h.proj _ hp _ hs]
  rfl


def forcedOp (M : Model k) (f : Scalar) (t s θ : ℝ) : Operator k where
  A := M.op.A
  B z := M.op.B (-z.1,z.2) - (t-(θ+z.1)*s) * extra M f z

theorem evaluate {M : Model k} (h : M.Chart e) (hp : p ∈ shell k) (hu : Smooth u)
    (hs : |u p| < 1) (r : ℝ) :
    applyOp (forcedOp M f t s θ) r u p =
      applyOp M.op (-r) u p - (t-(θ+r)*s) * source f (M.field u) (M.γ (p,u p)) := by
  rw [← extra_value h hp hu hs r]
  simp only [applyOp,forcedOp,← add_sub_assoc]
  rfl

theorem source_cone {U F} (hU : Variation U) (hx : orbit (scale k) x ≠ 0)
    (heq : F =ᶠ[𝓝 x] coneFn k U) :
    source f F x = Submission.Lib.CliffordPrescribedPath.force f U (orbit (scale k) x) := by
  have h : grad F x = grad (U ∘ orbit (scale k)) x := by
    unfold grad
    rw [heq.fderiv_eq]
    rfl
  rw [source,h,grad_x ((regular_near hU.1 hx).self_of_nhds.differentiableAt (by simp))]
  rfl

theorem transfer (C : Geo H δ J k e) (hv : InBall H δ V) (hp : p ∈ shell k)
    (hu : Smooth u) (hc : |u p| < 1) {U : Profile} (hU : Variation U)
    (htr : ∀ x : W k, C.Valid x → U (orbit (scale k) x) =
      (H + e • V) (orbit (scale k) x) + e * (C.coords x).2.2 * u (C.project x)) (r : ℝ) :
    applyOp (forcedOp (C.model V (1-θ)) f t s θ) r u p =
      residual f t H (scale k) ((θ+r)*s) (1-(θ+r)) U
        (C.atHeight (foot p) (heightV J e V (foot p) (u p))) := by
  let v := heightV J e V (foot p) (u p)
  have hn := C.near_lift (s := v) hp (C.bound (foot_disk hp) hv hc)
  have hx : (C.model V (1-θ)).field u =ᶠ[𝓝 (liftAt C p v)] coneFn k U :=
    hn.mono fun x h => (htr x h).symm
  rw [evaluate (C.chart hv _) hp hu hc,C.transfer hv hp hu hc hU htr]
  have hsrc := source_cone (f := f) hU hn.self_of_nhds.2.2.2.2 hx
  rw [C.orbit_lift hp] at hsrc
  rw [C.sq,show 1-θ + -r = 1-(θ+r) by ring]
  exact congrArg (fun x => Submission.Lib.CliffordGauge.residual H (scale k) (1-(θ+r))
    U (C.atHeight (foot p) v) - (t-(θ+r)*s)*x) hsrc

theorem smooth_extra (C : Geo H δ J k e) (hf : SmoothOdd f) (hv : InBall H δ V)
    (hp : p ∈ shell k) (b : ℝ) :
    ∀ᶠ z in 𝓝 ((0,p,0,0) : Args k), ContDiffAt ℝ ∞ (extra (C.model V b) f) z := by
  let M := C.model V b
  let z₀ : Args k := (0,p,0,0)
  let q (z : Args k) := orbit (scale k) (M.point z)
  let v (z : Args k) := partX (M.slope (M.point z) z.2.2.1 z.2.2.2)
  have hm := C.chart hv b
  have hn : ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ ∞ M.point z := by
    let g (z : Args k) := (z.2.1,z.2.2.1)
    have hg : ContDiff ℝ ∞ g := by unfold g; fun_prop
    filter_upwards [(hg.continuous.tendsto z₀).eventually (hm.sm p hp)] with z hz
    exact hz.comp z hg.contDiffAt
  have hq : ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ ∞ q z :=
    hn.mono fun z hz => (orbit_smooth k _).contDiffAt.comp z hz
  have hv' : ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ ∞ v z := by
    have hg : M.Good (M.point z₀) := hm.good₀ hp
    filter_upwards [hn,hn.self_of_nhds.continuousAt.eventually hg] with z hz hg'
    have hg'' := hg'.1.sm_slope hz contDiffAt_snd.snd.fst contDiffAt_snd.snd.snd
    exact (px k).contDiff.contDiffAt.comp z hg''
  let h := heightV J e V (foot p) 0
  have hsmall : |h| < 2*e := C.bound (foot_disk hp) hv (by simp)
  have h0 : q z₀ = C.atHeight (foot p) h := C.orbit_lift hp h
  have nq : q z₀ ≠ 0 := h0.trans_ne (C.ne (foot_disk hp) hsmall)
  have nv : v z₀ ≠ 0 := by
    have hs : M.slope (M.point z₀) 0 0 = grad M.F (M.point z₀) := by simp [Model.slope]
    have hG : v z₀ = gx (H+e • V) (q z₀) := by
      change partX (M.slope (M.point z₀) 0 0) = _
      rw [hs]
      exact grad_x ((regular_near (var_add (varH C.hh) hv.1 e).1 nq).self_of_nhds.differentiableAt
        (by simp))
    rw [hG,h0]
    exact fibre_gradient C hv (foot_disk hp) hsmall
  filter_upwards [hq,hv',hq.self_of_nhds.continuousAt.eventually_ne nq,
    hv'.self_of_nhds.continuousAt.eventually_ne nv] with z h₁ h₂ h₃ h₄
  exact power_smooth hf h₁ h₂ h₃ h₄

end Submission.Obl.Clifford__prescribedRoundOperator.Round
