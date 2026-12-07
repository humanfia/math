-- Adapted from this LOT tree, o070/x0171 at deb4397, WallCritical.lean.
-- Adapted from this LOT tree, o063/1f97b20 at 1f97b20, WallCritical.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.WallHessian

/-! Low stationary points of the action with the auxiliary scalar wall. -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.HarmonicWall

open Set Filter StabilizedIndex
open Submission.Lib.FiniteMorseApproximation
open scoped Topology ContDiff

variable {b c : ℕ} {A R η : ℝ}

/-- Put the confining term in the base action, where it contributes no
parameter derivative to any continuation ramp. -/
def stabilized (p : Transition A R η) (f h : State b c → ℝ) (x : State (b+1) c) : ℝ :=
  f (split b c x).2 + potential A (p.k (h (split b c x).2)) (split b c x).1

theorem stabilized_smooth (p : Transition A R η) {f h : State b c → ℝ}
    (hf : ContDiff ℝ ∞ f) (hh : ContDiff ℝ ∞ h) : ContDiff ℝ ∞ (stabilized p f h) := by
  have hk := p.smooth
  have he := (split b c).contDiff (n := ∞)
  unfold stabilized potential
  fun_prop

theorem critical_scalar (p : Transition A R η) {f h : State b c → ℝ}
    (hf : ContDiff ℝ ∞ f) (hh : ContDiff ℝ ∞ h) (x : State (b+1) c)
    (hc : critical (stabilized p f h) x) :
    velocity A (p.k (h (split b c x).2)) (split b c x).1 = 0 := by
  let e := split b c
  let path (s : ℝ) := e.symm (s,(e x).2)
  have base : path (e x).1 = x := e.symm_apply_apply x
  have ds : HasDerivAt path (e.symm (1,0)) (e x).1 :=
    e.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _
      ((hasDerivAt_id (e x).1).prodMk (hasDerivAt_const _ (e x).2))
  have d := ((stabilized_smooth p hf hh).differentiable (by simp) (path (e x).1)).hasFDerivAt
  change fderiv ℝ (stabilized p f h) x = 0 at hc
  rw [base,hc] at d
  have dc := (base ▸ d : HasFDerivAt (stabilized p f h) 0 (path (e x).1)).comp_hasDerivAt _ ds
  have eqn : stabilized p f h ∘ path = fun s => f (e x).2 + potential A (p.k (h (e x).2)) s := by
    funext s
    change f (e (e.symm (s,(e x).2))).2 + potential A (p.k (h (e (e.symm (s,(e x).2))).2))
      (e (e.symm (s,(e x).2))).1 = _
    rw [e.apply_symm_apply]
  rw [eqn] at dc
  have dz := dc.unique ((derivative A (p.k (h (e x).2)) (e x).1).const_add (f (e x).2))
  simpa using dz

theorem critical_inner (p : Transition A R η) {f h : State b c → ℝ}
    (hf : ContDiff ℝ ∞ f) (hh : Continuous h) (x : State (b+1) c)
    (hin : h (split b c x).2 < R) (hs : (split b c x).1 = 1) :
    critical (stabilized p f h) x ↔ critical f (split b c x).2 := by
  let e := split b c
  let P := (ContinuousLinearMap.snd ℝ ℝ (State b c)).comp e.toContinuousLinearMap
  let S := (ContinuousLinearMap.fst ℝ ℝ (State b c)).comp e.toContinuousLinearMap
  have nb : ∀ᶠ y in 𝓝 x, h (P y) < R := (hh.comp P.continuous).continuousAt (Iio_mem_nhds hin)
  have eqn : stabilized p f h =ᶠ[𝓝 x] fun y => f (P y) + potential A 0 (S y) := by
    filter_upwards [nb] with y hy
    change f (P y) + potential A (p.k (h (P y))) (S y) = _
    rw [p.inner_eq _ hy.le]
  have d0 : HasDerivAt (potential A 0) 0 (S x) := by
    have h₁ : S x = 1 := hs
    simpa [h₁,velocity] using derivative A 0 (S x)
  have d := (((hf.differentiable (by simp) (P x)).hasFDerivAt).comp x P.hasFDerivAt).add
    (d0.comp_hasFDerivAt x S.hasFDerivAt)
  have dd : fderiv ℝ (stabilized p f h) x = (fderiv ℝ f (P x)).comp P := by
    rw [eqn.fderiv_eq]
    have eq := d.fderiv
    change fderiv ℝ (fun y => f (P y) + potential A 0 (S y)) x =
      (fderiv ℝ f (P x)).comp P + (0 : ℝ) • S at eq
    simpa only [zero_smul,add_zero] using eq
  unfold critical
  rw [dd]
  constructor
  · intro h₀
    apply ContinuousLinearMap.ext
    intro v
    have H := DFunLike.congr_fun h₀ (e.symm (0,v))
    change fderiv ℝ f (P x) (e (e.symm (0,v))).2 = 0 at H
    change fderiv ℝ f (P x) v = 0
    simpa using H
  · intro h₀
    change fderiv ℝ f (P x) = 0 at h₀
    rw [h₀,ContinuousLinearMap.zero_comp]

/-- Every low critical point of the full action projects to a critical
point of the penalized physical action with the same value and index. -/
theorem classify {μ₀ μ D B : ℝ} (p : Transition A R η) (hA : 0 < A) (hμ₀ : 0 < μ₀) (hμ : μ₀ ≤ μ)
    {f h : State b c → ℝ} (hf : ContDiff ℝ ∞ f) (hh : ContDiff ℝ ∞ h)
    (x : State (b+1) c) (hheight : 0 ≤ h (split b c x).2) (hs : -2 ≤ (split b c x).1)
    (hfloor : -D ≤ f (split b c x).2) (hR : B+D < μ₀*R) (hhigh : B+D < 4*A/3)
    (hc : critical (stabilized p (fun y => f y + μ*h y) h) x)
    (hlow : stabilized p (fun y => f y + μ*h y) h x ≤ B) :
    let y := (split b c x).2
    let physical := fun z => f z + μ*h z
    let F := stabilized p physical h
    h y < R ∧ (split b c x).1 = 1 ∧ F x = physical y ∧ critical physical y ∧
      index F x = index physical y ∧ (regularOrbit physical y → regularOrbit F x) := by
  dsimp only
  have smooth := hf.add (contDiff_const.mul hh) (g := fun z => μ*h z)
  have ds := critical_scalar p smooth hh x hc
  obtain ⟨hin,h₁,hzero,_⟩ := low_critical hA hμ₀ hμ hheight (p.range _).1
    (fun hb => p.inner_eq _ hb.le) hs hfloor hR hhigh ds hlow
  refine ⟨hin,h₁,?_,(critical_inner p smooth hh.continuous x hin h₁).mp hc,
    inner_index_regular p hA _ h smooth hh.continuous x hin h₁⟩
  simp [stabilized,hzero]

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.HarmonicWall
