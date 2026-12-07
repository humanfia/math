-- Adapted from this LOT tree, o064/x0160 at 1fe4f52, TaylorForm.lean.
-- Adapted from this LOT tree, o060/x0148 at 0be34a4, TaylorForm.lean.
import Mathlib

/-! A smooth integral quadratic form for the Taylor remainder. -/

noncomputable section

namespace Submission.Obl.Weinstein__stoppedBorelMorseFiltration.TaylorForm

open MeasureTheory Set
open scoped ContDiff Interval

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

abbrev Form (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] := V →L[ℝ] V →L[ℝ] ℝ

def averaged (f : V → ℝ) (y x : V) : Form V :=
  ∫ t in (0:ℝ)..1, (1-t) • fderiv ℝ (fderiv ℝ f) (y+t • x)

private theorem integrand_smooth (f : V → ℝ) (hf : ContDiff ℝ ∞ f) (y : V) :
    ContDiff ℝ ∞ (fun p : V × ℝ => (1-p.2) • fderiv ℝ (fderiv ℝ f) (y+p.2 • p.1)) := by
  let : IsBoundedSMul ℝ (Form V) := NormedSpace.toIsBoundedSMul (𝕜 := ℝ) (E := Form V)
  exact (contDiff_const.sub contDiff_snd).smul
    (((hf.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)).comp
      (contDiff_const.add (contDiff_snd.smul contDiff_fst)))

theorem smooth (f : V → ℝ) (hf : ContDiff ℝ ∞ f) (y : V) : ContDiff ℝ ∞ (averaged f y) :=
  (integrand_smooth f hf y).parametric_intervalIntegral

@[simp] theorem at_zero (f : V → ℝ) (y : V) :
    averaged f y 0 = (1/2:ℝ) • fderiv ℝ (fderiv ℝ f) y := by
  unfold averaged
  simp only [smul_zero,add_zero]
  rw [intervalIntegral.integral_smul_const (𝕜 := ℝ) (E := Form V) (fun t : ℝ => 1-t) (fderiv ℝ (fderiv ℝ f) y)]
  congr 1
  rw [intervalIntegral.integral_sub (f := fun _ : ℝ => (1:ℝ)) (g := fun t : ℝ => t) (continuous_const.intervalIntegrable ..)
    (continuous_id.intervalIntegrable ..)]
  norm_num [integral_id]

private def integralForm (f : V → ℝ) (y x : V) (t : ℝ) : Form V :=
  (1-t) • fderiv ℝ (fderiv ℝ f) (y+t • x)

private theorem continuous_integralForm (f : V → ℝ) (hf : ContDiff ℝ ∞ f) (y x : V) :
    Continuous (integralForm f y x) :=
  (integrand_smooth f hf y).continuous.comp (f := fun t : ℝ => (x,t))
    (continuous_const.prodMk continuous_id)

/-- Evaluation of the integral form on two independent tangent directions. -/
theorem averaged_apply (f : V → ℝ) (hf : ContDiff ℝ ∞ f) (y x v w : V) :
    averaged f y x v w = ∫ t in (0:ℝ)..1, (1-t)*fderiv ℝ (fderiv ℝ f) (y+t • x) v w := by
  have hK := continuous_integralForm f hf y x
  have hv : Continuous (fun t => integralForm f y x t v) := hK.clm_apply continuous_const
  change (∫ t in (0:ℝ)..1, integralForm f y x t) v w = _
  rw [ContinuousLinearMap.intervalIntegral_apply (𝕜 := ℝ) (E := V →L[ℝ] ℝ) (F := V) (hK.intervalIntegrable ..),
    ContinuousLinearMap.intervalIntegral_apply (𝕜 := ℝ) (E := ℝ) (F := V) (hv.intervalIntegrable ..)]
  rfl

/-- Pullback of the true Hessian along a continuous linear map. -/
theorem hessian_comp {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : W → ℝ) (hf : ContDiff ℝ ∞ f) (U : V →L[ℝ] W) (z v w : V) :
    fderiv ℝ (fderiv ℝ (fun a : V => f (U a))) z v w = fderiv ℝ (fderiv ℝ f) (U z) (U v) (U w) := by
  let pre := (ContinuousLinearMap.compL ℝ V W ℝ).flip U
  have h₀ : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have D : fderiv ℝ (fun a : V => f (U a)) = fun a => pre (fderiv ℝ f (U a)) := by
    funext a
    exact ((hf.differentiable h₀ (U a)).hasFDerivAt.comp a U.hasFDerivAt).fderiv
  rw [D]
  have hd := ((hf.fderiv_right (m := ∞) (by simp)).differentiable h₀ (U z)).hasFDerivAt
  exact congrArg (fun A : Form V => A v w) (pre.hasFDerivAt.comp z (hd.comp z U.hasFDerivAt)).fderiv

/-- An invariant potential has an invariant integral quadratic form at every fixed center. -/
theorem invariant (f : V → ℝ) (hf : ContDiff ℝ ∞ f) (U : V →L[ℝ] V)
    (hinv : ∀ z, f (U z) = f z) (y : V) (hy : U y = y) (x v w : V) :
    averaged f y (U x) (U v) (U w) = averaged f y x v w := by
  rw [averaged_apply f hf,averaged_apply f hf]
  apply intervalIntegral.integral_congr
  intro t _
  have hc := hessian_comp f hf U (y+t • x) v w
  rw [show (fun z => f (U z)) = f from funext hinv,map_add,map_smul,hy] at hc
  exact congrArg (fun a : ℝ => (1-t)*a) hc.symm

private def primitive (f : V → ℝ) (y x : V) (t : ℝ) :=
  f (y+t • x) + (1-t) * fderiv ℝ f (y+t • x) x

private theorem primitive_deriv (f : V → ℝ) (hf : ContDiff ℝ ∞ f) (y x : V) (t : ℝ) :
    HasDerivAt (primitive f y x) (integralForm f y x t x x) t := by
  have h₀ : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hp : HasDerivAt (fun s : ℝ => y+s • x) x t := by
    simpa using ((hasDerivAt_id t).smul_const x).const_add y
  have h₁ := (hf.differentiable h₀ (y+t • x)).hasFDerivAt.comp_hasDerivAt t hp
  have h₂ := ((hf.fderiv_right (m := ∞) (by simp)).differentiable h₀ (y+t • x)).hasFDerivAt.comp_hasDerivAt t hp
  have h₃ := h₂.clm_apply (hasDerivAt_const t x)
  have hd := h₁.add (((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)).mul h₃)
  convert hd using 1
  · rfl
  · change (1-t)*fderiv ℝ (fderiv ℝ f) (y+t • x) x x = _
    simp [sub_mul]

/-- Taylor's formula with a smooth bilinear form on the displacement space. -/
theorem expansion (f : V → ℝ) (hf : ContDiff ℝ ∞ f) (y x : V) :
    f (y+x) = f y + fderiv ℝ f y x + averaged f y x x x := by
  have hKx : Continuous (fun t => integralForm f y x t x) :=
    (continuous_integralForm f hf y x).clm_apply continuous_const
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1)
    (fun t _ => primitive_deriv f hf y x t) ((hKx.clm_apply continuous_const).intervalIntegrable ..)
  have he : averaged f y x x x = ∫ t in (0:ℝ)..1, integralForm f y x t x x :=
    averaged_apply f hf y x x x
  rw [he, hFTC]
  simp [primitive]

end Submission.Obl.Weinstein__stoppedBorelMorseFiltration.TaylorForm
