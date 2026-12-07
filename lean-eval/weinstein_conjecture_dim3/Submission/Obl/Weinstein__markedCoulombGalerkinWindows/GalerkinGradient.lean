-- Adapted from this LOT tree, o070/x0171 at 343d6cf, GalerkinGradient.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.GalerkinWindow
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.GalerkinActionFormula
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.WallDrivenAffine

/-! Gradients and their physical norms after an orthonormal coordinate change. -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric

open Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral

open MorseIndex HarmonicWall
open scoped ContDiff Gradient RealInnerProductSpace

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W] (e : V ≃ₗᵢ[ℝ] W)

theorem isometric_gradient_at {f : V → ℝ} {v d : V} (df : HasGradientAt f d v) :
    HasGradientAt (f ∘ e.symm) (e d) (e v) := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h := e.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt (x := e v)
  have atv : HasGradientAt f d (e.symm (e v)) := by rw [e.symm_apply_apply]; exact df
  have derivative := atv.hasFDerivAt.comp (e v) h
  apply derivative.congr_fderiv
  ext1 y
  change ⟪d,e.symm y⟫ = ⟪e d,y⟫
  exact (e.inner_map_map d (e.symm y)).symm.trans (congrArg (fun q => ⟪e d,q⟫) (e.apply_symm_apply y))

theorem isometric_gradient (f : V → ℝ) (hf : Differentiable ℝ f) (x : V) :
    ∇ (f ∘ e.symm) (e x) = e (∇ f x) := (isometric_gradient_at e (hf x).hasGradientAt).gradient

theorem isometric_morse_derivative [FiniteDimensional ℝ V] (f : V → ℝ) (hf : ContDiff ℝ ∞ f) (x : V) :
    ‖fderiv ℝ (∇ (f ∘ e.symm)) (e x)‖ ≤ ‖fderiv ℝ (∇ f) x‖ := by
  let j := e.toContinuousLinearEquiv.toContinuousLinearMap
  let i := e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let A := fderiv ℝ (∇ f) x
  have eqn : ∇ (f ∘ e.symm) = fun v => j (∇ f (i v)) := by
    funext v
    obtain ⟨y,rfl⟩ := e.surjective v
    rw [isometric_gradient e f (hf.differentiable (by simp))]
    change e (∇ f y) = e (∇ f (e.symm (e y)))
    rw [e.symm_apply_apply]
  have di : HasFDerivAt i i (e x) := i.hasFDerivAt
  have diff := ((smooth_gradient hf).differentiable (by simp) x).hasFDerivAt
  have native : HasFDerivAt (∇ f) A (i (e x)) := by
    rw [show i (e x) = x from e.symm_apply_apply x]
    exact diff
  have dc : HasFDerivAt (fun v => j (∇ f (i v))) (j.comp (A.comp i)) (e x) :=
    j.hasFDerivAt.comp _ (native.comp _ di)
  rw [eqn,dc.fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro w
  change ‖e (A (e.symm w))‖ ≤ ‖A‖ * ‖w‖
  rw [e.norm_map,← e.symm.norm_map w]
  exact A.le_opNorm _

theorem wall_slice_gradient {A R κ : ℝ} (p : Transition A R κ) (s : ℝ) {f h : V → ℝ}
    {x w u : V} (df : HasGradientAt f w x) (dh : HasGradientAt h u x) :
    HasGradientAt (fun d => f d + potential A (p.k (h d)) s)
      (w+((s+2)*deriv p.k (h x)) • u) x := by
  have dk := ((p.smooth.differentiable (by simp) (h x)).hasDerivAt).comp_hasFDerivAt x dh.hasFDerivAt
  have db := ((dk.const_mul (s+2)).const_add (A*(s-1)^2*(s+2)/3))
  rw [hasGradientAt_iff_hasFDerivAt]
  apply (df.hasFDerivAt.add db).congr_fderiv
  ext1 y
  change ⟪w,y⟫ + (s+2)*(deriv p.k (h x)*⟪u,y⟫) = ⟪w+((s+2)*deriv p.k (h x)) • u,y⟫
  rw [inner_add_left,real_inner_smul_left,mul_assoc]

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric
