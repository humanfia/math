-- Adapted from this LOT tree, o058/x0146 at fb4a70a, LocalObservation.lean.
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.SpectralSeries
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! # Local spatial observations and time localization of the weak cylinder equation -/

noncomputable section

namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.LocalObservation

open Submission.Obl.Weinstein__hessianSpectralWindows
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert
open SpectralShell SpectralSeries UniformSpace Filter Set Function Metric
open scoped Topology RealInnerProductSpace ContDiff

variable {V Y : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] {A : V →ₗ[ℝ] V}
  (b : DiscreteSpectral.Resolution A) (F : Completion V ≃ₗᵢ[ℝ] Y)

omit [InnerProductSpace ℝ Y] in
private theorem bound {u : ℝ → Y} (hu : Continuous u) (hc : HasCompactSupport u) :
    ∃ C, ∀ t, ‖u t‖ ≤ C := by
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn hu.continuousOn
  refine ⟨max 0 C,fun t => ?_⟩
  by_cases ht : t ∈ tsupport u
  · exact (hC t ht).trans (le_max_right ..)
  · rw [image_eq_zero_of_notMem_tsupport ht,norm_zero]
    exact le_max_left ..

/-- Multiplication by a smooth time cutoff preserves the coordinate equation with
the product-rule correction, producing globally bounded fields and forcing. -/
theorem localize (u f : C(ℝ,Y)) (eqn : Equation b F u f) (R : ℝ) (hR : 0 ≤ R) :
    ∃ (v g : ℝ → Y) (D B : ℝ), Equation b F v g ∧ (∀ t, ‖v t‖ ≤ D) ∧
      (∀ t, ‖g t‖ ≤ B) ∧ ∀ t, |t| ≤ R → v t = u t := by
  let χ : ContDiffBump (0:ℝ) := ⟨R+1,R+2,by linarith,by linarith⟩
  have smooth : ContDiff ℝ ∞ (fun t => χ t) := χ.contDiff
  have cd : Continuous (deriv (fun t => χ t)) := (contDiff_infty_iff_deriv.mp smooth).2.continuous
  let v (t : ℝ) := χ t • u t
  let g (t : ℝ) := χ t • f t - deriv (fun s => χ s) t • u t
  have cv : Continuous v := smooth.continuous.smul u.continuous
  have cg : Continuous g := (smooth.continuous.smul f.continuous).sub (cd.smul u.continuous)
  have hv : HasCompactSupport v := χ.hasCompactSupport.smul_right
  have hg : HasCompactSupport g := (χ.hasCompactSupport.smul_right (f' := (f:ℝ → Y))).sub
    ((χ.hasCompactSupport.deriv).smul_right (f' := (u:ℝ → Y)))
  obtain ⟨D,hD⟩ := bound cv hv
  obtain ⟨B,hB⟩ := bound cg hg
  refine ⟨v,g,D,B,?_,hD,hB,?_⟩
  · intro i t
    have dχ := ((smooth.differentiable (by simp)) t).hasDerivAt
    have H := dχ.mul (eqn i t)
    simp only [v,g,real_inner_smul_right,inner_sub_right]
    convert H using 1
    ring
  · intro t ht
    have hball : t ∈ closedBall 0 χ.rIn := by
      rw [mem_closedBall,Real.dist_eq,sub_zero]
      change |t| ≤ R+1
      linarith
    simp [v,χ.one_of_mem_closedBall hball]

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

/-- On every compact interval the physical weak solution has a bounded eighth-Hölder
spatial realization in the interpolated norm, obtained by genuine graph windows. -/
theorem on_slab (L : GraphHilbert.Space A →L[ℝ] W) {C : ℝ} (hC : 0 ≤ C)
    (interp : ∀ x, ‖L x‖^4 ≤ C*‖GraphHilbert.inclusion A x‖*‖x‖^3)
    (u f : C(ℝ,Y)) (eqn : Equation b F u f) (R : ℝ) (hR : 0 ≤ R) :
    ∃ (v : ℝ → W) (H : ℝ), 0 ≤ H ∧ (∀ s, ‖v s‖ ≤ H) ∧
      (∀ s t, ‖v t-v s‖ ≤ H*|t-s|^(1/8:ℝ)) ∧
      ∀ t, |t| ≤ R → Tendsto (fun n => L (sectionOn b F (window b n) (u t))) atTop (𝓝 (v t)) := by
  obtain ⟨w,g,D,B,ode,hD,hB,hw⟩ := localize b F u f eqn R hR
  obtain ⟨v,H,hH,hv,hd,lim⟩ := observation b F L hC interp w g ode hB hD
  exact ⟨v,H,hH,hv,hd,fun t ht => hw t ht ▸ lim t⟩

end Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.LocalObservation
