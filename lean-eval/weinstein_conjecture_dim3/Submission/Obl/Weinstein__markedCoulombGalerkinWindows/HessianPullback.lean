-- Adapted from this LOT tree, o070/x0171 at deb4397, HessianPullback.lean.
-- Adapted from this LOT tree, o063/1f97b20 at 1f97b20, HessianPullback.lean.
import Mathlib

/-! The Hessian radical in smooth quotient coordinates at a critical orbit. -/

noncomputable section

namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows
namespace HessianPullback

open Function Filter
open scoped Topology ContDiff

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A submersion detects critical points of a function pulled back from
the quotient. At such a point the second derivative pulls back as a bilinear
form, with no second derivative term from the submersion. -/
theorem at_critical {u : E → X} {f : X → ℝ} {F : E → ℝ} {x : E}
    (hu : ContDiffAt ℝ ∞ u x) (hf : ContDiffAt ℝ ∞ f (u x))
    (heq : F =ᶠ[𝓝 x] f ∘ u) (hs : Surjective (fderiv ℝ u x))
    (hc : fderiv ℝ F x = 0) :
    fderiv ℝ f (u x) = 0 ∧ ∀ v, fderiv ℝ (fderiv ℝ F) x v =
      (fderiv ℝ (fderiv ℝ f) (u x) (fderiv ℝ u x v)).comp (fderiv ℝ u x) := by
  rw [heq.fderiv_eq, fderiv_comp x (hf.differentiableAt (by simp))
    (hu.differentiableAt (by simp))] at hc
  have h0 : fderiv ℝ f (u x) = 0 := by
    ext y
    obtain ⟨v,rfl⟩ := hs y
    exact congrArg (fun l : E →L[ℝ] ℝ => l v) hc
  refine ⟨h0, ?_⟩
  have hu' := (hu.of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)
  have hf' := hu.continuousAt
    ((hf.of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp))
  have hD : fderiv ℝ F =ᶠ[𝓝 x] fun y => (fderiv ℝ f (u y)).comp (fderiv ℝ u y) := by
    filter_upwards [heq.fderiv (𝕜 := ℝ), hu', hf'] with y hy hyu hyf
    change ContDiffAt ℝ 2 f (u y) at hyf
    exact hy.trans (fderiv_comp _ (hyf.differentiableAt (by simp)) (hyu.differentiableAt (by simp)))
  have hfD := (hf.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have huD := (hu.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have du := hu.differentiableAt (by simp)
  rw [hD.fderiv_eq, fderiv_clm_comp (c := fun y => fderiv ℝ f (u y)) (hfD.comp x du) huD, h0]
  intro v
  simp [fderiv_fun_comp x hfD du, ContinuousLinearMap.compL_apply]

/-- If the quotient Hessian has trivial radical, the pullback radical is
exactly the vertical tangent space. -/
theorem kernel {u : E → X} {f : X → ℝ} {F : E → ℝ} {x : E}
    (hu : ContDiffAt ℝ ∞ u x) (hf : ContDiffAt ℝ ∞ f (u x))
    (heq : F =ᶠ[𝓝 x] f ∘ u) (hs : Surjective (fderiv ℝ u x))
    (hc : fderiv ℝ F x = 0) (h : Injective (fderiv ℝ (fderiv ℝ f) (u x))) (v : E) :
    fderiv ℝ (fderiv ℝ F) x v = 0 ↔ fderiv ℝ u x v = 0 := by
  rw [(at_critical hu hf heq hs hc).2]
  constructor
  · intro hz
    apply h
    rw [map_zero]
    ext y
    obtain ⟨w,rfl⟩ := hs y
    exact congrArg (fun l : E →L[ℝ] ℝ => l w) hz
  · intro hz
    simp [hz]

end HessianPullback
end Submission.Obl.Weinstein__markedCoulombGalerkinWindows
