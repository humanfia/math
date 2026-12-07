-- Adapted from o003/x0014, cca28df, Submission/Obl/Disk__nontrivialFundamentalGroup/AngularPullback.lean.
import Submission.Lib.TetrahedronIntegral

/-!
# Pullbacks of the angular form

The normalized angular form depends only on the ray of the map into punctured
four-space. Equality of rays on a domain with unique derivatives suffices for
equality of tangential traces, including at endpoints of parameter intervals.
-/

namespace Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.AngularPullback

open Set NormedSpace
open Submission.Lib Submission.Lib.TetrahedronIntegral
open scoped ContDiff

noncomputable section

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem pull_comp {f : X → Y} {g : Y → Z} (η : ThreeForm Z) {x : X}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g (f x)) :
    pull f (pull g η) x = pull (g ∘ f) η x := by
  change (((η (g (f x))).compContinuousLinearMap (fderiv ℝ g (f x))).compContinuousLinearMap
    (fderiv ℝ f x)) = (η (g (f x))).compContinuousLinearMap (fderiv ℝ (g ∘ f) x)
  rw [fderiv_comp x hg hf]
  rfl

theorem contDiffAt_pull {f : X → Y} {η : ThreeForm Y} {x : X}
    (hf : ContDiffAt ℝ ∞ f x) (hη : ContDiffAt ℝ ∞ η (f x)) :
    ContDiffAt ℝ ∞ (pull f η) x := by
  have hpoly : ContDiffAt ℝ ∞ (ContinuousAlternatingMap.compContinuousLinearMapCLM :
      (X →L[ℝ] Y) → (Y [⋀^Fin 3]→L[ℝ] ℝ) →L[ℝ] (X [⋀^Fin 3]→L[ℝ] ℝ)) (fderiv ℝ f x) :=
    (ContinuousAlternatingMap.analyticAt_compContinuousLinearMapCLM _).contDiffAt
  exact (hpoly.comp x (hf.fderiv_right (by simp))).clm_apply (hη.comp x hf)

theorem smooth_normalize {y : E} (hy : y ≠ 0) : ContDiffAt ℝ ∞ NormedSpace.normalize y :=
  ((contDiffAt_norm ℝ hy).inv (norm_ne_zero_iff.mpr hy)).smul contDiffAt_id

theorem smoothAt_normalizedAngular {y : E} (hy : y ≠ 0) : ContDiffAt ℝ ∞ DiskAngular.normalizedAngular y :=
  (contDiffAt_const (c := (2 * Real.pi ^ 2)⁻¹)).smul (DiskAngular.smoothAt_angular hy)

theorem pull_angular_eq {f : X → E} {x : X} (hf : DifferentiableAt ℝ f x) (hn : f x ≠ 0) :
    pull f DiskAngular.normalizedAngular x =
      (DiskGraphForms.directionVolume (normalize (f x))).compContinuousLinearMap
        (fderiv ℝ (NormedSpace.normalize ∘ f) x) := by
  rw [fderiv_comp x ((smooth_normalize hn).differentiableAt (by simp)) hf]
  rfl

theorem extDeriv_pull_angular {f : X → E} {x : X} (hf : ContDiffAt ℝ ∞ f x) (hn : f x ≠ 0) :
    extDeriv (pull f DiskAngular.normalizedAngular) x = 0 := by
  have h := extDeriv_pullback ((smoothAt_normalizedAngular hn).differentiableAt (by simp)) hf (by simp)
  rw [DiskAngular.extDeriv_normalizedAngular hn] at h
  exact h.trans (by ext; rfl)

/-- Equality of normalized directions on a domain with unique derivatives
determines the full pulled-back form at points of the domain. -/
theorem pull_angular_eq_of_eqOn {f g : X → E} {x : X} {s : Set X}
    (hs : UniqueDiffWithinAt ℝ s x) (hx : x ∈ s)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (hf₀ : f x ≠ 0) (hg₀ : g x ≠ 0)
    (he : EqOn (NormedSpace.normalize ∘ f) (NormedSpace.normalize ∘ g) s) :
    pull f DiskAngular.normalizedAngular x = pull g DiskAngular.normalizedAngular x := by
  have hd₁ := ((smooth_normalize hf₀).differentiableAt (by simp)).comp x hf
  have hd₂ := ((smooth_normalize hg₀).differentiableAt (by simp)).comp x hg
  have hD : fderiv ℝ (NormedSpace.normalize ∘ f) x = fderiv ℝ (NormedSpace.normalize ∘ g) x := by
    rw [← hd₁.fderivWithin hs, ← hd₂.fderivWithin hs]
    exact fderivWithin_congr' he hx
  rw [pull_angular_eq hf hf₀, pull_angular_eq hg hg₀, hD]
  exact congrArg (fun v ↦ (DiskGraphForms.directionVolume v).compContinuousLinearMap
    (fderiv ℝ (NormedSpace.normalize ∘ g) x)) (he hx)

theorem pull_angular_neg {f : X → E} {x : X} (hn : f x ≠ 0) :
    pull (fun y ↦ -f y) DiskAngular.normalizedAngular x = pull f DiskAngular.normalizedAngular x := by
  ext v
  change (2 * Real.pi ^ 2)⁻¹ • DiskAngular.angular (-(f x))
    (fun i ↦ fderiv ℝ (fun y ↦ -f y) x (v i)) = _
  rw [fderiv_fun_neg]
  exact congrArg (fun y : ℝ ↦ (2 * Real.pi ^ 2)⁻¹ • y)
    (DiskAngular.angular_antipodal hn (fun i ↦ fderiv ℝ f x (v i)))

end

end Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.AngularPullback
