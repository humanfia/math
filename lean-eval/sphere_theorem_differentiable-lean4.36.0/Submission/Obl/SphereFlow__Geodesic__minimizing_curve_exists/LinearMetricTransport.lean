import Mathlib

set_option backward.isDefEq.respectTransparency false

open Set
open scoped ContDiff

namespace Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
namespace LinearMetricTransport

attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

noncomputable def metricMap (e : E ≃L[ℝ] F) :
    (E →L[ℝ] E →L[ℝ] ℝ) ≃L[ℝ] (F →L[ℝ] F →L[ℝ] ℝ) :=
  e.arrowCongr (e.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ))

noncomputable def sprayMap (e : E ≃L[ℝ] F) :
    (E →L[ℝ] E →L[ℝ] E) ≃L[ℝ] (F →L[ℝ] F →L[ℝ] F) :=
  e.arrowCongr (e.arrowCongr e)

theorem metricMap_apply (e : E ≃L[ℝ] F) (B : E →L[ℝ] E →L[ℝ] ℝ) (v w : F) :
    metricMap e B v w = B (e.symm v) (e.symm w) := rfl

theorem sprayMap_apply (e : E ≃L[ℝ] F) (B : E →L[ℝ] E →L[ℝ] E) (v w : F) :
    sprayMap e B v w = e (B (e.symm v) (e.symm w)) := rfl

noncomputable def metric (e : E ≃L[ℝ] F) (g : E → E →L[ℝ] E →L[ℝ] ℝ)
    (z : F) : F →L[ℝ] F →L[ℝ] ℝ := metricMap e (g (e.symm z))

noncomputable def spray (e : E ≃L[ℝ] F) (Γ : E → E →L[ℝ] E →L[ℝ] E)
    (z : F) : F →L[ℝ] F →L[ℝ] F := sprayMap e (Γ (e.symm z))

theorem metric_apply (e : E ≃L[ℝ] F) (g : E → E →L[ℝ] E →L[ℝ] ℝ) (z v w : F) :
    metric e g z v w = g (e.symm z) (e.symm v) (e.symm w) := rfl

theorem spray_apply (e : E ≃L[ℝ] F) (Γ : E → E →L[ℝ] E →L[ℝ] E) (z v w : F) :
    spray e Γ z v w = e (Γ (e.symm z) (e.symm v) (e.symm w)) := rfl

theorem metric_smooth (e : E ≃L[ℝ] F) {g : E → E →L[ℝ] E →L[ℝ] ℝ}
    {U : Set E} (hg : ContDiffOn ℝ ∞ g U) :
    ContDiffOn ℝ ∞ (metric e g) (e.symm ⁻¹' U) := by
  have hmap : ContDiff ℝ ∞ (fun B : E →L[ℝ] E →L[ℝ] ℝ => metricMap e B) := by
    exact ContinuousLinearEquiv.contDiff (𝕜 := ℝ) (E := E →L[ℝ] E →L[ℝ] ℝ) (F := F →L[ℝ] F →L[ℝ] ℝ) (metricMap e)
  exact ContDiff.comp_contDiffOn (g := fun B => metricMap e B)
    (f := fun z => g (e.symm z)) hmap
    (hg.comp e.symm.contDiff.contDiffOn (fun _ hz => hz))

theorem spray_smooth (e : E ≃L[ℝ] F) {Γ : E → E →L[ℝ] E →L[ℝ] E}
    {U : Set E} (hΓ : ContDiffOn ℝ ∞ Γ U) :
    ContDiffOn ℝ ∞ (spray e Γ) (e.symm ⁻¹' U) := by
  have hmap : ContDiff ℝ ∞ (fun B : E →L[ℝ] E →L[ℝ] E => sprayMap e B) := by
    exact ContinuousLinearEquiv.contDiff (𝕜 := ℝ) (E := E →L[ℝ] E →L[ℝ] E) (F := F →L[ℝ] F →L[ℝ] F) (sprayMap e)
  exact ContDiff.comp_contDiffOn (g := fun B => sprayMap e B)
    (f := fun z => Γ (e.symm z)) hmap
    (hΓ.comp e.symm.contDiff.contDiffOn (fun _ hz => hz))

theorem metric_fderiv (e : E ≃L[ℝ] F) {g : E → E →L[ℝ] E →L[ℝ] ℝ}
    {z : F} (hg : DifferentiableAt ℝ g (e.symm z)) (a b c : F) :
    fderiv ℝ (metric e g) z a b c =
      fderiv ℝ g (e.symm z) (e.symm a) (e.symm b) (e.symm c) := by
  have hdg : HasFDerivAt (fun w => g (e.symm w))
      ((fderiv ℝ g (e.symm z)).comp e.symm.toContinuousLinearMap) z :=
    HasFDerivAt.comp z (g := g) (f := e.symm) hg.hasFDerivAt e.symm.toContinuousLinearMap.hasFDerivAt
  have hdB : HasFDerivAt (fun B : E →L[ℝ] E →L[ℝ] ℝ => metricMap e B)
      (metricMap e).toContinuousLinearMap (g (e.symm z)) := by
    exact ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := E →L[ℝ] E →L[ℝ] ℝ) (F := F →L[ℝ] F →L[ℝ] ℝ) (metricMap e).toContinuousLinearMap
  have hd : HasFDerivAt (fun w => metricMap e (g (e.symm w)))
      ((metricMap e).toContinuousLinearMap.comp
        ((fderiv ℝ g (e.symm z)).comp e.symm.toContinuousLinearMap)) z := by
    exact HasFDerivAt.comp (𝕜 := ℝ) (E := F) (F := E →L[ℝ] E →L[ℝ] ℝ) (G := F →L[ℝ] F →L[ℝ] ℝ) z (g := fun B => metricMap e B)
      (f := fun z => g (e.symm z))
      (g' := (metricMap e).toContinuousLinearMap)
      (f' := (fderiv ℝ g (e.symm z)).comp e.symm.toContinuousLinearMap)
      (by exact hdB) (by exact hdg)
  change HasFDerivAt (metric e g) _ z at hd
  rw [hd.fderiv]
  rfl

theorem compatible (e : E ≃L[ℝ] F) {g : E → E →L[ℝ] E →L[ℝ] ℝ}
    {Γ : E → E →L[ℝ] E →L[ℝ] E} {U : Set E} (hU : IsOpen U)
    (hg : ContDiffOn ℝ ∞ g U)
    (hcompat : ∀ z ∈ U, ∀ a b c,
      fderiv ℝ g z a b c = g z (Γ z a b) c + g z b (Γ z a c)) :
    ∀ z ∈ e.symm ⁻¹' U, ∀ a b c,
      fderiv ℝ (metric e g) z a b c =
        metric e g z (spray e Γ z a b) c + metric e g z b (spray e Γ z a c) := by
  intro z hz a b c
  rw [metric_fderiv e ((hg.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)),
    hcompat (e.symm z) hz]
  simp only [metric_apply, spray_apply, ContinuousLinearEquiv.symm_apply_apply]

end LinearMetricTransport
end Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
