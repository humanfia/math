-- Adapted from o046/x0230, commit db86b9a, Submission/Obl/Piccirillo__braidRibbonSurface/Quadratic.lean.
import Submission.Lib.RibbonSurface

namespace Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion

open Submission.Lib.RibbonSurface Set Function
open scoped ContDiff Topology

abbrev Hessian := Plane →L[ℝ] Plane →L[ℝ] ℝ

/-- The second-order integral remainder along a ray, as a bilinear form.
At the origin it is half the Hessian. -/
noncomputable def quadraticPart (h : Plane → ℝ) (a x : Plane) : Hessian :=
  ∫ t : ℝ in 0..1, (1-t) • fderiv ℝ (fderiv ℝ h) (a + t • x)

theorem quadraticPart_smooth {h : Plane → ℝ} (hs : ContDiff ℝ ∞ h) (a : Plane) :
    ContDiff ℝ ∞ (quadraticPart h a) := by
  have hh : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ h)) :=
    (hs.fderiv_right (m := ∞) (by simp)).fderiv_right (by simp)
  apply ContDiff.parametric_intervalIntegral (f := fun z : Plane × ℝ =>
    (1-z.2) • fderiv ℝ (fderiv ℝ h) (a + z.2 • z.1))
  have smul : IsBoundedSMul ℝ Hessian := NormedSpace.toIsBoundedSMul (𝕜 := ℝ) (E := Hessian)
  exact (contDiff_const.sub contDiff_snd).smul (hh.comp (by fun_prop))

theorem quadraticPart_zero (h : Plane → ℝ) (a : Plane) :
    quadraticPart h a 0 = (1/2 : ℝ) • fderiv ℝ (fderiv ℝ h) a := by
  simp only [quadraticPart, smul_zero, add_zero]
  refine (intervalIntegral.integral_smul_const (fun t : ℝ => 1-t) (fderiv ℝ (fderiv ℝ h) a)).trans ?_
  congr 1
  rw [intervalIntegral.integral_sub (f := fun _ => (1:ℝ)) (g := fun x => x) (continuous_const.intervalIntegrable ..) (continuous_id.intervalIntegrable ..)]
  norm_num [integral_id]

set_option maxHeartbeats 800000 in
theorem quadraticPart_eval {h : Plane → ℝ} (hs : ContDiff ℝ ∞ h) (a x : Plane) :
    h (a+x) - h a - fderiv ℝ h a x = quadraticPart h a x x x := by
  let line (t : ℝ) := a + t • x
  let grad (t : ℝ) := fderiv ℝ h (line t) x
  let ker (t : ℝ) := (1-t) • fderiv ℝ (fderiv ℝ h) (line t)
  have hd : ContDiff ℝ ∞ (fderiv ℝ h) := hs.fderiv_right (by simp)
  have hH : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ h)) := hd.fderiv_right (by simp)
  have kc : Continuous ker := (continuous_const.sub continuous_id).smul (hH.continuous.comp (by dsimp [line]; fun_prop))
  have line' (t : ℝ) : HasDerivAt line x t := by
    simpa [line] using ((hasDerivAt_id t).smul_const x).const_add a
  have val' (t : ℝ) : HasDerivAt (fun t => h (line t)) (grad t) t :=
    ((hs.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt t (line' t))
  have grad' (t : ℝ) : HasDerivAt grad (fderiv ℝ (fderiv ℝ h) (line t) x x) t := by
    have der := ((hd.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt t (line' t))
    exact (ContinuousLinearMap.apply ℝ ℝ x).hasFDerivAt.comp_hasDerivAt t der
  have der (t : ℝ) : HasDerivAt (fun t => h (line t) + (1-t) * grad t) (ker t x x) t := by
    apply ((val' t).add (((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)).mul (grad' t))).congr_deriv
    let b := fderiv ℝ (fderiv ℝ h) (line t) x x
    change grad t + ((0-1) * grad t + (1-t) * b) = (1-t) * b
    ring
  have eq₁ : (∫ t in (0:ℝ)..1, ker t) x = ∫ t in (0:ℝ)..1, ker t x :=
    ContinuousLinearMap.intervalIntegral_apply (kc.intervalIntegrable ..) x
  have eq₂ : (∫ t in (0:ℝ)..1, ker t x) x = ∫ t in (0:ℝ)..1, ker t x x :=
    ContinuousLinearMap.intervalIntegral_apply (φ := fun t => ker t x)
      ((kc.clm_apply continuous_const).intervalIntegrable ..) x
  have eq₃ := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun t _ => der t) (((kc.clm_apply continuous_const).clm_apply continuous_const).intervalIntegrable ..)
  refine Eq.trans ?_ ((congrArg (fun L : Plane →L[ℝ] ℝ => L x) eq₁).trans (eq₂.trans eq₃)).symm
  simp [line,grad]
  ring

end Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion
