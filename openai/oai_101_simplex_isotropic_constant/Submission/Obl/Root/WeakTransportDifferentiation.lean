import Submission.Obl.Root.LocalLipschitzWeakGradient
import Submission.Obl.Root.WeakHessianSymmetry

open Set MeasureTheory ProbabilityTheory
open scoped NNReal ContDiff

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.Root.GaussianH1Duality

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "γ" => stdGaussian E

lemma hasWeakGradient_congr_ae {f g : E → ℝ} {D G : Fin m → E → ℝ}
    (hf : HasWeakGradient f D) (hfg : f =ᵐ[γ] g) (hDG : ∀ r, D r =ᵐ[γ] G r) :
    HasWeakGradient g G := by
  intro r z hz hzc
  calc
    (∫ x, G r x*z x ∂γ) = ∫ x, D r x*z x ∂γ := by
      apply integral_congr_ae
      filter_upwards [hDG r] with x hx
      rw [hx]
    _ = _ := hf r z hz hzc
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hfg] with x hx
      rw [hx]

/-- The right side of the logarithmic Gaussian transport equation has the
expected weak derivative even when the transport is merely Lipschitz. -/
theorem weak_gradient_transport_potential {F : E → E} {K : NNReal}
    (hF : LipschitzWith K F) {V : E → ℝ} (hV : ContDiff ℝ 1 V)
    {J : E → E →L[ℝ] E} (hJ : ∀ᵐ x ∂γ, HasFDerivAt F (J x) x) (C : ℝ) :
    HasWeakGradient (fun x => V (F x)-‖x‖^2/2-C)
      (fun r x => fderiv ℝ V (F x) (J x (PiLp.single 2 r (1 : ℝ)))-x r) := by
  have hquad : ContDiff ℝ 1 (fun x : E => ‖x‖^2/2+C) :=
    ((contDiff_norm_sq ℝ).div_const 2).add contDiff_const
  have hloc : LocallyLipschitz (fun x => V (F x)-‖x‖^2/2-C) := by
    convert! (hV.locallyLipschitz.comp hF.locallyLipschitz).sub hquad.locallyLipschitz using 1
    funext x
    simp only [Function.comp_apply]
    ring
  apply hasWeakGradient_congr_ae (hasWeakGradient_of_locallyLipschitz hloc)
    Filter.EventuallyEq.rfl
  intro r
  filter_upwards [hJ] with x hx
  have hq : HasFDerivAt (fun y : E => ‖y‖^2/2) (innerSL ℝ x) x := by
    convert! ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.mul_const (1/2 : ℝ)) using 1
    · funext y
      ring
    · ext v
      simp [smul_apply,innerSL_apply_apply,smul_eq_mul]
  have he := (((hV.differentiable one_ne_zero (F x)).hasFDerivAt.comp x hx).sub hq).sub_const C
  change HasFDerivAt (fun y => V (F y)-‖y‖^2/2-C) _ x at he
  rw [he.fderiv]
  change fderiv ℝ V (F x) (J x (PiLp.single 2 r (1 : ℝ)))-
    inner ℝ x (PiLp.single 2 r (1 : ℝ)) = _
  simp only [EuclideanSpace.inner_single_right,starRingEnd_apply,star_trivial]
  ring

/-- Differentiating the logarithmic law once identifies the weak log determinant
chain with the score of the target density. -/
theorem first_logdet_identity {F : E → E} {K : NNReal} (hF : LipschitzWith K F)
    {V : E → ℝ} (hV : ContDiff ℝ 1 V) {J : E → E →L[ℝ] E}
    (hJ : ∀ᵐ x ∂γ, HasFDerivAt F (J x) x)
    {l : E → ℝ} {P : Fin m → E → ℝ} (hw : HasWeakGradient l P)
    (hP : ∀ r, MemLp (P r) 2 γ)
    (hQ : ∀ r, MemLp
      (fun x => fderiv ℝ V (F x) (J x (PiLp.single 2 r (1 : ℝ)))-x r) 2 γ)
    {C : ℝ} (hlaw : l =ᵐ[γ] (fun x => V (F x)-‖x‖^2/2-C)) (r : Fin m) :
    P r =ᵐ[γ] (fun x => fderiv ℝ V (F x) (J x (PiLp.single 2 r (1 : ℝ)))-x r) :=
  weak_gradient_unique hlaw hw (weak_gradient_transport_potential hF hV hJ C) hP hQ r

end Submission.Obl.Root.GaussianH1Duality
