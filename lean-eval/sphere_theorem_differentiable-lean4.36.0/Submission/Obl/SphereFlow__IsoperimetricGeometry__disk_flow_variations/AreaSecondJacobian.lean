import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.SecondDerivatives
import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.PlaneDeterminant
import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.QuadraticJets

open Filter
open scoped Topology ContDiff

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations

theorem hasDerivAt_deriv_planarJacobian_quadratic
    (A B : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :
    HasDerivAt (deriv (fun r : ℝ => planarLinearJacobian
      (ContinuousLinearMap.id ℝ (ℝ × ℝ) + r • A + (r ^ 2 / 2) • B)))
      (planeTrace B + 2 * planarLinearJacobian A) 0 := by
  let P : ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    fun r => ContinuousLinearMap.id ℝ (ℝ × ℝ) + r • A + (r ^ 2 / 2) • B
  have hP (v : ℝ × ℝ) (r : ℝ) : HasDerivAt (fun s => P s v) (A v + r • B v) r := by
    convert hasDerivAt_quadraticPerturbation (fun _ => A v) (fun _ => B v) v r using 1
    · funext s
      simp [P, quadraticPerturbation]
    · rfl
  have hdP (v : ℝ × ℝ) : deriv (fun r => P r v) = (fun r => A v + r • B v) :=
    funext fun r => (hP v r).deriv
  have hddP (v : ℝ × ℝ) : HasDerivAt (deriv (fun r => P r v)) (B v) 0 := by
    rw [hdP]
    have h := (hasDerivAt_const (0 : ℝ) (A v)).add ((hasDerivAt_id 0).smul_const (B v))
    apply h.congr_deriv
    simp
  have h := hasDerivAt_deriv_planeDet
    (Filter.Eventually.of_forall fun r => (hP (1, 0) r).differentiableAt)
    (Filter.Eventually.of_forall fun r => (hP (0, 1) r).differentiableAt)
    (hP (1, 0) 0) (hP (0, 1) 0) (hddP (1, 0)) (hddP (0, 1))
  convert h using 1
  · rfl
  · simp [P, planeDet, planeTrace_apply, planarLinearJacobian]
    ring

theorem hasDerivAt_deriv_density_quadratic
    {ρ : ℝ × ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (X Y : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) :
    HasDerivAt (deriv (fun r => ρ (quadraticPerturbation X Y r p)))
      (fderiv ℝ (fderiv ℝ ρ) p (X p) (X p) + fderiv ℝ ρ p (Y p)) 0 := by
  let y : ℝ → ℝ × ℝ := fun r => quadraticPerturbation X Y r p
  let y₁ : ℝ → ℝ × ℝ := fun r => quadraticVariationVelocity X Y r p
  have hy0 : y 0 = p := by simp [y, quadraticPerturbation]
  have hy₁0 : y₁ 0 = X p := by simp [y₁, quadraticVariationVelocity]
  have he : deriv (fun r => ρ (y r)) = (fun r => fderiv ℝ ρ (y r) (y₁ r)) := by
    funext r
    exact ((hρ.differentiable (by simp)).differentiableAt.hasFDerivAt.comp_hasDerivAt r
      (hasDerivAt_quadraticPerturbation X Y p r)).deriv
  have hdρ : HasDerivAt (fun r => fderiv ℝ ρ (y r))
      (fderiv ℝ (fderiv ℝ ρ) p (X p)) 0 := by
    have h := ((hρ.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp)).differentiable
      (by simp)).differentiableAt.hasFDerivAt.comp_hasDerivAt 0
        (hasDerivAt_quadraticPerturbation_zero X Y p)
    simpa [y, Function.comp_def, quadraticPerturbation] using h
  have h := hdρ.clm_apply (hasDerivAt_quadraticVariationVelocity X Y p 0)
  change HasDerivAt (deriv (fun r => ρ (y r))) _ 0
  rw [he]
  convert h using 1
  · simp only [hy0, quadraticVariationVelocity, zero_smul, add_zero]


theorem hasDerivAt_deriv_weightedJacobian_quadratic
    {ρ : ℝ × ℝ → ℝ} {X Y : ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hX : DifferentiableAt ℝ X p) (hY : DifferentiableAt ℝ Y p) :
    HasDerivAt (deriv (fun r => ρ (quadraticPerturbation X Y r p) *
      planarLinearJacobian (fderiv ℝ (quadraticPerturbation X Y r) p)))
      (fderiv ℝ (fderiv ℝ ρ) p (X p) (X p) + fderiv ℝ ρ p (Y p) +
        2 * fderiv ℝ ρ p (X p) * planeTrace (fderiv ℝ X p) +
        ρ p * (planeTrace (fderiv ℝ Y p) + 2 * planarLinearJacobian (fderiv ℝ X p))) 0 := by
  let a : ℝ → ℝ := fun r => ρ (quadraticPerturbation X Y r p)
  let j : ℝ → ℝ := fun r => planarLinearJacobian
    (ContinuousLinearMap.id ℝ (ℝ × ℝ) + r • fderiv ℝ X p + (r ^ 2 / 2) • fderiv ℝ Y p)
  have ha : ContDiff ℝ ∞ a := by
    apply hρ.comp
    dsimp [quadraticPerturbation]
    fun_prop
  have hj : ContDiff ℝ ∞ j := by dsimp [j, planarLinearJacobian]; fun_prop
  have ha₁ : HasDerivAt a (fderiv ℝ ρ p (X p)) 0 := by
    have h := (hρ.differentiable (by simp)).differentiableAt.hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_quadraticPerturbation_zero X Y p)
    simpa [a, Function.comp_def, quadraticPerturbation] using h
  have hj₁ : HasDerivAt j (planeTrace (fderiv ℝ X p)) 0 :=
    hasDerivAt_planarJacobian_quadratic _ _
  have h := hasDerivAt_deriv_mul
    (Filter.Eventually.of_forall fun r => (ha.differentiable (by simp)) r)
    (Filter.Eventually.of_forall fun r => (hj.differentiable (by simp)) r)
    ha₁ hj₁ (hasDerivAt_deriv_density_quadratic hρ X Y p)
    (hasDerivAt_deriv_planarJacobian_quadratic (fderiv ℝ X p) (fderiv ℝ Y p))
  simp only [fderiv_quadraticPerturbation hX hY]
  convert h using 1
  · simp [a, j, quadraticPerturbation, planarLinearJacobian]

end Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations
