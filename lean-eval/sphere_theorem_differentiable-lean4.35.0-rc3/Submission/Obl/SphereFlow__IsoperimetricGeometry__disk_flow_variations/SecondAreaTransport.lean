import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.AreaSecondFlux
import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.AreaSecondJacobian
import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.SecondSetIntegrals
import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.DiskAreaVariation

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations

lemma planeTrace_fderiv_eq_div {Z : ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ}
    (hZ : DifferentiableAt ℝ Z p) :
    planeTrace (fderiv ℝ Z p) = fderiv ℝ (fun q => (Z q).1) p (1, 0) +
      fderiv ℝ (fun q => (Z q).2) p (0, 1) := by
  rw [planeTrace_apply, hZ.hasFDerivAt.fst.fderiv, hZ.hasFDerivAt.snd.fderiv]
  rfl

theorem integral_unitDisk_planeTrace {Z : ℝ × ℝ → ℝ × ℝ} (hZ : ContDiff ℝ ∞ Z) :
    (∫ p in {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1}, planeTrace (fderiv ℝ Z p)) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        planeDet (Z (Real.cos θ, Real.sin θ)) (-Real.sin θ, Real.cos θ) := by
  have he (p : ℝ × ℝ) := planeTrace_fderiv_eq_div (hZ.differentiable (by simp)).differentiableAt (p := p)
  simp_rw [he]
  rw [integral_unitDisk_div_of_neighborhood isOpen_univ (subset_univ _)
    (hZ.fst.of_le (by simp)).contDiffOn (hZ.snd.of_le (by simp)).contDiffOn]
  apply intervalIntegral.integral_congr
  intro θ _
  simp [planeDet, sub_neg_eq_add]

lemma secondAreaFlux_boundary (ρ : ℝ × ℝ → ℝ) (X Y : ℝ × ℝ → ℝ × ℝ) (p T : ℝ × ℝ) :
    planeDet (secondAreaFlux ρ X Y p) T =
      fderiv ℝ ρ p (X p) * planeDet (X p) T +
        ρ p * planeDet (Y p) T + ρ p * planeDet (X p) (fderiv ℝ X p T) := by
  simp only [secondAreaFlux, planeDet_add_left, planeDet_sub_left, planeDet_smul_left]
  have ht := planeDet_trace (fderiv ℝ X p) (X p) T
  rw [show planeTrace (fderiv ℝ X p) * planeDet (X p) T -
      planeDet (fderiv ℝ X p (X p)) T = planeDet (X p) (fderiv ℝ X p T) by linarith]
  ring

noncomputable def secondAreaBoundaryDensity (ρ : ℝ × ℝ → ℝ)
    (X Y : ℝ × ℝ → ℝ × ℝ) (θ : ℝ) : ℝ :=
  let p := (Real.cos θ, Real.sin θ)
  let T := (-Real.sin θ, Real.cos θ)
  fderiv ℝ ρ p (X p) * planeDet (X p) T +
    ρ p * planeDet (Y p) T + ρ p * planeDet (X p) (fderiv ℝ X p T)

/-- The second transport formula for the actual weighted Jacobian is a
boundary integral, using the disk Stokes theorem. -/
theorem hasDerivAt_deriv_signedQuadraticArea_boundary
    {ρ : ℝ × ℝ → ℝ} {X Y : ℝ × ℝ → ℝ × ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y) :
    HasDerivAt (deriv (fun r : ℝ =>
      ∫ p in {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1},
        ρ (quadraticPerturbation X Y r p) *
          planarLinearJacobian (fderiv ℝ (quadraticPerturbation X Y r) p)))
      (∫ θ in (0 : ℝ)..(2 * Real.pi), secondAreaBoundaryDensity ρ X Y θ) 0 := by
  have hd := hasDerivAt_deriv_setIntegral_of_joint_contDiff volume
    (contDiff_weightedJacobian_quadraticPerturbation hρ hX hY) isCompact_diskDomain
    (fun p _ => hasDerivAt_deriv_weightedJacobian_quadratic hρ
      (hX.differentiable (by simp)).differentiableAt (hY.differentiable (by simp)).differentiableAt
      (p := p))
  apply hd.congr_deriv
  calc
    _ = ∫ p in {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1},
        planeTrace (fderiv ℝ (secondAreaFlux ρ X Y) p) := by
      apply setIntegral_congr_fun isCompact_diskDomain.measurableSet
      intro p _
      exact (planeTrace_fderiv_secondAreaFlux hρ hX hY p).symm
    _ = _ := by
      rw [integral_unitDisk_planeTrace (contDiff_secondAreaFlux hρ hX hY)]
      apply intervalIntegral.integral_congr
      intro θ _
      exact secondAreaFlux_boundary ρ X Y (Real.cos θ, Real.sin θ) (-Real.sin θ, Real.cos θ)

end Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations
