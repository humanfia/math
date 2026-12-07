import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.PlaneTrace

open Set Filter
open scoped Topology ContDiff

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000

namespace Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations

noncomputable def secondAreaFlux (ρ : ℝ × ℝ → ℝ) (X Y : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (fderiv ℝ ρ p (X p)) • X p + ρ p •
    (planeTrace (fderiv ℝ X p) • X p - fderiv ℝ X p (X p) + Y p)

theorem contDiff_secondAreaFlux {ρ : ℝ × ℝ → ℝ} {X Y : ℝ × ℝ → ℝ × ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y) :
    ContDiff ℝ ∞ (secondAreaFlux ρ X Y) := by
  have hDρ : ContDiff ℝ ∞ (fderiv ℝ ρ) := hρ.fderiv_right (by simp)
  have hDX : ContDiff ℝ ∞ (fderiv ℝ X) := hX.fderiv_right (by simp)
  exact (hDρ.clm_apply hX).smul hX |>.add
    (hρ.smul (((planeTrace.contDiff.comp hDX).smul hX).sub (hDX.clm_apply hX) |>.add hY))

/-- The second transport density is the divergence of an explicit smooth flux. -/
theorem planeTrace_fderiv_secondAreaFlux
    {ρ : ℝ × ℝ → ℝ} {X Y : ℝ × ℝ → ℝ × ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y) (p : ℝ × ℝ) :
    planeTrace (fderiv ℝ (secondAreaFlux ρ X Y) p) =
      fderiv ℝ (fderiv ℝ ρ) p (X p) (X p) + fderiv ℝ ρ p (Y p) +
        2 * fderiv ℝ ρ p (X p) * planeTrace (fderiv ℝ X p) +
        ρ p * (planeTrace (fderiv ℝ Y p) + 2 * planarLinearJacobian (fderiv ℝ X p)) := by
  have hdρ := (hρ.differentiable (by simp)).differentiableAt.hasFDerivAt (x := p)
  have hdX := (hX.differentiable (by simp)).differentiableAt.hasFDerivAt (x := p)
  have hdY := (hY.differentiable (by simp)).differentiableAt.hasFDerivAt (x := p)
  have hddρ := ((hρ.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp)).differentiable
    (by simp)).differentiableAt.hasFDerivAt (x := p)
  have hddX := ((hX.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp)).differentiable
    (by simp)).differentiableAt.hasFDerivAt (x := p)
  have ht := planeTrace.hasFDerivAt.comp p hddX
  have hz := ((ht.smul hdX).sub (hddX.clm_apply hdX)).add hdY
  have hf := ((hddρ.clm_apply hdX).smul hdX).add (hdρ.smul hz)
  change HasFDerivAt (secondAreaFlux ρ X Y) _ p at hf
  have hsym : (fderiv ℝ (fderiv ℝ X) p).flip (X p) = fderiv ℝ (fderiv ℝ X) p (X p) := by
    apply ContinuousLinearMap.ext
    intro v
    exact hX.contDiffAt.isSymmSndFDerivAt (by simp) v (X p)
  rw [hf.fderiv]
  simp only [Function.comp_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply',
    map_add, map_sub, map_smul, smul_eq_mul, planeTrace_smulRight,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, add_apply, sub_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply]
  rw [hsym, planeTrace_comp_square]
  ring

end Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations
