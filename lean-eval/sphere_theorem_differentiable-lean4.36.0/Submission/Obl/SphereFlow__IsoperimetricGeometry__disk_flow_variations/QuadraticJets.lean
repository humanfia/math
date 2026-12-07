import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.DiskJacobian

open Set Filter
open scoped Topology ContDiff

namespace Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations

noncomputable def quadraticVariationVelocity (X Y : ℝ × ℝ → ℝ × ℝ) (r : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  X p + r • Y p

noncomputable def quadraticTangentVelocity (X Y : ℝ × ℝ → ℝ × ℝ) (p T : ℝ × ℝ) (r : ℝ) : ℝ × ℝ :=
  fderiv ℝ X p T + r • fderiv ℝ Y p T

theorem hasDerivAt_quadraticPerturbation (X Y : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) (r : ℝ) :
    HasDerivAt (fun s => quadraticPerturbation X Y s p) (quadraticVariationVelocity X Y r p) r := by
  have h := ((hasDerivAt_const r p).add ((hasDerivAt_id r).smul_const (X p))).add
    ((((hasDerivAt_id r).pow 2).div_const 2).smul_const (Y p))
  apply h.congr_deriv
  simp only [quadraticVariationVelocity, id_eq]
  congr 1
  · simp
  · congr 1
    ring

theorem hasDerivAt_quadraticVariationVelocity (X Y : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) (r : ℝ) :
    HasDerivAt (fun s => quadraticVariationVelocity X Y s p) (Y p) r := by
  convert (hasDerivAt_const r (X p)).add ((hasDerivAt_id r).smul_const (Y p)) using 1 <;> simp [quadraticVariationVelocity, Pi.add_def]

theorem hasDerivAt_quadraticTangent
    {X Y : ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ} (hX : DifferentiableAt ℝ X p)
    (hY : DifferentiableAt ℝ Y p) (T : ℝ × ℝ) (r : ℝ) :
    HasDerivAt (fun s => fderiv ℝ (quadraticPerturbation X Y s) p T)
      (quadraticTangentVelocity X Y p T r) r := by
  have h := hasDerivAt_quadraticPerturbation (fun _ => fderiv ℝ X p T)
    (fun _ => fderiv ℝ Y p T) T r
  convert h using 1
  · funext s
    simp [fderiv_quadraticPerturbation hX hY, quadraticPerturbation]
  · rfl

theorem hasDerivAt_quadraticTangentVelocity (X Y : ℝ × ℝ → ℝ × ℝ) (p T : ℝ × ℝ) (r : ℝ) :
    HasDerivAt (quadraticTangentVelocity X Y p T) (fderiv ℝ Y p T) r := by
  have h := (hasDerivAt_const r (fderiv ℝ X p T)).add
    ((hasDerivAt_id r).smul_const (fderiv ℝ Y p T))
  apply h.congr_deriv
  simp

end Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations
