import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.QuadraticJets
import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.VariationEnergy
import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.SqrtSecondVariation
import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.NormalSecondAlgebra

open Set Filter
open scoped Topology ContDiff

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000

namespace Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations

/-- The exact pointwise second speed variation of a quadratic normal family. -/
theorem hasDerivAt_deriv_quadratic_length_density
    {G : (ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ}
    {C : (ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)}
    {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ G U) (hC : ContDiffOn ℝ ∞ C U)
    (hGsym : ∀ p ∈ U, ∀ a b, G p a b = G p b a)
    (hcompat : ∀ p ∈ U, ∀ a b c, fderiv ℝ G p a b c =
      G p (C p a b) c + G p b (C p a c))
    {X Y : ℝ × ℝ → ℝ × ℝ} (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y)
    {p : ℝ × ℝ} (hp : p ∈ U) (T : ℝ × ℝ) (K : ℝ)
    (hCsym : ∀ a b, C p a b = C p b a)
    (hDCsym : ∀ a b c, fderiv ℝ C p a b c = fderiv ℝ C p a c b)
    (hYp : Y p = -C p (X p) (X p))
    (hDYp : fderiv ℝ Y p T =
      -(fderiv ℝ C p T (X p) (X p) + (2 : ℝ) • C p (fderiv ℝ X p T) (X p)))
    (hT : 0 < G p T T) (hN : G p (X p) (X p) = 1) (hTN : G p T (X p) = 0)
    (hAN : G p (fderiv ℝ X p T + C p T (X p)) (X p) = 0)
    (hR : G p (Variation.curvature C p T (X p) (X p)) T = K * G p T T) :
    HasDerivAt (deriv (fun r => Real.sqrt (G (quadraticPerturbation X Y r p)
      (fderiv ℝ (quadraticPerturbation X Y r) p T)
      (fderiv ℝ (quadraticPerturbation X Y r) p T)))) (-K * Real.sqrt (G p T T)) 0 := by
  let y : ℝ → ℝ × ℝ := fun r => quadraticPerturbation X Y r p
  let y₁ : ℝ → ℝ × ℝ := fun r => quadraticVariationVelocity X Y r p
  let q : ℝ → ℝ × ℝ := fun r => fderiv ℝ (quadraticPerturbation X Y r) p T
  let q₁ : ℝ → ℝ × ℝ := quadraticTangentVelocity X Y p T
  have hy (r : ℝ) : HasDerivAt y (y₁ r) r := hasDerivAt_quadraticPerturbation X Y p r
  have hq (r : ℝ) : HasDerivAt q (q₁ r) r := hasDerivAt_quadraticTangent
    (hX.differentiable (by simp)).differentiableAt (hY.differentiable (by simp)).differentiableAt T r
  have hy0 : y 0 = p := by simp [y, quadraticPerturbation]
  have hy₁0 : y₁ 0 = X p := by simp [y₁, quadraticVariationVelocity]
  have hq0 : q 0 = T := by
    simp [q, fderiv_quadraticPerturbation (hX.differentiable (by simp)).differentiableAt
      (hY.differentiable (by simp)).differentiableAt]
  have hq₁0 : q₁ 0 = fderiv ℝ X p T := by simp [q₁, quadraticTangentVelocity]
  have hnear : ∀ᶠ r in 𝓝 (0 : ℝ), y r ∈ U :=
    (hy 0).continuousAt.eventually (hU.mem_nhds (by rwa [hy0]))
  have he : ∀ᶠ r in 𝓝 (0 : ℝ), HasDerivAt (fun s => G (y s) (q s) (q s))
      (Variation.energyOne G C y y₁ q q₁ r) r := by
    filter_upwards [hnear] with r hr
    exact Variation.energy_hasDerivAt
      ((hG.contDiffAt (hU.mem_nhds hr)).differentiableAt (by simp))
      (hcompat _ hr) (hGsym _ hr) (hy r) (hq r)
  have hdy₁ : HasDerivAt y₁ (-C (y 0) (y₁ 0) (y₁ 0)) 0 := by
    simpa only [hy0, hy₁0, ← hYp] using hasDerivAt_quadraticVariationVelocity X Y p 0
  have hdq₁ : HasDerivAt q₁
      (-(fderiv ℝ C (y 0) (q 0) (y₁ 0) (y₁ 0) + (2 : ℝ) • C (y 0) (q₁ 0) (y₁ 0))) 0 := by
    simpa only [hy0, hy₁0, hq0, hq₁0, ← hDYp] using
      hasDerivAt_quadraticTangentVelocity X Y p T 0
  have he₂ := Variation.energyOne_hasDerivAt
    (G := G) (Γ := C) (y := y) (y₁ := y₁) (q := q) (q₁ := q₁)
    (by rw [hy0]; exact (hG.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp))
    (by rw [hy0]; exact (hC.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp))
    (by simpa only [hy0] using hcompat p hp)
    (by simpa only [hy0] using hCsym) (by simpa only [hy0] using hDCsym) (hy 0) hdy₁ (hq 0) hdq₁
  have hpos : 0 < G (y 0) (q 0) (q 0) := by simpa only [hy0, hq0] using hT
  have hd := hasDerivAt_deriv_sqrt he he₂ hpos
  apply hd.congr_deriv
  simp only [Variation.energyOne, Variation.covVelocity, hy0, hy₁0, hq0, hq₁0]
  rw [hCsym (X p) T]
  exact second_length_cancellation hT hR
    (metric_tangential_square (G p) (by simp) (hGsym p hp) T (X p)
      (fderiv ℝ X p T + C p T (X p)) hT hN hTN hAN)

end Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations
