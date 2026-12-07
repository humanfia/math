/- Adapted from: here:o088
Original weighted projection and density tools by x0331. -/
import Submission.Lib.BR3ABCTools.WeightedZoomConstant
import Submission.Lib.BR3ABCTools.TubeIntervals

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Submission.Lib.BR3ABCTools

/-- A tube carrying original mass at least `delta^t` has a longitudinal density
zoom. The retained resolution explicitly pays for that possibly small mass.
For target `beta=d-t-tau`, its power reserve is `(tau-eta)/(t+tau)`. -/
theorem exists_rich_tube_density_zoom
    (P F : Finset (EuclideanSpace ℝ (Fin 2)))
    (μ : EuclideanSpace ℝ (Fin 2) → ℝ) {δ d β η t m b : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hη : 0 ≤ η) (hd : 0 ≤ d)
    (hβ : 0 ≤ β) (hgap : β < d)
    (hFP : F ⊆ P) (hμ : ∀ x ∈ P, 0 ≤ μ x) (hprob : (∑ x ∈ P, μ x) ≤ 1)
    (hm : |m| ≤ 1) (htube : ∀ x ∈ F, |x 1 - m * x 0 - b| ≤ δ)
    (hunit : ∀ x ∈ F, x 0 ∈ Set.Icc (0 : ℝ) 1)
    (hNC : ∀ (z : EuclideanSpace ℝ (Fin 2)) (R : ℝ), δ ≤ R → R ≤ 1 →
      (∑ x ∈ P.filter (fun x => dist x z ≤ R), μ x) ≤ δ ^ (-η) * R ^ d)
    (hrich : δ ^ t ≤ ∑ x ∈ F, μ x) :
    ∃ (A : Finset (EuclideanSpace ℝ (Fin 2))) (a R : ℝ),
      A ⊆ F ∧ A.Nonempty ∧ δ ≤ R ∧ R ≤ 1 ∧
      0 < (∑ x ∈ A, μ x) ∧ δ ^ t * R ^ β ≤ ∑ x ∈ A, μ x ∧
      δ / R ≤ ((3 : ℝ) ^ d) ^ (1 / (d - β)) * δ ^ (1 - (η + t) / (d - β)) ∧
      (∀ x ∈ A, (x 0 - a) / R ∈ Set.Icc (0 : ℝ) 1) ∧
      (∑ x ∈ A, μ x / (∑ y ∈ A, μ y)) = 1 ∧
      (∀ z r : ℝ, δ / R ≤ r → r ≤ 1 →
        (∑ x ∈ A.filter (fun x => |(x 0 - a) / R - z| ≤ r),
          μ x / (∑ y ∈ A, μ y)) ≤ (2 : ℝ) ^ β * r ^ β) := by
  have hL : 1 ≤ δ ^ (-η) := by
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (show -η ≤ 0 by linarith)
  apply exists_weighted_density_zoom_with_constant F μ (fun x => x 0) hδ hδ1
    (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) d) hβ hgap
    (fun x hx => hμ x (hFP hx)) hrich hunit
  intro z R hδR hR1
  exact thin_tube_longitudinal_nc P F μ hδ hL hd hFP hμ hprob hm htube hNC hδR hR1

end Submission.Lib.BR3ABCTools
