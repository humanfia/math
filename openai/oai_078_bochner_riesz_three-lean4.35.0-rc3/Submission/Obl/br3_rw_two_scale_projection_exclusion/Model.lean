import Mathlib
import ChallengeDeps

namespace Submission.Obl.br3_rw_two_scale_projection_exclusion

/-- The normalized strip-cell interface shared by the two children.
The frozen child statements expand this definition into Mathlib objects. -/
def StripCellModel : ℝ → ℝ → ℝ → ℝ → ℝ → Prop :=
  fun a b g h r : ℝ => ∃ (Y P : Finset (EuclideanSpace ℝ (Fin 2))) (μ : EuclideanSpace ℝ (Fin 2) → ℝ) (K : Finset ℕ) (v ω : ℕ → ℝ) (Q : ℕ → Finset (EuclideanSpace ℝ (Fin 2))) (u : ℝ) (i : ℤ),
  u ∈ Set.Icc (0 : ℝ) 1 ∧ Y ⊆ P ∧
  (∀ x ∈ P, x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1) ∧
  (∀ x ∈ Y, 0 ≤ μ x ∧ ⌊(x 1-u*x 0)/r⌋ = i) ∧
  (∑ x ∈ Y, μ x) = 1 ∧
  (∀ j : ℤ, ((((P.filter (fun x => ⌊(x 1-u*x 0)/r⌋ = j)).image (fun x => ⌊(x 1-u*x 0)/(r*r)⌋)).card : ℝ)) ≤ r ^ (-a-2*h)) ∧
  (∀ k ∈ K, 0 ≤ ω k ∧ v k ∈ Set.Icc (0 : ℝ) 1 ∧ v k ∈ Set.Icc (u-r) u ∧ (∀ x ∈ Q k, x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1)) ∧
  (∑ k ∈ K, ω k) = 1 ∧
  (∀ z R : ℝ, r ≤ R → R ≤ 1 → ∑ x ∈ Y.filter (fun x => |x 0-z| ≤ R), μ x ≤ r ^ (-5*h) * R ^ b) ∧
  (∀ z R : ℝ, r ≤ R → R ≤ 1 → ∑ k ∈ K.filter (fun k => |(u-v k)/r-z| ≤ R), ω k ≤ r ^ (-5*h) * R ^ g) ∧
  (∀ k ∈ K, 0 < ω k → ∀ j : ℤ, ((((Q k).filter (fun x => ⌊(x 1-v k*x 0)/r⌋ = j)).image (fun x => ⌊(x 1-v k*x 0)/(r*r)⌋)).card : ℝ) ≤ r ^ (-a-2*h)) ∧
  (∀ k ∈ K, 0 < ω k → r ^ h ≤ ∑ y ∈ Y.filter (fun y => r ^ (-a+h) ≤ ((((P ∩ Q k).filter (fun x => (fun j : Fin 2 => ⌊x j/r⌋) = (fun j : Fin 2 => ⌊y j/r⌋))).image (fun x => ⌊(x 1-u*x 0)/(r*r)⌋)).card : ℝ)), μ y)

end Submission.Obl.br3_rw_two_scale_projection_exclusion
