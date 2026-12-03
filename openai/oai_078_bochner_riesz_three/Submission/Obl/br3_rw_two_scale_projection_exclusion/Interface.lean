import Mathlib
import ChallengeDeps

namespace Submission.Obl.br3_rw_two_scale_projection_exclusion

open scoped BigOperators

/-- The precise weighted tagged ABC estimate at fixed parameters. -/
def ABCAt (a b g e h D : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < D →
  ∀ (A : Finset ℝ) (B C : Finset ℕ) (v w ν ω : ℕ → ℝ),
    A.Nonempty → (∀ x ∈ A, x ∈ Set.Icc (0 : ℝ) 1) →
    (∀ x ∈ A, ∀ y ∈ A, x ≠ y → δ ≤ |x - y|) →
    (A.card : ℝ) ≤ δ ^ (-a) →
    (∀ j ∈ B, 0 ≤ ν j ∧ v j ∈ Set.Icc (0 : ℝ) 1) →
    (∀ k ∈ C, 0 ≤ ω k ∧ w k ∈ Set.Icc (0 : ℝ) 1) →
    (∑ j ∈ B, ν j) = 1 → (∑ k ∈ C, ω k) = 1 →
    (∀ z R : ℝ, δ ≤ R → R ≤ 1 →
      ∑ j ∈ B.filter (fun j => |v j - z| ≤ R), ν j ≤ δ ^ (-h) * R ^ b) →
    (∀ z R : ℝ, δ ≤ R → R ≤ 1 →
      ∑ k ∈ C.filter (fun k => |w k - z| ≤ R), ω k ≤ δ ^ (-h) * R ^ g) →
    ∃ k ∈ C, 0 < ω k ∧ ∀ H : Finset (ℝ × ℕ), H ⊆ A.product B →
      δ ^ e * A.card ≤ ∑ p ∈ H, ν p.2 →
      δ ^ (-e) * A.card ≤ ((H.image (fun p => ⌊(p.1 + w k * v p.2) / δ⌋)).card : ℝ)

/-- The hypothesis of the frozen theorem, with its quantifier order retained. -/
def WeightedABC : Prop :=
  ∀ a b g : ℝ, 0 < b → b ≤ a → a < 1 → a - b < g → g ≤ 1 →
    ∃ e h D : ℝ, 0 < e ∧ 0 < h ∧ 0 < D ∧ ABCAt a b g e h D

/-- Named fields for the finite system excluded in the frozen conclusion. -/
structure ProjectionSystem (a b g h ζ ε r δ : ℝ) where
  X : Finset (EuclideanSpace ℝ (Fin 2))
  μ : EuclideanSpace ℝ (Fin 2) → ℝ
  C : Finset ℕ
  w : ℕ → ℝ
  ω : ℕ → ℝ
  F : ℕ → Finset (EuclideanSpace ℝ (Fin 2))
  point_support : ∀ x ∈ X,
    0 ≤ μ x ∧ x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1
  point_total : (∑ x ∈ X, μ x) = 1
  direction_support : ∀ k ∈ C,
    0 ≤ ω k ∧ w k ∈ Set.Icc (0 : ℝ) 1 ∧ F k ⊆ X
  direction_total : (∑ k ∈ C, ω k) = 1
  retained : δ ^ ε ≤ ∑ k ∈ C, ω k * (∑ x ∈ F k, μ x)
  coarse_robust : ∀ k ∈ C, 0 < ω k →
    ∀ Q : Finset (EuclideanSpace ℝ (Fin 2)), Q ⊆ F k →
    δ ^ ζ ≤ ∑ x ∈ Q, μ x →
    r ^ (-a + h) ≤ ((Q.image (fun x => ⌊(x 1 - w k * x 0) / r⌋)).card : ℝ)
  cell_robust : ∀ k ∈ C, 0 < ω k → ∀ i : Fin 2 → ℤ,
    0 < ∑ x ∈ X.filter (fun x => (fun j : Fin 2 => ⌊x j / r⌋) = i), μ x →
    ∀ Q : Finset (EuclideanSpace ℝ (Fin 2)),
    Q ⊆ (F k).filter (fun x => (fun j : Fin 2 => ⌊x j / r⌋) = i) →
    δ ^ ζ * (∑ x ∈ X.filter (fun x => (fun j : Fin 2 => ⌊x j / r⌋) = i), μ x) ≤
      ∑ x ∈ Q, μ x →
    r ^ (-a + h) ≤ ((Q.image (fun x => ⌊(x 1 - w k * x 0) / δ⌋)).card : ℝ)
  fine_upper : ∀ k ∈ C, 0 < ω k →
    (((F k).image (fun x => ⌊(x 1 - w k * x 0) / δ⌋)).card : ℝ) ≤ δ ^ (-a - ε)
  longitudinal : ∀ k ∈ C, 0 < ω k → ∀ (i : ℤ) (z R : ℝ), r ≤ R → R ≤ 1 →
    ∑ x ∈ (F k).filter (fun x =>
      ⌊(x 1 - w k * x 0) / r⌋ = i ∧ |x 0 - z| ≤ R), μ x ≤
      δ ^ (-h) * R ^ b *
        (∑ x ∈ (F k).filter (fun x => ⌊(x 1 - w k * x 0) / r⌋ = i), μ x)
  angular : ∀ (i : ℤ) (z R : ℝ), δ ≤ R → R ≤ r →
    ∑ k ∈ C.filter (fun k => ⌊w k / r⌋ = i ∧ |w k - z| ≤ R), ω k ≤
      δ ^ (-h) * (R / r) ^ g * (∑ k ∈ C.filter (fun k => ⌊w k / r⌋ = i), ω k)

end Submission.Obl.br3_rw_two_scale_projection_exclusion
