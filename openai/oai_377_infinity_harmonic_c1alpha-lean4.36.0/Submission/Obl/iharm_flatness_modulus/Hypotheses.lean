import Mathlib
import ChallengeDeps

namespace Submission.Obl.iharm_flatness_modulus

open Filter Topology

abbrev BlowupProperty (n : ℕ) : Prop :=
  ∀ (Ω : Set (EuclideanSpace ℝ (Fin n))) (w : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n)) (R : ℕ → ℝ),
    IsOpen Ω → IsInfinityHarmonic Ω w → z ∈ Ω → (∀ i, 0 < R i) →
    Tendsto R atTop (𝓝 0) →
    ∃ (φ : ℕ → ℕ) (P : EuclideanSpace ℝ (Fin n)), StrictMono φ ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
        ∀ X ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
          |w (z + R (φ i) • X) - w z - R (φ i) * inner ℝ P X| ≤ ε * R (φ i)

abbrev ThreePointProperty (n : ℕ) (L : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧
    ∀ (U : EuclideanSpace ℝ (Fin n) → ℝ) (P : EuclideanSpace ℝ (Fin n)) (a : ℝ),
      IsInfinityHarmonic (Metric.ball 0 1) U →
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
        ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
          |U x - U y| ≤ L * ‖x - y‖) →
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
        |U x - inner ℝ P x - a| ≤ ε) →
      ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 4),
        ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 4),
          |U x + U y - 2 * U ((1 / 2 : ℝ) • (x + y))| ≤ δ * ‖x - y‖

end Submission.Obl.iharm_flatness_modulus
