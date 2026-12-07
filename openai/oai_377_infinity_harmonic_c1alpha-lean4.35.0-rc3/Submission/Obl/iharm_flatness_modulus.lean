import Mathlib
import ChallengeDeps
import Submission.Obl.iharm_flatness_modulus.MidpointCriterion
set_option linter.unusedVariables false

/-!
# `Submission.iharm_flatness_modulus`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.iharm_flatness_modulus`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/iharm_flatness_modulus/`
belong to this obligation.
-/

theorem Submission.iharm_flatness_modulus : (∀ (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (w : EuclideanSpace ℝ (Fin n) → ℝ) (z : EuclideanSpace ℝ (Fin n)) (R : ℕ → ℝ), IsOpen Ω → IsInfinityHarmonic Ω w → z ∈ Ω → (∀ i, 0 < R i) → Filter.Tendsto R Filter.atTop (nhds 0) → ∃ (φ : ℕ → ℕ) (P : EuclideanSpace ℝ (Fin n)), StrictMono φ ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ i in Filter.atTop, ∀ X ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, |w (z + R (φ i) • X) - w z - R (φ i) * inner ℝ P X| ≤ ε * R (φ i)) → (∀ (n : ℕ) (L δ : ℝ), 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ∀ (U : EuclideanSpace ℝ (Fin n) → ℝ) (P : EuclideanSpace ℝ (Fin n)) (a : ℝ), IsInfinityHarmonic (Metric.ball 0 1) U → (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, |U x - U y| ≤ L * ‖x - y‖) → (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, |U x - inner ℝ P x - a| ≤ ε) → ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 4), ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 4), |U x + U y - 2 * U ((1 / 2 : ℝ) • (x + y))| ≤ δ * ‖x - y‖) → ∀ (n : ℕ) (e : EuclideanSpace ℝ (Fin n)) (L δ : ℝ), ‖e‖ = 1 → 0 < δ → ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ U : EuclideanSpace ℝ (Fin n) → ℝ, IsInfinityHarmonic (Metric.ball 0 1) U → U 0 = 0 → (∀ (Z : EuclideanSpace ℝ (Fin n)) (s : ℝ), U (Z + s • e) = U Z + s) → (∀ Z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (7 / 8), ∀ W ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (7 / 8), |U Z - U W| ≤ L * ‖Z - W‖) → ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 4), ∀ r : ℝ, 0 < r → r ≤ s₀ * (3 / 4 - ‖z‖) → ∀ l : ℝ, δ < l → l < 1 → ∃ (N : EuclideanSpace ℝ (Fin n)) (c : ℝ), ‖N‖ = 1 ∧ 0 < c ∧ ∀ Z : EuclideanSpace ℝ (Fin n), |inner ℝ N (Z - z)| ≤ r → ‖Z - z - inner ℝ N (Z - z) • N‖ ≤ Real.sqrt l * r → |U Z - U z - c * inner ℝ N (Z - z)| ≤ l * r := by
  intro hblow hthree n e L δ he hδ
  obtain ⟨η, hη, hfit⟩ :=
    Submission.Obl.iharm_flatness_modulus.cylinder_fit_of_small_midpoint_via_compactness n e L δ he hδ
  obtain ⟨s₀, hs₀, hflat⟩ :=
    Submission.Obl.iharm_flatness_modulus.uniform_flatness_of_midpoint_fit (hblow n) (hthree n L) hη hfit
  refine ⟨s₀, hs₀, ?_⟩
  intro U hUIH hU0 hUinc hUL z hz r hr hrb l hδl hl
  exact hflat U ⟨hUIH, hU0, hUinc, hUL⟩ z hz r hr hrb l hδl hl
