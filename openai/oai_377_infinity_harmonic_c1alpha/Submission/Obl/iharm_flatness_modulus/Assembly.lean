import Submission.Obl.iharm_flatness_modulus.MidpointModulus

namespace Submission.Obl.iharm_flatness_modulus

open Set Filter Topology

abbrev FitCylinder {n : ℕ} (U : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n)) (r l : ℝ) : Prop :=
  ∃ (N : EuclideanSpace ℝ (Fin n)) (c : ℝ), ‖N‖ = 1 ∧ 0 < c ∧
    ∀ Z, |inner ℝ N (Z - z)| ≤ r →
      ‖Z - z - inner ℝ N (Z - z) • N‖ ≤ Real.sqrt l * r →
        |U Z - U z - c * inner ℝ N (Z - z)| ≤ l * r

/-- The compactness argument reducing uniform family flatness to almost-midpoint rigidity. -/
lemma uniform_flatness_of_midpoint_fit {n : ℕ} {e : EuclideanSpace ℝ (Fin n)} {L δ η : ℝ}
    (hblow : BlowupProperty n) (hthree : ThreePointProperty n L) (hη : 0 < η)
    (hfit : ∀ (U : EuclideanSpace ℝ (Fin n) → ℝ) (z : EuclideanSpace ℝ (Fin n)) (r : ℝ),
      0 < r →
      (∀ x ∈ Metric.closedBall z (2 * r), ∀ y ∈ Metric.closedBall z (2 * r),
        |U x - U y| ≤ L * ‖x - y‖) →
      U (z + r • e) = U z + r →
      (∀ x ∈ Metric.closedBall z (2 * r), ∀ y ∈ Metric.closedBall z (2 * r),
        |U x + U y - 2 * U ((1 / 2 : ℝ) • (x + y))| ≤ η * ‖x - y‖) →
      ∀ l : ℝ, δ ≤ l → l < 1 → FitCylinder U z r l) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ U : EuclideanSpace ℝ (Fin n) → ℝ,
      FlatnessFamily e L U →
      ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 4),
        ∀ r : ℝ, 0 < r → r ≤ s₀ * (3 / 4 - ‖z‖) →
          ∀ l : ℝ, δ < l → l < 1 → FitCylinder U z r l := by
  obtain ⟨s, hs, hmid⟩ := uniform_midpoint_modulus (e := e) hblow hthree hη
  refine ⟨min s (1 / 16), lt_min hs (by norm_num), ?_⟩
  intro U hUF z hz r hrpos hrbound l hδl hl1
  have hznorm : ‖z‖ < 3 / 4 := by
    simpa only [Metric.mem_ball, dist_zero_right] using hz
  have hD : 0 ≤ 3 / 4 - ‖z‖ := by linarith
  have hrmid : r ≤ s * (3 / 4 - ‖z‖) :=
    hrbound.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hD)
  have hrsmall : r ≤ (1 / 16) * (3 / 4 - ‖z‖) :=
    hrbound.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hD)
  have hsub (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ Metric.closedBall z (2 * r)) :
      x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (7 / 8) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hxnorm : ‖x - z‖ ≤ 2 * r := by
      simpa only [Metric.mem_closedBall, dist_eq_norm] using hx
    have htriangle := norm_le_norm_sub_add x z
    nlinarith
  exact hfit U z r hrpos
    (fun x hx y hy => hUF.2.2.2 x (hsub x hx) y (hsub y hy))
    (hUF.2.2.1 _ _) (hmid U hUF z hz r hrpos hrmid) l hδl.le hl1

end Submission.Obl.iharm_flatness_modulus
