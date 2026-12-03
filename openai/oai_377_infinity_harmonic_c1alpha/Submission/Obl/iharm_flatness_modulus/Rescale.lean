import Submission.Obl.iharm_flatness_modulus.Compactness

namespace Submission.Obl.iharm_flatness_modulus

open Set Filter Topology
open Submission.Lib.IHarmBasic

lemma rescale_infinityHarmonic {n : ℕ} {U : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : IsInfinityHarmonic (Metric.ball 0 1) U)
    (z : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R)
    (hsub : ∀ X ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
      z + R • X ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) :
    IsInfinityHarmonic (Metric.ball 0 1) (fun X => (U (z + R • X) - U z) / R) := by
  have h := infinityHarmonic_mono (infinityHarmonic_dilation hU R z)
    (fun X hX => by simpa [add_comm] using hsub X hX)
  have h' := infinityHarmonic_smul_add h R⁻¹ (-R⁻¹ * U z)
  convert h' using 1
  funext X
  rw [add_comm (R • X) z]
  ring

lemma norm_rescale_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR : 0 < R) (x y z : E) :
    ‖R⁻¹ • (x - z) - R⁻¹ • (y - z)‖ = ‖x - y‖ / R := by
  rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hR)]
  exact (div_eq_inv_mul _ _).symm

lemma rescale_lipschitz {n : ℕ} {U : EuclideanSpace ℝ (Fin n) → ℝ}
    {L R : ℝ} {z : EuclideanSpace ℝ (Fin n)} (hR : 0 < R)
    (hL : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (7 / 8),
      ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (7 / 8),
        |U x - U y| ≤ L * ‖x - y‖)
    (hsub : ∀ X ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
      z + R • X ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (7 / 8)) :
    ∀ X ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
      ∀ Y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
        |(U (z + R • X) - U z) / R - (U (z + R • Y) - U z) / R| ≤ L * ‖X - Y‖ := by
  intro X hX Y hY
  have h := hL _ (hsub X hX) _ (hsub Y hY)
  have hdist : ‖z + R • X - (z + R • Y)‖ = R * ‖X - Y‖ := by
    rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
  rw [hdist] at h
  have heq : (U (z + R • X) - U z) / R - (U (z + R • Y) - U z) / R =
      (U (z + R • X) - U (z + R • Y)) / R := by ring
  rw [heq, abs_div, abs_of_pos hR]
  apply (div_le_iff₀ hR).mpr
  nlinarith [h]

end Submission.Obl.iharm_flatness_modulus
