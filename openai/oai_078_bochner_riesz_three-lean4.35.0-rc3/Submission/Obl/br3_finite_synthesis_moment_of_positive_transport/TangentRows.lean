import Submission.Obl.br3_finite_synthesis_moment_of_positive_transport.TangentCount

namespace Submission.Obl.br3_finite_synthesis_moment_of_positive_transport

open Finset

/-- The tangent Gram row cost in strip synthesis is quadratic in the transport
radius, as a consequence of actual source separation and strip geometry. -/
theorem tangent_decay_sum_le {ι κ : Type*} [Fintype κ]
    (S : Finset ι) (V X : ι → Plane) (col : ι → κ)
    {s W T d : ℝ} (hs : 0 < s) (hW : 0 ≤ W) (hT : 1 ≤ T) (hd : |d| ≤ 1)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → col i = col j →
      s ≤ ‖V i - V j‖ ∨ s ≤ ‖X i - X j‖)
    (U : Plane →ₗᵢ[ℝ] Plane) (v x : Plane)
    (hNormal : ∀ i ∈ S, |(U (V i - v)) 1| ≤ W * s)
    (hX : ∀ i ∈ S, ‖X i + d • V i - x‖ ≤ T * s)
    (t : ℝ) (m : ℕ) :
    (∑ i ∈ S, 1 / (1 + |(U (V i - v)) 0 - t| / s) ^ (m + 3)) ≤
      (32 * (Fintype.card κ * (8 * (1 + 2 * W) + 2) ^ 2 *
        (10 + 8 * (1 + 2 * W)) ^ 2)) * T ^ 2 := by
  classical
  let D : ℝ := Fintype.card κ * (8 * (1 + 2 * W) + 2) ^ 2 * (10 + 8 * (1 + 2 * W)) ^ 2
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hcount (r : ℝ) (hr : 1 ≤ r) :
      ((S.filter (fun i => |(U (V i - v)) 0 - t| / s ≤ r)).card : ℝ) ≤
        (4 * D * T ^ 2) * r ^ 2 := by
    have hc := tangent_ball_count_le
      (S.filter (fun i => |(U (V i - v)) 0 - t| / s ≤ r)) V X col hs hW hT hd hr
      (fun i hi j hj hij hc => hsep i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 hij hc)
      U v x t (fun i hi => hNormal i (mem_filter.mp hi).1)
      (fun i hi => hX i (mem_filter.mp hi).1)
      (fun i hi => (div_le_iff₀ hs).mp (mem_filter.mp hi).2)
    have hr2 : r ≤ r ^ 2 := by nlinarith
    exact hc.trans (mul_le_mul_of_nonneg_left hr2 (by positivity))
  have h := br3_restricted_root_packet_bounds.sum_one_add_inv_pow_le S
    (fun i => |(U (V i - v)) 0 - t| / s) (K := 4 * D * T ^ 2)
    (by positivity) (fun i _ => div_nonneg (abs_nonneg _) hs.le) hcount m
  convert h using 1 <;> dsimp [D] <;> ring

end Submission.Obl.br3_finite_synthesis_moment_of_positive_transport
