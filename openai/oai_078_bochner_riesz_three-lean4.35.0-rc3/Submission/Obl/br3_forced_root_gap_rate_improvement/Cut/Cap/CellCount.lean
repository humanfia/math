/-
Adapted from this LOT tree, obligation o139, session x0595, branch x0595 at
6d23a5f, file Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Cut/Cap/CellCount.lean
(the session's own notes there credit x0504/x0506/x0476 for inherited parts).
Only the namespace and the module paths were changed (Systems/Interface -> Model).
-/

/-
Adapted from this LOT tree, obligation o060, session x0227, branch x0227
at 0abdbddab500b086a8267953388e4c58a7640168, file Submission/Obl/br3_finite_synthesis_moment_of_positive_transport/CellCount.lean.
The shared atom, synthesis, scale and moving-window modules are imported from
accepted o110; only the cap-localization helpers are adapted here.
-/

import Submission.Obl.br3_packet_preliminary_rate.ScaleBessel

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.Cap

open Submission.Obl.br3_packet_preliminary_rate

open Finset

/-- Packing at separate velocity and position spacings, with fixed colors. -/
theorem colored_phase_space_count_le {ι κ : Type*} [Fintype κ]
    (S : Finset ι) (V X : ι → Plane) (col : ι → κ)
    {s δ K T : ℝ} (hs : 0 < s) (hδ : 0 < δ) (hK : 0 ≤ K) (hT : 0 ≤ T)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → col i = col j →
      s ≤ ‖V i - V j‖ ∨ δ ≤ ‖X i - X j‖)
    (v x : Plane) (hV : ∀ i ∈ S, ‖V i - v‖ ≤ K * s)
    (hX : ∀ i ∈ S, ‖X i - x‖ ≤ T * δ) :
    (S.card : ℝ) ≤ Fintype.card κ * ((8 * K + 2) ^ 2 * (8 * T + 2) ^ 2) := by
  classical
  have hnorm (a : ℝ) (ha : 0 < a) (p q : Plane) :
      ‖a⁻¹ • p - a⁻¹ • q‖ = ‖p - q‖ / a := by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le)]
    ring
  have hcolor (k : κ) : ((S.filter (fun i => col i = k)).card : ℝ) ≤
      (8 * K + 2) ^ 2 * (8 * T + 2) ^ 2 := by
    refine br3_restricted_root_packet_bounds.phase_space_count_le
      (S.filter (fun i => col i = k)) (fun i => s⁻¹ • V i) (fun i => δ⁻¹ • X i)
      ?_ (s⁻¹ • v) (δ⁻¹ • x) hK hT ?_ ?_
    · intro i hi j hj hij
      have hi' := mem_filter.mp hi
      have hj' := mem_filter.mp hj
      simp only [hnorm s hs, hnorm δ hδ]
      rcases hsep i hi'.1 j hj'.1 hij (hi'.2.trans hj'.2.symm) with hv | hx
      · exact Or.inl ((one_le_div hs).mpr hv)
      · exact Or.inr ((one_le_div hδ).mpr hx)
    · intro i hi
      rw [hnorm s hs]
      exact (div_le_iff₀ hs).mpr (hV i (mem_filter.mp hi).1)
    · intro i hi
      rw [hnorm δ hδ]
      exact (div_le_iff₀ hδ).mpr (hX i (mem_filter.mp hi).1)
  calc
    _ = ∑ i ∈ S, (1 : ℝ) := by simp
    _ = ∑ k : κ, ∑ i ∈ S.filter (fun i => col i = k), (1 : ℝ) :=
      (sum_fiberwise S col (fun _ => (1 : ℝ))).symm
    _ ≤ ∑ _k : κ, (8 * K + 2) ^ 2 * (8 * T + 2) ^ 2 := by
      apply sum_le_sum
      intro k _
      simpa only [sum_const, nsmul_eq_mul, mul_one] using hcolor k
    _ = _ := by simp

/-- Earlier sites in one velocity cell whose transported positions lie in a
`T*s` ball have only quadratically many candidates. -/
theorem transported_candidate_count_le {ι κ : Type*} [Fintype κ]
    (S : Finset ι) (V X : ι → Plane) (col : ι → κ) {s K T d : ℝ}
    (hs : 0 < s) (hK : 0 ≤ K) (hT : 1 ≤ T) (hd : |d| ≤ 1)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → col i = col j →
      s ≤ ‖V i - V j‖ ∨ s ≤ ‖X i - X j‖)
    (v x : Plane) (hV : ∀ i ∈ S, ‖V i - v‖ ≤ K * s)
    (hX : ∀ i ∈ S, ‖X i + d • V i - x‖ ≤ T * s) :
    (S.card : ℝ) ≤
      (Fintype.card κ * (8 * K + 2) ^ 2 * (10 + 8 * K) ^ 2) * T ^ 2 := by
  have hx : ∀ i ∈ S, ‖X i - (x - d • v)‖ ≤ (T + K) * s := by
    intro i hi
    have heq : X i - (x - d • v) = (X i + d • V i - x) - d • (V i - v) := by
      rw [smul_sub]
      abel
    rw [heq]
    calc
      _ ≤ ‖X i + d • V i - x‖ + ‖d • (V i - v)‖ := norm_sub_le _ _
      _ = ‖X i + d • V i - x‖ + |d| * ‖V i - v‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ T * s + 1 * (K * s) := by
        exact add_le_add (hX i hi) (mul_le_mul hd (hV i hi) (norm_nonneg _) zero_le_one)
      _ = _ := by ring
  have hc := colored_phase_space_count_le S V X col hs hs hK (by linarith) hsep v (x - d • v) hV hx
  have hr : (8 * (T + K) + 2) ^ 2 ≤ (10 + 8 * K) ^ 2 * T ^ 2 := by
    have hlin : 8 * (T + K) + 2 ≤ (10 + 8 * K) * T := by
      nlinarith [mul_nonneg hK (sub_nonneg.mpr hT)]
    have h := pow_le_pow_left₀ (by linarith : 0 ≤ 8 * (T + K) + 2) hlin 2
    simpa only [mul_pow] using h
  calc
    _ ≤ _ := hc
    _ ≤ _ := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hr
        (mul_nonneg (Nat.cast_nonneg (Fintype.card κ)) (sq_nonneg (8 * K + 2)))

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.Cap
