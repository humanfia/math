import Submission.Obl.br3_restricted_root_packet_bounds.Packing
import Submission.Obl.br3_restricted_root_packet_bounds.Decay
import Submission.Lib.BR3Packet.Bessel

namespace Submission.Obl.br3_restricted_root_packet_bounds

open Finset
open scoped BigOperators

/-- A uniformly bounded velocity region supplies the two-dimensional
count needed to sum a spatial decay kernel. -/
theorem sum_phase_space_decay_le {ι : Type*} (s : Finset ι) (V X : ι → Plane)
    {ρ K : ℝ} (hρ : 0 < ρ) (hK : 0 ≤ K)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      ρ ≤ ‖V i - V j‖ ∨ ρ ≤ ‖X i - X j‖)
    (v x : Plane) (hV : ∀ i ∈ s, ‖V i - v‖ ≤ K * ρ) (m : ℕ) :
    ∑ i ∈ s, 1 / (1 + ‖X i - x‖ / ρ) ^ (m + 3) ≤
      800 * (8 * K + 2) ^ 2 := by
  have hc := quadratic_count_of_scaled_phase_space_separation s V X hρ hK hsep v x hV
  have hb := sum_one_add_inv_pow_le s (fun i => ‖X i - x‖ / ρ)
    (K := 100 * (8 * K + 2) ^ 2) (by positivity)
    (fun i _ => div_nonneg (norm_nonneg _) hρ.le) hc m
  convert hb using 1 <;> ring

/-- Polynomial Gram decay sums uniformly on arbitrary separated sites,
with no assumption that those sites lie on a lattice. -/
theorem gram_row_bound_of_separation {ι H : Type*} [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (V X : ι → Plane) (g : ι → H) {ρ K D : ℝ}
    (hρ : 0 < ρ) (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hsep : ∀ i j, i ≠ j → ρ ≤ ‖V i - V j‖ ∨ ρ ≤ ‖X i - X j‖)
    (m : ℕ)
    (hgram : ∀ i j, ‖inner ℂ (g i) (g j)‖ ≤
      if ‖V i - V j‖ ≤ K * ρ then
        D / (1 + ‖X i - X j‖ / ρ) ^ (m + 3) else 0) :
    ∀ i, ∑ j, ‖inner ℂ (g i) (g j)‖ ≤ D * (800 * (8 * K + 2) ^ 2) := by
  classical
  intro i
  let s : Finset ι := univ.filter (fun j => ‖V i - V j‖ ≤ K * ρ)
  have hs : ∀ j ∈ s, ‖V j - V i‖ ≤ K * ρ := by
    intro j hj
    rw [norm_sub_rev]
    exact (mem_filter.mp hj).2
  calc
    _ ≤ ∑ j, if ‖V i - V j‖ ≤ K * ρ then
        D / (1 + ‖X i - X j‖ / ρ) ^ (m + 3) else 0 :=
      sum_le_sum fun j _ => hgram i j
    _ = D * ∑ j ∈ s, 1 / (1 + ‖X j - X i‖ / ρ) ^ (m + 3) := by
      rw [← sum_filter]
      simp only [s, norm_sub_rev (X i), div_eq_mul_inv, one_mul, mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sum_phase_space_decay_le s V X hρ hK
        (fun k _ l _ hkl => hsep k l hkl) (V i) (X i) hs m) hD

/-- Bessel follows from the analytic Gram estimate once phase-space
separation has been checked. -/
theorem analysis_bessel_of_separation {ι H : Type*} [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (V X : ι → Plane) (g : ι → H) {ρ K D : ℝ}
    (hρ : 0 < ρ) (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hsep : ∀ i j, i ≠ j → ρ ≤ ‖V i - V j‖ ∨ ρ ≤ ‖X i - X j‖)
    (m : ℕ)
    (hgram : ∀ i j, ‖inner ℂ (g i) (g j)‖ ≤
      if ‖V i - V j‖ ≤ K * ρ then
        D / (1 + ‖X i - X j‖ / ρ) ^ (m + 3) else 0) (f : H) :
    (∑ i, ‖inner ℂ (g i) f‖ ^ 2) ≤ D * (800 * (8 * K + 2) ^ 2) * ‖f‖ ^ 2 := by
  exact Submission.Lib.BR3Packet.packet_analysis_bessel g (by positivity)
    (gram_row_bound_of_separation V X g hρ hK hD hsep m hgram) f

end Submission.Obl.br3_restricted_root_packet_bounds
