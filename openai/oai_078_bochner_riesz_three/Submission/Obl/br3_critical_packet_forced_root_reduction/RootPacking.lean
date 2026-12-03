/-
Adapted from this LOT tree, obligation o139, session x0504, branch x0504,
commit bb4ed41dae14dc461623b104317f3f4c1eecbcc8, file Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/RootPacking.lean.
Earlier source attribution, where present, is preserved below.
-/

/-
Adapted from this LOT tree, obligation o111, session x0400, branch x0400
at 681a76dccef51c90264f9c2c0e1edfd7169cc3b9, file Submission/Obl/br3_critical_packet_repayment_chains/RootPacking.lean.
The earlier provenance in the source is preserved below.
-/

import Submission.Obl.br3_critical_packet_forced_root_reduction.Systems
import Submission.Obl.br3_restricted_root_packet_bounds.Packing

/-!
The geometric count behind the nearly isotropic coefficient-root bound.
Accepted phase-space packing is applied separately to each separation color.
No lattice structure or canonical choice of packet windows is needed.
-/

namespace Submission.Obl.br3_critical_packet_forced_root_reduction

open scoped BigOperators

theorem colored_phase_space_count
    {I : Type*} {J : ℕ} (s : Finset I) (V X : I → E2) (col : I → Fin J)
    {ρ R : ℝ} (hρ : 0 < ρ) (hR : 0 ≤ R)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → col i = col j →
      ρ ≤ ‖V i - V j‖ ∨ ρ ≤ ‖X i - X j‖)
    (v x : E2) (hV : ∀ i ∈ s, ‖V i - v‖ ≤ R * ρ)
    (hX : ∀ i ∈ s, ‖X i - x‖ ≤ R * ρ) :
    (s.card : ℝ) ≤ (J : ℝ) * (8 * R + 2) ^ 4 := by
  classical
  have hn (p q : E2) : ‖ρ⁻¹ • p - ρ⁻¹ • q‖ = ‖p - q‖ / ρ := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ]
    ring
  have hcolor (c : Fin J) :
      ((s.filter (fun i => col i = c)).card : ℝ) ≤ (8 * R + 2) ^ 4 := by
    have hs : ∀ i ∈ s.filter (fun i => col i = c),
        ∀ j ∈ s.filter (fun j => col j = c), i ≠ j →
        1 ≤ ‖ρ⁻¹ • V i - ρ⁻¹ • V j‖ ∨ 1 ≤ ‖ρ⁻¹ • X i - ρ⁻¹ • X j‖ := by
      intro i hi j hj hij
      obtain ⟨his, hic⟩ := Finset.mem_filter.mp hi
      obtain ⟨hjs, hjc⟩ := Finset.mem_filter.mp hj
      rw [hn, hn]
      rcases hsep i his j hjs hij (hic.trans hjc.symm) with h | h
      · exact Or.inl ((one_le_div hρ).mpr h)
      · exact Or.inr ((one_le_div hρ).mpr h)
    have hv : ∀ i ∈ s.filter (fun i => col i = c), ‖ρ⁻¹ • V i - ρ⁻¹ • v‖ ≤ R := by
      intro i hi
      rw [hn]
      exact (div_le_iff₀ hρ).mpr (hV i (Finset.mem_filter.mp hi).1)
    have hx : ∀ i ∈ s.filter (fun i => col i = c), ‖ρ⁻¹ • X i - ρ⁻¹ • x‖ ≤ R := by
      intro i hi
      rw [hn]
      exact (div_le_iff₀ hρ).mpr (hX i (Finset.mem_filter.mp hi).1)
    have hcount := Submission.Obl.br3_restricted_root_packet_bounds.phase_space_count_le
      (s.filter (fun i => col i = c)) (fun i => ρ⁻¹ • V i) (fun i => ρ⁻¹ • X i)
      hs (ρ⁻¹ • v) (ρ⁻¹ • x) hR hR hv hx
    convert hcount using 1 <;> ring
  have hcards := Finset.card_eq_sum_card_fiberwise
    (s := s) (t := Finset.univ) (f := col) (fun _ _ => Finset.mem_univ _)
  calc
    (s.card : ℝ) = ∑ c : Fin J, ((s.filter (fun i => col i = c)).card : ℝ) := by
      exact_mod_cast hcards
    _ ≤ ∑ _c : Fin J, (8 * R + 2) ^ 4 := Finset.sum_le_sum fun c _ => hcolor c
    _ = _ := by simp

/-- A rectangle whose two half-widths are at most `w` lies in the ball of
radius `2w`. This estimate is independent of the real isometry frame. -/
theorem norm_sub_le_two_mul_of_inRect
    (U : E2 →ₗᵢ[ℝ] E2) (z v : E2) {w w₀ w₁ : ℝ} (hw : 0 ≤ w)
    (hw₀ : w₀ ≤ w) (hw₁ : w₁ ≤ w) (hrect : InRect U z w₀ w₁ v) :
    ‖v - z‖ ≤ 2 * w := by
  have h0 : |(U (v - z)) 0| ≤ w := hrect.1.trans hw₀
  have h1 : |(U (v - z)) 1| ≤ w := hrect.2.trans hw₁
  have h0sq : (U (v - z) 0) ^ 2 ≤ w ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hw).mpr h0
  have h1sq : (U (v - z) 1) ^ 2 ≤ w ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hw).mpr h1
  have hnorm : ‖U (v - z)‖ ^ 2 = (U (v - z) 0) ^ 2 + (U (v - z) 1) ^ 2 := by
    simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  rw [U.norm_map] at hnorm
  nlinarith [norm_nonneg (v - z), sq_nonneg w]

/-- A source family separated at depth `v` has at most
`18^4 J e^(-4α)` atoms inside any root rectangle with `b ≥ v-α`.
Both columns are tested in the actual common isometry frame. -/
theorem near_isotropic_root_count
    {I : Type*} {J : ℕ} (s : Finset I) (V X : I → E2) (col : I → Fin J)
    {e v α b a : ℝ} (he : 0 < e) (he1 : e < 1) (hα : 0 ≤ α)
    (hb : v - α ≤ b) (hba : b ≤ a)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → col i = col j →
      e ^ v ≤ ‖V i - V j‖ ∨ e ^ v ≤ ‖X i - X j‖)
    (U : E2 →ₗᵢ[ℝ] E2) (z w : E2)
    (hV : ∀ i ∈ s, InRect U z (e ^ b) (e ^ a) (V i))
    (hX : ∀ i ∈ s, InRect U w (e ^ b) (e ^ a) (X i)) :
    (s.card : ℝ) ≤ (18 ^ 4 * (J : ℝ)) * e ^ (-4 * α) := by
  have hsmall : e ^ b ≤ e ^ (v - α) :=
    Real.rpow_le_rpow_of_exponent_ge he he1.le hb
  have hlarge : e ^ a ≤ e ^ (v - α) :=
    Real.rpow_le_rpow_of_exponent_ge he he1.le (hb.trans hba)
  have hR : 0 ≤ 2 * e ^ (-α) := by positivity
  have hscale : (2 * e ^ (-α)) * e ^ v = 2 * e ^ (v - α) := by
    rw [mul_assoc, ← Real.rpow_add he]
    congr 2
    ring
  have hVball (i : I) (hi : i ∈ s) : ‖V i - z‖ ≤ (2 * e ^ (-α)) * e ^ v := by
    rw [hscale]
    exact norm_sub_le_two_mul_of_inRect U z (V i)
      (Real.rpow_pos_of_pos he _).le hsmall hlarge (hV i hi)
  have hXball (i : I) (hi : i ∈ s) : ‖X i - w‖ ≤ (2 * e ^ (-α)) * e ^ v := by
    rw [hscale]
    exact norm_sub_le_two_mul_of_inRect U w (X i)
      (Real.rpow_pos_of_pos he _).le hsmall hlarge (hX i hi)
  have hcount := colored_phase_space_count s V X col
    (Real.rpow_pos_of_pos he v) hR hsep z w hVball hXball
  have hu : 1 ≤ e ^ (-α) := by
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_ge he he1.le (show -α ≤ 0 by linarith)
  have hbase : 8 * (2 * e ^ (-α)) + 2 ≤ 18 * e ^ (-α) := by linarith
  have hpow := pow_le_pow_left₀ (show 0 ≤ 8 * (2 * e ^ (-α)) + 2 by positivity) hbase 4
  have hrpow : (e ^ (-α)) ^ 4 = e ^ (-4 * α) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul he.le]
    congr 1
    norm_num
    ring
  have hfinal := mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg J)
  rw [mul_pow, hrpow] at hfinal
  calc
    _ ≤ (J : ℝ) * (8 * (2 * e ^ (-α)) + 2) ^ 4 := hcount
    _ ≤ (J : ℝ) * (18 ^ 4 * e ^ (-4 * α)) := hfinal
    _ = _ := by ring

end Submission.Obl.br3_critical_packet_forced_root_reduction
