/- Adapted from this LOT tree, o068, session x0258, commit 7c29a9b,
   Submission/Obl/br3_reference_modulation_exterior_square_tail/Packing.lean. -/
import Submission.Obl.br3_reference_modulation_exterior_square_tail.Basic
import Submission.Obl.br3_restricted_root_packet_bounds.Packing
import Submission.Obl.br3_restricted_root_packet_bounds.Decay

/-!
# Colored phase-space packing for the exterior modulation tail

The accepted packing theorem for o043 gives quadratic position counts after
rescaling. Here the velocity radius is fixed in physical coordinates, which
costs two further inverse powers of the separation scale.
-/

namespace Submission.Obl.br3_reference_modulation_exterior_square_tail

open Finset
open scoped BigOperators


/-- Physical position counts, with a fixed velocity radius. -/
theorem physical_quadratic_count {ι : Type*} (s : Finset ι) (V X : ι → Plane)
    {ρ S : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hS : 0 ≤ S)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      ρ ≤ ‖V i - V j‖ ∨ ρ ≤ ‖X i - X j‖)
    (hV : ∀ i ∈ s, ‖V i‖ ≤ S) :
    ∀ r : ℝ, 1 ≤ r →
      ((s.filter (fun i => ‖X i‖ ≤ r)).card : ℝ) ≤
        (100 * (8 * S + 2) ^ 2 * ρ⁻¹ ^ 4) * r ^ 2 := by
  classical
  intro r hr
  have hc := Submission.Obl.br3_restricted_root_packet_bounds.quadratic_count_of_scaled_phase_space_separation
    s V X hρ (div_nonneg hS hρ.le) hsep 0 0
    (fun i hi => by simpa only [sub_zero, div_mul_cancel₀ _ hρ.ne'] using hV i hi)
    (r / ρ) ((one_le_div hρ).mpr (hρ1.trans hr))
  simp only [sub_zero, div_le_div_iff_of_pos_right hρ] at hc
  have hsq : (8 * S + 2 * ρ) ^ 2 ≤ (8 * S + 2) ^ 2 := by
    apply pow_le_pow_left₀ (by positivity)
    linarith
  calc
    _ ≤ 100 * (8 * (S / ρ) + 2) ^ 2 * (r / ρ) ^ 2 := hc
    _ = 100 * (8 * S + 2 * ρ) ^ 2 * ρ⁻¹ ^ 4 * r ^ 2 := by
      field_simp
    _ ≤ _ := by gcongr

/-- An arbitrary number of exterior sites has bounded total polynomial
weight, provided every color class is separated. -/
theorem colored_decay_sum {ι : Type*} (s : Finset ι) (V X : ι → Plane)
    {ρ S : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hS : 0 ≤ S)
    {J : ℕ} (col : ι → Fin J)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → col i = col j →
      ρ ≤ ‖V i - V j‖ ∨ ρ ≤ ‖X i - X j‖)
    (hV : ∀ i ∈ s, ‖V i‖ ≤ S) (m : ℕ) :
    ∑ i ∈ s, 1 / (1 + ‖X i‖) ^ (m + 3) ≤
      (800 * (J : ℝ) * (8 * S + 2) ^ 2) * ρ⁻¹ ^ 4 := by
  classical
  have hb (q : Fin J) :
      ∑ i ∈ s.filter (fun i => col i = q), 1 / (1 + ‖X i‖) ^ (m + 3) ≤
        (800 * (8 * S + 2) ^ 2) * ρ⁻¹ ^ 4 := by
    have hc := physical_quadratic_count (s.filter (fun i => col i = q)) V X hρ hρ1 hS
      (fun i hi j hj hij => hsep i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 hij
        ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm))
      (fun i hi => hV i (mem_filter.mp hi).1)
    have hd := Submission.Obl.br3_restricted_root_packet_bounds.sum_one_add_inv_pow_le
      (s.filter (fun i => col i = q)) (fun i => ‖X i‖) (by positivity)
      (fun i _ => norm_nonneg _) hc m
    convert hd using 1
    ring
  calc
    _ = ∑ q : Fin J, ∑ i ∈ s.filter (fun i => col i = q),
        1 / (1 + ‖X i‖) ^ (m + 3) := by
      symm
      exact sum_fiberwise_of_maps_to (fun i _ => mem_univ (col i)) _
    _ ≤ ∑ _q : Fin J, (800 * (8 * S + 2) ^ 2) * ρ⁻¹ ^ 4 :=
      sum_le_sum fun q _ => hb q
    _ = _ := by simp; ring

/-- Squared atom decay of order five gives the required eighth power
of the window scale after summing over a colored family. -/
theorem colored_square_sum_le {ι H : Type*} [NormedAddCommGroup H]
    (s : Finset ι) (V X : ι → Plane) (z : ι → H)
    {ρ S T : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hS : 0 ≤ S) (_hT : 0 ≤ T)
    {J : ℕ} (col : ι → Fin J)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → col i = col j →
      ρ ≤ ‖V i - V j‖ ∨ ρ ≤ ‖X i - X j‖)
    (hV : ∀ i ∈ s, ‖V i‖ ≤ S)
    (hz : ∀ i ∈ s, ‖z i‖ ≤ T * ρ ^ 6 / (1 + ‖X i‖) ^ 5) :
    ∑ i ∈ s, ‖z i‖ ^ 2 ≤
      T ^ 2 * (800 * (J : ℝ) * (8 * S + 2) ^ 2) * ρ ^ 8 := by
  have hb := colored_decay_sum s V X hρ hρ1 hS col hsep hV 7
  calc
    _ ≤ ∑ i ∈ s, (T * ρ ^ 6 / (1 + ‖X i‖) ^ 5) ^ 2 :=
      sum_le_sum fun i hi => pow_le_pow_left₀ (norm_nonneg _) (hz i hi) 2
    _ = (T ^ 2 * ρ ^ 12) * ∑ i ∈ s, 1 / (1 + ‖X i‖) ^ 10 := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      simp only [div_pow, mul_pow, ← pow_mul]
      norm_num
      ring
    _ ≤ (T ^ 2 * ρ ^ 12) *
        ((800 * (J : ℝ) * (8 * S + 2) ^ 2) * ρ⁻¹ ^ 4) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by field_simp

/-- The natural window scale is positive and at most one. -/
theorem window_scale_bounds {lam ρ : ℝ} (hlam : 2 ≤ lam)
    (hρ : ρ = lam ^ (-(1 : ℝ) / 2)) : 0 < ρ ∧ ρ ≤ 1 := by
  rw [hρ]
  constructor
  · exact Real.rpow_pos_of_pos (by linarith) _
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)

/-- The square of the window scale equals the reciprocal frequency. -/
theorem window_scale_sq {lam ρ : ℝ} (hlam : 2 ≤ lam)
    (hρ : ρ = lam ^ (-(1 : ℝ) / 2)) : ρ ^ 2 = lam⁻¹ := by
  rw [hρ, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ lam)]
  norm_num [Real.rpow_neg_one]

/-- Conversion of the physical scale to the frozen frequency power. -/
theorem window_scale_eighth {lam ρ : ℝ} (hlam : 2 ≤ lam)
    (hρ : ρ = lam ^ (-(1 : ℝ) / 2)) : ρ ^ 8 = (lam⁻¹ ^ 2) ^ 2 := by
  rw [show (8 : ℕ) = 2 * 4 by norm_num, pow_mul, window_scale_sq hlam hρ]
  ring

/-- The frequency version, with a constant fixed before the frequency. -/
theorem colored_square_sum_frequency {ι H : Type*} [NormedAddCommGroup H]
    (s : Finset ι) (V X : ι → Plane) (z : ι → H)
    {lam ρ S T : ℝ} (hlam : 2 ≤ lam) (hscale : ρ = lam ^ (-(1 : ℝ) / 2))
    (hS : 0 ≤ S) (hT : 0 ≤ T)
    {J : ℕ} (col : ι → Fin J)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → col i = col j →
      ρ ≤ ‖V i - V j‖ ∨ ρ ≤ ‖X i - X j‖)
    (hV : ∀ i ∈ s, ‖V i‖ ≤ S)
    (hz : ∀ i ∈ s, ‖z i‖ ≤ T * ρ ^ 6 / (1 + ‖X i‖) ^ 5) :
    ∑ i ∈ s, ‖z i‖ ^ 2 ≤
      (T * Real.sqrt (800 * (J : ℝ) * (8 * S + 2) ^ 2) * lam⁻¹ ^ 2) ^ 2 := by
  obtain ⟨hρ, hρ1⟩ := window_scale_bounds hlam hscale
  calc
    _ ≤ T ^ 2 * (800 * (J : ℝ) * (8 * S + 2) ^ 2) * ρ ^ 8 :=
      colored_square_sum_le s V X z hρ hρ1 hS hT col hsep hV hz
    _ = _ := by
      rw [window_scale_eighth hlam hscale, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]

/-- The raw inverse position power from the atom estimate suffices outside
the unit ball. -/
theorem colored_square_sum_frequency_raw {ι H : Type*} [NormedAddCommGroup H]
    (s : Finset ι) (V X : ι → Plane) (z : ι → H)
    {lam ρ S T : ℝ} (hlam : 2 ≤ lam) (hscale : ρ = lam ^ (-(1 : ℝ) / 2))
    (hS : 0 ≤ S) (hT : 0 ≤ T)
    {J : ℕ} (col : ι → Fin J)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → col i = col j →
      ρ ≤ ‖V i - V j‖ ∨ ρ ≤ ‖X i - X j‖)
    (hV : ∀ i ∈ s, ‖V i‖ ≤ S) (hX : ∀ i ∈ s, 1 ≤ ‖X i‖)
    (hz : ∀ i ∈ s, ‖z i‖ ≤ T * ρ ^ 6 / ‖X i‖ ^ 5) :
    ∑ i ∈ s, ‖z i‖ ^ 2 ≤
      (32 * T * Real.sqrt (800 * (J : ℝ) * (8 * S + 2) ^ 2) * lam⁻¹ ^ 2) ^ 2 := by
  have hρ := (window_scale_bounds hlam hscale).1
  apply colored_square_sum_frequency s V X z hlam hscale hS (by positivity) col hsep hV
  intro i hi
  have hXi : 0 < ‖X i‖ := lt_of_lt_of_le zero_lt_one (hX i hi)
  have hp : (1 + ‖X i‖) ^ 5 ≤ 32 * ‖X i‖ ^ 5 := by
    calc
      _ ≤ (2 * ‖X i‖) ^ 5 := pow_le_pow_left₀ (by positivity) (by linarith [hX i hi]) 5
      _ = _ := by ring
  apply (hz i hi).trans
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  calc
    T * ρ ^ 6 * (1 + ‖X i‖) ^ 5 ≤ T * ρ ^ 6 * (32 * ‖X i‖ ^ 5) :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    _ = _ := by ring

end Submission.Obl.br3_reference_modulation_exterior_square_tail
