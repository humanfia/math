import Mathlib

namespace Submission.Obl.k4_subcritical_endpoint_native_pairing

open MeasureTheory Set

theorem exists_matching_loss {s ε η : ℝ} (hs : 0 < s) (hε : 0 < ε) (hη : 0 < η) :
    ∃ ζ : ℝ, 0 < ζ ∧ ζ ≤ s / 1000 ∧ ζ ≤ ε / 1000 ∧ ζ ≤ η * ε / 1000 := by
  refine ⟨min (s / 1000) (min (ε / 1000) (η * ε / 1000)), ?_, min_le_left _ _,
    (min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _)⟩
  exact lt_min (by positivity) (lt_min (by positivity) (by positivity))

theorem matching_decay_margin {ε η ζ : ℝ} (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hζε : ζ ≤ ε / 1000) (hζη : ζ ≤ η * ε / 1000) :
    25 * ζ - η * (ε / 4 - 2 * ζ) ≤ -5 * ζ := by
  have hh := mul_le_mul_of_nonneg_left hζε hη
  nlinarith [mul_nonneg hη hε]

theorem matching_scale_ratio {N a ε ζ : ℝ} (hN : 0 < N) (ha : 0 < a) :
    (N ^ (ε / 4) * a) / (N ^ (2 * ζ) * a) = N ^ (ε / 4 - 2 * ζ) := by
  rw [Real.rpow_sub hN]
  field_simp

/-- Both terms in one application of finite comparison have a fifth-loss
power bound after summing their original references. -/
theorem matching_deletion_bound {N ε η ζ B : ℝ} (hN : 1 ≤ N)
    (hε : 0 ≤ ε) (hη : 0 ≤ η) (hζε : ζ ≤ ε / 1000)
    (hζη : ζ ≤ η * ε / 1000) (_hB : 0 ≤ B) (hBup : B ≤ N ^ (5 * ζ)) :
    (N ^ (-(10 * ζ)) + N ^ (20 * ζ) *
      (N ^ (ε / 4 - 2 * ζ)) ^ (-η)) * B ≤ 2 * N ^ (-5 * ζ) := by
  have hNp : 0 < N := zero_lt_one.trans_le hN
  have hfactor : 0 ≤ N ^ (-(10 * ζ)) + N ^ (20 * ζ) *
      (N ^ (ε / 4 - 2 * ζ)) ^ (-η) := by positivity
  calc
    _ ≤ (N ^ (-(10 * ζ)) + N ^ (20 * ζ) *
        (N ^ (ε / 4 - 2 * ζ)) ^ (-η)) * N ^ (5 * ζ) :=
      mul_le_mul_of_nonneg_left hBup hfactor
    _ = N ^ (-5 * ζ) + N ^ (25 * ζ - η * (ε / 4 - 2 * ζ)) := by
      rw [add_mul, ← Real.rpow_mul hNp.le, mul_assoc,
        ← Real.rpow_add hNp, ← Real.rpow_add hNp, ← Real.rpow_add hNp]
      congr 1 <;> congr 1 <;> ring
    _ ≤ N ^ (-5 * ζ) + N ^ (-5 * ζ) := add_le_add le_rfl
      (Real.rpow_le_rpow_of_exponent_le hN (matching_decay_margin hε hη hζε hζη))
    _ = _ := by ring

theorem matching_deletion_bound_ennreal {N ε η ζ : ℝ} {B : ENNReal}
    (hN : 1 ≤ N) (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hζε : ζ ≤ ε / 1000) (hζη : ζ ≤ η * ε / 1000)
    (hB : B ≤ ENNReal.ofReal (N ^ (5 * ζ))) :
    (ENNReal.ofReal ((N ^ (10 * ζ))⁻¹) +
      ENNReal.ofReal (N ^ (20 * ζ) * (N ^ (ε / 4 - 2 * ζ)) ^ (-η))) * B ≤
      ENNReal.ofReal (2 * N ^ (-5 * ζ)) := by
  have hN0 : 0 ≤ N := zero_le_one.trans hN
  apply (mul_le_mul' le_rfl hB).trans
  rw [← Real.rpow_neg hN0, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal
    (matching_deletion_bound hN hε hη hζε hζη (Real.rpow_nonneg hN0 _) le_rfl)

theorem matching_list_exponent {ε d ζ : ℝ} (hε : 0 ≤ ε) (hd : d ≤ 1)
    (hζε : ζ ≤ ε / 1000) : 11 * ζ + d * (ε / 4 - 2 * ζ) ≤ ε / 2 := by
  have hr : 0 ≤ ε / 4 - 2 * ζ := by linarith
  have hh := mul_le_mul_of_nonneg_right hd hr
  nlinarith

theorem matching_list_bound {N ε d ζ : ℝ} (hN : 1 ≤ N) (hε : 0 ≤ ε) (hd : d ≤ 1)
    (hζε : ζ ≤ ε / 1000) (hC : (2000000 : ℝ) * 5120 ≤ N ^ (ε / 2)) :
    2000000 * N ^ (10 * ζ) * N ^ ζ *
      (5120 * N ^ (ε / 4 - 2 * ζ)) ^ d ≤ N ^ ε := by
  have hNp : 0 < N := zero_lt_one.trans_le hN
  have h5120 : (5120 : ℝ) ^ d ≤ 5120 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 5120) hd
  calc
    _ = (2000000 * (5120 : ℝ) ^ d) * N ^ (11 * ζ + d * (ε / 4 - 2 * ζ)) := by
      rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hNp.le _),
        ← Real.rpow_mul hNp.le]
      rw [show 11 * ζ + d * (ε / 4 - 2 * ζ) =
        10 * ζ + ζ + (ε / 4 - 2 * ζ) * d by ring,
        Real.rpow_add hNp, Real.rpow_add hNp]
      ring
    _ ≤ (2000000 * 5120) * N ^ (ε / 2) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left h5120 (by norm_num)
      · exact Real.rpow_le_rpow_of_exponent_le hN (matching_list_exponent hε hd hζε)
      · positivity
      · positivity
    _ ≤ N ^ (ε / 2) * N ^ (ε / 2) := mul_le_mul_of_nonneg_right hC (by positivity)
    _ = N ^ ε := by rw [← Real.rpow_add hNp]; congr 1; ring

/-- The reference-budget deletion from two calls fits strictly below the
original source floor, with a spare positive power for the final law. -/
theorem matching_source_gap {N ζ : ℝ} (hN : 0 < N) (hfour : 4 ≤ N ^ ζ) :
    N ^ (-(2 * ζ)) + 4 * N ^ (-5 * ζ) ≤ N ^ (-ζ) := by
  let X := N ^ ζ
  have hX : 4 ≤ X := hfour
  have hX1 : 1 ≤ X := by linarith
  have hX3 : 4 ≤ X ^ 3 := hX.trans (by
    simpa using pow_le_pow_right₀ hX1 (show (1 : ℕ) ≤ 3 by norm_num))
  have hpoly : X ^ 3 + 4 ≤ X ^ 4 := by
    calc
      _ ≤ 2 * X ^ 3 := by linarith
      _ ≤ X * X ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
  have h3 : N ^ (3 * ζ) = X ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]
    congr 1
    norm_num
    ring
  have h4 : N ^ (4 * ζ) = X ^ 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]
    congr 1
    norm_num
    ring
  apply (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos hN (5 * ζ))).mp
  simp only [mul_comm (N ^ (5 * ζ))]
  calc
    (N ^ (-(2 * ζ)) + 4 * N ^ (-5 * ζ)) * N ^ (5 * ζ) = N ^ (3 * ζ) + 4 := by
      rw [add_mul, mul_assoc, ← Real.rpow_add hN, ← Real.rpow_add hN]
      congr 1
      · congr 1
        ring
      · rw [show -5 * ζ + 5 * ζ = 0 by ring, Real.rpow_zero, mul_one]
    _ ≤ N ^ (4 * ζ) := by rw [h3, h4]; exact hpoly
    _ = N ^ (-ζ) * N ^ (5 * ζ) := by
      rw [← Real.rpow_add hN]
      congr 1
      ring

theorem matching_retained_mass_floor {Ω : Type*} [MeasurableSpace Ω]
    (μ σ : Measure Ω) {N ζ : ℝ} (hN : 0 < N) (hfour : 4 ≤ N ^ ζ)
    (hmass : ENNReal.ofReal (N ^ (-ζ)) ≤ μ univ)
    (hloss : μ univ ≤ σ univ + ENNReal.ofReal (4 * N ^ (-5 * ζ))) :
    ENNReal.ofReal (N ^ (-(2 * ζ))) ≤ σ univ := by
  have hgap : ENNReal.ofReal (N ^ (-(2 * ζ))) + ENNReal.ofReal (4 * N ^ (-5 * ζ)) ≤
      ENNReal.ofReal (N ^ (-ζ)) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (matching_source_gap hN hfour)
  exact ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top
    (hgap.trans (hmass.trans hloss))

/-- Original-reference pruning fits strictly inside either retained source
floor used in the two-depth construction. -/
theorem matching_reference_mass_room {N ζ : ℝ} {B m : ENNReal}
    (hN : 1 < N) (hζ : 0 < ζ)
    (hB : B ≤ ENNReal.ofReal (N ^ (5 * ζ)))
    (hm : ENNReal.ofReal (N ^ (-(2 * ζ))) ≤ m) :
    ENNReal.ofReal ((N ^ (10 * ζ))⁻¹) * B < m := by
  have hNp : 0 < N := zero_lt_one.trans hN
  have hprod : ENNReal.ofReal ((N ^ (10 * ζ))⁻¹) *
      ENNReal.ofReal (N ^ (5 * ζ)) = ENNReal.ofReal (N ^ (-5 * ζ)) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_neg hNp.le,
      ← Real.rpow_add hNp]
    congr 1
    congr 1
    ring
  have hstrict : ENNReal.ofReal (N ^ (-5 * ζ)) <
      ENNReal.ofReal (N ^ (-(2 * ζ))) := by
    apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
    exact Real.rpow_lt_rpow_of_exponent_lt hN (by linarith)
  exact (mul_le_mul' le_rfl hB).trans_lt (hprod ▸ hstrict.trans_le hm)

end Submission.Obl.k4_subcritical_endpoint_native_pairing
