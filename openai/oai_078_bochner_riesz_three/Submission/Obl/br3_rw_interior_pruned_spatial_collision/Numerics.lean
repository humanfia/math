import Submission.Obl.br3_rw_interior_pruned_spatial_collision.ManyScales

namespace Submission.Obl.br3_rw_interior_pruned_spatial_collision

open Submission.Lib.BR3AffineGain.SamplingCore (exists_small_power)

/-- Uniformly absorb all the dyadic classes and all the tested scales. -/
theorem exists_total_pruning_budget {u v : ℝ} (hgap : 0 < u - 3 * v) :
    ∃ D : ℝ, 0 < D ∧ ∀ ρ : ℝ, 0 < ρ → ρ < D →
      ∀ J : ℕ, 1 ≤ J → (J : ℝ) ≤ ρ ^ (-v) →
      J * ((J : ℝ) * ρ ^ u + J * J * ρ ^ u +
        J * (2 * ρ ^ u + 1 / ρ ^ (-u))) ≤ 1 / 2 := by
  obtain ⟨D, hD, hsmall⟩ := exists_small_power (C := 10) hgap (by norm_num)
  refine ⟨D, hD, ?_⟩
  intro ρ hρ hρD J hJ hJbound
  have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg _
  have hp : 0 ≤ ρ ^ u := Real.rpow_nonneg hρ.le _
  have hJ2 : (J : ℝ) ^ 2 ≤ (J : ℝ) ^ 3 := by
    nlinarith [mul_nonneg hJ0 (by linarith : 0 ≤ (J : ℝ) - 1)]
  have hinv : 1 / ρ ^ (-u) = ρ ^ u := by
    rw [Real.rpow_neg hρ.le, one_div, inv_inv]
  have hJpow : (J : ℝ) ^ 3 ≤ ρ ^ (-(3 * v)) := by
    calc
      _ ≤ (ρ ^ (-v)) ^ 3 := pow_le_pow_left₀ hJ0 hJbound _
      _ = _ := by rw [← Real.rpow_mul_natCast hρ.le]; congr 1; ring
  calc
    _ = (4 * (J : ℝ) ^ 2 + (J : ℝ) ^ 3) * ρ ^ u := by rw [hinv]; ring
    _ ≤ 5 * (J : ℝ) ^ 3 * ρ ^ u := by nlinarith [mul_le_mul_of_nonneg_right hJ2 hp]
    _ ≤ 5 * ρ ^ (-(3 * v)) * ρ ^ u := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJpow (by norm_num)) hp
    _ = 5 * ρ ^ (u - 3 * v) := by rw [mul_assoc, ← Real.rpow_add hρ]; congr 1; ring
    _ ≤ 1 / 2 := by linarith [hsmall ρ hρ hρD]

/-- The original incidence tolerance is chosen after the coarse rate's tolerance.
All coarse scales between `ρ` and `sqrt ρ` obey that rate's own input bound. -/
theorem exists_coarse_pruning_loss {s ηR ε u v : ℝ} (hηR : 0 < ηR)
    (hgap : 2 * ε + 4 * u + 2 * v < ηR / 2) :
    ∃ D : ℝ, 0 < D ∧ ∀ ρ : ℝ, 0 < ρ → ρ < D →
      ∀ (J : ℕ) (a : ℝ), (J : ℝ) ≤ ρ ^ (-v) → 0 < a → a ≤ ρ ^ (1 / 2 : ℝ) →
      288 * ((J : ℝ) * J) *
        ((4 * 3 ^ s * ρ ^ (-ε) * ρ ^ (-ε) / (ρ ^ u * ρ ^ u)) *
          ρ ^ (-u) / ρ ^ u) ≤ (5 * a) ^ (-ηR) := by
  let q := 2 * ε + 4 * u + 2 * v
  obtain ⟨D, hD, hsmall⟩ := exists_small_power
    (t := ηR / 2 - q) (C := 1152 * 3 ^ s * 5 ^ ηR) (by dsimp [q]; linarith)
    (by positivity)
  refine ⟨D, hD, ?_⟩
  intro ρ hρ hρD J a hJ ha haρ
  have heq : (ρ ^ (-ε) * ρ ^ (-ε) / (ρ ^ u * ρ ^ u)) * ρ ^ (-u) / ρ ^ u =
      ρ ^ (-(2 * ε + 4 * u)) := by
    rw [← Real.rpow_add hρ, ← Real.rpow_add hρ, ← Real.rpow_sub hρ,
      ← Real.rpow_add hρ, ← Real.rpow_sub hρ]
    congr 1
    ring
  have hJpow : (J : ℝ) ^ 2 ≤ ρ ^ (-(2 * v)) := by
    calc
      _ ≤ (ρ ^ (-v)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg J) hJ _
      _ = _ := by rw [← Real.rpow_mul_natCast hρ.le]; congr 1; ring
  have hcoeff : 288 * ((J : ℝ) * J) *
      ((4 * 3 ^ s * ρ ^ (-ε) * ρ ^ (-ε) / (ρ ^ u * ρ ^ u)) *
        ρ ^ (-u) / ρ ^ u) ≤ 1152 * 3 ^ s * ρ ^ (-q) := by
    calc
      _ = (1152 * 3 ^ s) * (J : ℝ) ^ 2 *
          ((ρ ^ (-ε) * ρ ^ (-ε) / (ρ ^ u * ρ ^ u)) * ρ ^ (-u) / ρ ^ u) := by ring
      _ ≤ (1152 * 3 ^ s) * ρ ^ (-(2 * v)) * ρ ^ (-(2 * ε + 4 * u)) := by
        rw [heq]
        gcongr
      _ = _ := by rw [mul_assoc, ← Real.rpow_add hρ]; congr 1; dsimp [q]; ring
  have hascale : (5 * a) ^ ηR ≤ 5 ^ ηR * ρ ^ (ηR / 2) := by
    rw [Real.mul_rpow (by norm_num) ha.le]
    gcongr
    calc
      a ^ ηR ≤ (ρ ^ (1 / 2 : ℝ)) ^ ηR := Real.rpow_le_rpow ha.le haρ hηR.le
      _ = ρ ^ (ηR / 2) := by rw [← Real.rpow_mul hρ.le]; congr 1; ring
  have hproduct : (1152 * 3 ^ s * ρ ^ (-q)) * (5 * a) ^ ηR ≤ 1 := by
    calc
      _ ≤ (1152 * 3 ^ s * ρ ^ (-q)) * (5 ^ ηR * ρ ^ (ηR / 2)) := by gcongr
      _ = (1152 * 3 ^ s * 5 ^ ηR) * ρ ^ (ηR / 2 - q) := by
        rw [show ηR / 2 - q = -q + ηR / 2 by ring, Real.rpow_add hρ]
        ring
      _ ≤ 1 := hsmall ρ hρ hρD
  refine hcoeff.trans ?_
  rw [Real.rpow_neg (by positivity : 0 ≤ 5 * a), ← one_div]
  exact (le_div_iff₀ (Real.rpow_pos_of_pos (by positivity) _)).mpr hproduct

/-- The degree threshold is a free output error after the scale grid is fixed. -/
theorem exists_coarse_degree_threshold {t d e ε α u v c : ℝ}
    (hc : 0 < c) (hα : 0 ≤ α) (hgap : 0 < e - u - ε - 2 * v - α) :
    ∃ D : ℝ, 0 < D ∧ ∀ ρ : ℝ, 0 < ρ → ρ < D →
      ∀ (J : ℕ) (a : ℝ), 0 < J → (J : ℝ) ≤ ρ ^ (-v) → ρ ≤ a →
      144 * (9 * ρ ^ (-ε) * a ^ (-d)) <
        (ρ ^ (-e) * a ^ (t - d) / ((J : ℝ) * J)) *
          (c * (5 * a) ^ (-t + α) * ρ ^ u) := by
  let C := c * 5 ^ (-t + α)
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨D, hD, hsmall⟩ := exists_small_power
    (t := e - u - ε - 2 * v - α) (C := 2592 / C) hgap (by positivity)
  refine ⟨D, hD, ?_⟩
  intro ρ hρ hρD J a hJpos hJ hρa
  have ha : 0 < a := hρ.trans_le hρa
  have hJ0 : (0 : ℝ) < J := Nat.cast_pos.mpr hJpos
  have hJpow : (J : ℝ) ^ 2 ≤ ρ ^ (-(2 * v)) := by
    calc
      _ ≤ (ρ ^ (-v)) ^ 2 := pow_le_pow_left₀ hJ0.le hJ _
      _ = _ := by rw [← Real.rpow_mul_natCast hρ.le]; congr 1; ring
  have hascale : a ^ (-α) ≤ ρ ^ (-α) :=
    Real.rpow_le_rpow_of_nonpos hρ hρa (by linarith)
  have hscalar : 1296 * (J : ℝ) ^ 2 * ρ ^ (e - u - ε) * a ^ (-α) < C := by
    calc
      _ ≤ 1296 * ρ ^ (-(2 * v)) * ρ ^ (e - u - ε) * ρ ^ (-α) := by gcongr
      _ = 1296 * ρ ^ (e - u - ε - 2 * v - α) := by
        rw [mul_assoc, ← Real.rpow_add hρ, mul_assoc, ← Real.rpow_add hρ]
        congr 1
        ring
      _ < C := by
        have hh := hsmall ρ hρ hρD
        have hh' := mul_le_mul_of_nonneg_left hh hC.le
        have hc0 : C ≠ 0 := hC.ne'
        field_simp [hc0] at hh'
        nlinarith
  have hrhoe : ρ ^ (-ε) * ρ ^ (e - u) = ρ ^ (e - u - ε) := by
    rw [← Real.rpow_add hρ]; congr 1; ring
  have har : a ^ (-d) * a ^ (d - α) = a ^ (-α) := by
    rw [← Real.rpow_add ha]; congr 1; ring
  have hpow : a ^ (t - d) * a ^ (-t + α) * a ^ (d - α) = 1 := by
    rw [← Real.rpow_add ha, ← Real.rpow_add ha,
      show t - d + (-t + α) + (d - α) = 0 by ring, Real.rpow_zero]
  have hrhop : ρ ^ (-e) * ρ ^ u * ρ ^ (e - u) = 1 := by
    rw [← Real.rpow_add hρ, ← Real.rpow_add hρ,
      show -e + u + (e - u) = 0 by ring, Real.rpow_zero]
  apply (mul_lt_mul_iff_left₀
    (show 0 < (J : ℝ) ^ 2 * ρ ^ (e - u) * a ^ (d - α) by positivity)).mp
  calc
    _ = 1296 * (J : ℝ) ^ 2 *
        (ρ ^ (-ε) * ρ ^ (e - u)) * (a ^ (-d) * a ^ (d - α)) := by ring
    _ < C := by rw [hrhoe, har]; exact hscalar
    _ = ((ρ ^ (-e) * a ^ (t - d) / ((J : ℝ) * J)) *
        (c * (5 * a) ^ (-t + α) * ρ ^ u)) *
          ((J : ℝ) ^ 2 * ρ ^ (e - u) * a ^ (d - α)) := by
      rw [Real.mul_rpow (by norm_num) ha.le]
      calc
        C = C * (ρ ^ (-e) * ρ ^ u * ρ ^ (e - u)) *
            (a ^ (t - d) * a ^ (-t + α) * a ^ (d - α)) := by rw [hrhop, hpow]; ring
        _ = _ := by dsimp [C]; field_simp

end Submission.Obl.br3_rw_interior_pruned_spatial_collision
