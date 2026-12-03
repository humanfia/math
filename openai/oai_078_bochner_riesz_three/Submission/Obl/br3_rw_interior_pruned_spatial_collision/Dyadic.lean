import Submission.Obl.br3_rw_interior_pruned_spatial_collision.Interfaces
import Submission.Obl.br3_rw_interior_pruned_spatial_collision.Numerics
import Submission.Obl.br3_weighted_coefficients_of_unit_populations.CoefficientScales

namespace Submission.Obl.br3_rw_interior_pruned_spatial_collision

open scoped BigOperators

/-- Prune every complementary dyadic split before selecting a collision scale. -/
def DyadicDegreeCap (ρ e d t : ℝ) (P : Finset Plane) (T : Plane → Finset Plane) : Prop :=
  ∀ j : ℕ, (2 : ℝ) ^ j * ρ ^ (1 / 2 : ℝ) ≤ 1 →
    DegreeCap ρ e (ρ ^ (1 / 2 : ℝ) / 2 ^ j) d t P T

theorem DyadicDegreeCap.restrict {ρ e d t : ℝ} {P Q : Finset Plane}
    {T U : Plane → Finset Plane} (h : DyadicDegreeCap ρ e d t P T)
    (hQP : Q ⊆ P) (hU : ∀ x ∈ Q, U x ⊆ T x) : DyadicDegreeCap ρ e d t Q U :=
  fun j hj => (h j hj).restrict hQP hU

/-- The dyadic parameter scale lies between the original scale and its square root. -/
theorem dyadic_scale_bounds {ρ : ℝ} (hρ : 0 < ρ) (j : ℕ)
    (hj : (2 : ℝ) ^ j * ρ ^ (1 / 2 : ℝ) ≤ 1) :
    ρ ≤ ρ ^ (1 / 2 : ℝ) / 2 ^ j ∧
      ρ ^ (1 / 2 : ℝ) / 2 ^ j ≤ ρ ^ (1 / 2 : ℝ) := by
  have hpow : 0 < (2 : ℝ) ^ j := by positivity
  have hpow1 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  have hroot : 0 < ρ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hρ _
  have hsquare : ρ ^ (1 / 2 : ℝ) * ρ ^ (1 / 2 : ℝ) = ρ := by
    rw [← Real.rpow_add hρ]
    norm_num
  constructor
  · rw [le_div_iff₀ hpow]
    have hh := mul_le_mul_of_nonneg_left hj hroot.le
    nlinarith
  · exact div_le_self hroot.le hpow1

/-- One polynomial cutoff contains all tested dyadic splits and costs any prescribed
positive power. This cutoff depends only on `ρ`, before the source is selected. -/
theorem exists_dyadic_pruning_cutoff {v : ℝ} (hv : 0 < v) :
    ∃ D : ℝ, 0 < D ∧ D ≤ 1 / 2 ∧ ∀ ρ : ℝ, 0 < ρ → ρ < D →
      ∃ J : ℕ, 1 ≤ J ∧ ρ ^ (-8 : ℝ) ≤ (2 : ℝ) ^ J ∧
        (J : ℝ) ≤ ρ ^ (-v) ∧
        ∀ j : ℕ, (2 : ℝ) ^ j * ρ ^ (1 / 2 : ℝ) ≤ 1 → j < J := by
  obtain ⟨C, hC, hcutoff⟩ :=
    Submission.Obl.br3_weighted_coefficients_of_unit_populations.Coefficients.exists_dyadic_cutoff_constant
      8 (v / 2) (by norm_num) (by positivity)
  obtain ⟨D₀, hD₀, hsmall⟩ :=
    Submission.Lib.BR3AffineGain.SamplingCore.exists_small_power
      (t := v / 2) (C := C) (by positivity) hC
  refine ⟨min D₀ (1 / 2), lt_min hD₀ (by norm_num), min_le_right _ _, ?_⟩
  intro ρ hρ hρD
  have hρhalf : ρ < 1 / 2 := hρD.trans_le (min_le_right _ _)
  have hρ1 : ρ < 1 := by linarith
  have hlarge : 2 ≤ ρ⁻¹ := by rw [inv_eq_one_div, le_div_iff₀ hρ]; linarith
  obtain ⟨J, hJ, hcut, hcost⟩ := hcutoff ρ⁻¹ hlarge
  have hpowJ : 0 < (2 : ℝ) ^ J := by positivity
  have hcut' : ((2 : ℝ) ^ J)⁻¹ ≤ ρ ^ (8 : ℕ) := by
    convert hcut using 1 <;> norm_num
  have hcut8 : ρ ^ (-8 : ℝ) ≤ (2 : ℝ) ^ J := by
    have hh := (inv_le_comm₀ hpowJ (by positivity : 0 < ρ ^ (8 : ℕ))).mp hcut'
    simpa only [Real.rpow_neg hρ.le, Real.rpow_ofNat] using hh
  have hcost' : ((J : ℝ) + 1) ^ 2 ≤ C * ρ ^ (-(v / 2)) := by
    simpa only [Real.rpow_neg_eq_inv_rpow] using hcost
  have hJcost : (J : ℝ) ≤ C * ρ ^ (-(v / 2)) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) J]
  have hCsmall := hsmall ρ hρ (hρD.trans_le (min_le_left _ _))
  have hJsmall : (J : ℝ) ≤ ρ ^ (-v) := by
    calc
      _ ≤ C * ρ ^ (-(v / 2)) := hJcost
      _ = (C * ρ ^ (v / 2)) * ρ ^ (-v) := by
        rw [mul_assoc, ← Real.rpow_add hρ]
        congr 1
        ring
      _ ≤ ρ ^ (-v) := mul_le_of_le_one_left (Real.rpow_nonneg hρ.le _) hCsmall
  refine ⟨J, hJ, hcut8, hJsmall, ?_⟩
  intro j hj
  have hrpow : ρ ^ (-(1 / 2 : ℝ)) < ρ ^ (-8 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_gt hρ hρ1 (by norm_num)
  have hpowj : (2 : ℝ) ^ j ≤ ρ ^ (-(1 / 2 : ℝ)) := by
    have hh := mul_le_mul_of_nonneg_right hj
      (Real.rpow_nonneg hρ.le (-(1 / 2 : ℝ)))
    have hr : ρ ^ (1 / 2 : ℝ) * ρ ^ (-(1 / 2 : ℝ)) = 1 := by
      rw [← Real.rpow_add hρ, add_neg_cancel, Real.rpow_zero]
    simpa only [mul_assoc, hr, mul_one, one_mul] using hh
  by_contra hn
  have hJj : J ≤ j := Nat.le_of_not_gt hn
  have hpow : (2 : ℝ) ^ J ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hJj
  exact (not_lt_of_ge (hpow.trans hpowj)) (hrpow.trans_le hcut8)

end Submission.Obl.br3_rw_interior_pruned_spatial_collision
