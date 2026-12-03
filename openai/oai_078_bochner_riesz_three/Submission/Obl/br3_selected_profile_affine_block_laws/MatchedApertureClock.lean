/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/MatchedApertureClock.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, current commit b8e8179.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/MatchedApertureClock.lean. Written in this workspace by x0559 and the authors attributed below.
Original attributions retained below; relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit cad7e04d0ac834b513c8aa681591e54946b0a571.
Source: Submission/Obl/br3_transport_of_cap_bounds/MatchedApertureClock.lean.
Relocated into o080; all previous provenance comments retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.ScalarRepresentatives

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

/-- The actual real depth of a binary clock of level `N`. -/
noncomputable def dyadicClockDepth (ρ : ℝ) (N : ℕ) : ℝ :=
  (N : ℝ) * Real.log 2 / Real.log (1 / ρ)

/- The exact width calculation is adapted from this LOT tree, o080/x0448,
TimeDepth.lean (46fd597623c5), as relocated by o134/x0483. That source
attributes its earlier standardization adapters to x0291 and x0237. -/
lemma dyadicClockDepth_width {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (N : ℕ) :
    ρ ^ dyadicClockDepth ρ N = 1 / (2 : ℝ) ^ N := by
  have hl : Real.log ρ ≠ 0 := (Real.log_neg hρ hρ1).ne
  apply Real.log_injOn_pos (Real.rpow_pos_of_pos hρ _)
    (show (0 : ℝ) < 1 / (2 : ℝ) ^ N by positivity)
  rw [Real.log_rpow hρ]
  simp only [dyadicClockDepth, one_div, Real.log_inv, Real.log_pow]
  field_simp

lemma dyadicClockDepth_nonneg {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (N : ℕ) :
    0 ≤ dyadicClockDepth ρ N :=
  div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num)))
    (Real.log_pos ((one_lt_div hρ).mpr hρ1)).le

/-- The exact binary depth is already a fixed point of the real-depth
clock; no second ceiling changes its level. -/
lemma parameterDepthLevel_dyadicClockDepth {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (N : ℕ) :
    parameterDepthLevel ρ (dyadicClockDepth ρ N) = N := by
  have hell : Real.log (1 / ρ) ≠ 0 := (Real.log_pos ((one_lt_div hρ).mpr hρ1)).ne'
  have h2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  have heq : dyadicClockDepth ρ N * (Real.log (1 / ρ) / Real.log 2) = (N : ℝ) := by
    unfold dyadicClockDepth
    field_simp
  rw [parameterDepthLevel, heq, Nat.ceil_natCast]

/-- The binary clock lies within one logarithmic mesh of the requested
nonnegative real depth. Both inequalities are exact finite statements. -/
lemma dyadicClockDepth_parameter_bounds {ρ v : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (hv : 0 ≤ v) :
    v ≤ dyadicClockDepth ρ (parameterDepthLevel ρ v) ∧
      dyadicClockDepth ρ (parameterDepthLevel ρ v) < v + Real.log 2 / Real.log (1 / ρ) := by
  have hell : 0 < Real.log (1 / ρ) := Real.log_pos ((one_lt_div hρ).mpr hρ1)
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : 0 < Real.log 2 / Real.log (1 / ρ) := div_pos h2 hell
  have heq : v * (Real.log (1 / ρ) / Real.log 2) * (Real.log 2 / Real.log (1 / ρ)) = v := by
    field_simp
  have hlo := mul_le_mul_of_nonneg_right (Nat.le_ceil (v * (Real.log (1 / ρ) / Real.log 2))) hc.le
  have hhi := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one
    (mul_nonneg hv (div_pos hell h2).le)) hc
  rw [heq] at hlo
  rw [add_mul, one_mul, heq] at hhi
  exact ⟨by simpa only [dyadicClockDepth, parameterDepthLevel, mul_div_assoc] using hlo,
    by simpa only [dyadicClockDepth, parameterDepthLevel, mul_div_assoc] using hhi⟩

lemma scalarDepthRepresentative_nonneg (ρ v : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ scalarDepthRepresentative ρ v x := by
  unfold scalarDepthRepresentative scalarDepthBin
  apply div_nonneg
  · exact_mod_cast Int.floor_nonneg.mpr (mul_nonneg (by positivity) hx)
  · positivity

/-- Rounded physical times remain in the original unit time interval. -/
lemma scalarDepthRepresentative_unit (ρ v : ℝ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    scalarDepthRepresentative ρ v x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨scalarDepthRepresentative_nonneg ρ v hx.1,
    (sub_nonneg.mp (scalarDepthRepresentative_error ρ v x).1).trans hx.2⟩

/-- Distinct decoded times are separated by the actual binary mesh. -/
lemma scalarDepthRepresentative_separated (ρ v x y : ℝ)
    (hxy : scalarDepthRepresentative ρ v x ≠ scalarDepthRepresentative ρ v y) :
    1 / (2 : ℝ) ^ parameterDepthLevel ρ v ≤
      |scalarDepthRepresentative ρ v x - scalarDepthRepresentative ρ v y| := by
  have hgrid : scalarDepthBin ρ v x ≠ scalarDepthBin ρ v y := by
    intro h
    exact hxy (by simp only [scalarDepthRepresentative, h])
  have hz : (1 : ℤ) ≤ |scalarDepthBin ρ v x - scalarDepthBin ρ v y| := by
    have hp := abs_pos.mpr (sub_ne_zero.mpr hgrid)
    omega
  have hreal : (1 : ℝ) ≤ |(scalarDepthBin ρ v x : ℝ) - (scalarDepthBin ρ v y : ℝ)| := by
    exact_mod_cast hz
  simp only [scalarDepthRepresentative, ← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ parameterDepthLevel ρ v)]
  exact div_le_div_of_nonneg_right hreal (by positivity)

/-- The requested width exceeds the actual binary width by at most two.
This accounts for the finite position enlargement in matched apertures. -/
lemma requested_width_le_twice_dyadicClockDepth {ρ v : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hv : 0 ≤ v) :
    ρ ^ v ≤ 2 * ρ ^ dyadicClockDepth ρ (parameterDepthLevel ρ v) := by
  have h := one_div_le_one_div_of_le
    (by positivity : (0 : ℝ) < (2 : ℝ) ^ parameterDepthLevel ρ v)
    (parameterDepthLevel_precision_comparison hρ hρ1.le hv).2
  have heq : 1 / (2 * ρ ^ (-v)) = ρ ^ v / 2 := by
    rw [Real.rpow_neg hρ.le]
    field_simp [(Real.rpow_pos_of_pos hρ v).ne']
  rw [heq] at h
  rw [dyadicClockDepth_width hρ hρ1]
  linarith only [h]

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
