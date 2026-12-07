/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/ScalarClock.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 2cc909a2784f1fc0eb6d9171ffb7fd49bfd2b3a0.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/ScalarClock.lean. Written in this workspace by x0559; original attributions retained below.
Relocated to o134 by x0483; imports and namespace changed to this obligation.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit 498fcf6cac4ae18827cb8f6d7c6ad88edd726f24.
Source: Submission/Obl/br3_transport_of_cap_bounds/ScalarClock.lean.
Relocated into o080; original provenance comments retained.
-/

import Mathlib

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open scoped BigOperators

/-- The dyadic level of a real precision depth, fixed once for all tests. -/
noncomputable def parameterDepthLevel (ρ d : ℝ) : ℕ :=
  ⌈d * (Real.log (1 / ρ) / Real.log 2)⌉₊

lemma parameterDepthLevel_mono {ρ a b : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hab : a ≤ b) : parameterDepthLevel ρ a ≤ parameterDepthLevel ρ b := by
  apply Nat.ceil_mono
  exact mul_le_mul_of_nonneg_right hab (div_nonneg
    (Real.log_nonneg ((one_le_div hρ).mpr hρ1)) (Real.log_nonneg (by norm_num)))

lemma parameterDepthLevel_gap_bound {ρ a b : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (ha : 0 ≤ a) (hab : a ≤ b) :
    ((parameterDepthLevel ρ b - parameterDepthLevel ρ a : ℕ) : ℝ) ≤
      (b - a) * (Real.log (1 / ρ) / Real.log 2) + 1 := by
  have hell : 0 ≤ Real.log (1 / ρ) / Real.log 2 :=
    div_nonneg (Real.log_nonneg ((one_le_div hρ).mpr hρ1))
      (Real.log_nonneg (by norm_num))
  have hb : 0 ≤ b := ha.trans hab
  have hceilb := Nat.ceil_lt_add_one (mul_nonneg hb hell)
  have hceila : a * (Real.log (1 / ρ) / Real.log 2) ≤
      (parameterDepthLevel ρ a : ℝ) := Nat.le_ceil _
  rw [Nat.cast_sub (parameterDepthLevel_mono hρ hρ1 hab)]
  change (⌈b * (Real.log (1 / ρ) / Real.log 2)⌉₊ : ℝ) -
      (⌈a * (Real.log (1 / ρ) / Real.log 2)⌉₊ : ℝ) ≤ _
  dsimp only [parameterDepthLevel] at hceila
  linarith

lemma parameterDepthLevel_scale_bound {ρ a b : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (ha : 0 ≤ a) (hab : a ≤ b) :
    (2 : ℝ) ^ (parameterDepthLevel ρ b - parameterDepthLevel ρ a) ≤
      2 * ρ ^ (-(b - a)) := by
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hexp : Real.log 2 * ((b - a) * (Real.log (1 / ρ) / Real.log 2) + 1) =
      Real.log 2 + Real.log ρ * (-(b - a)) := by
    rw [one_div, Real.log_inv]
    field_simp [hlog2]
    ring
  have heq : (2 : ℝ) ^ ((b - a) * (Real.log (1 / ρ) / Real.log 2) + 1) =
      2 * ρ ^ (-(b - a)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      Real.rpow_def_of_pos hρ, hexp, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  calc
    _ = (2 : ℝ) ^ ((parameterDepthLevel ρ b - parameterDepthLevel ρ a : ℕ) : ℝ) :=
      (Real.rpow_natCast _ _).symm
    _ ≤ (2 : ℝ) ^ ((b - a) * (Real.log (1 / ρ) / Real.log 2) + 1) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (parameterDepthLevel_gap_bound hρ hρ1 ha hab)
    _ = _ := heq

lemma parameterDepthLevel_zero (ρ : ℝ) : parameterDepthLevel ρ 0 = 0 := by
  simp [parameterDepthLevel]

/-- The dyadic mesh is between one half and one times the requested mesh. -/
lemma parameterDepthLevel_precision_comparison {ρ d : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hd : 0 ≤ d) :
    ρ ^ (-d) ≤ (2 : ℝ) ^ parameterDepthLevel ρ d ∧
      (2 : ℝ) ^ parameterDepthLevel ρ d ≤ 2 * ρ ^ (-d) := by
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have heq : (2 : ℝ) ^ (d * (Real.log (1 / ρ) / Real.log 2)) = ρ ^ (-d) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos hρ]
    congr 1
    rw [one_div, Real.log_inv]
    field_simp [hlog2]
  constructor
  · rw [← heq, ← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    exact Nat.le_ceil _
  · simpa only [parameterDepthLevel_zero, Nat.sub_zero, sub_zero] using
      parameterDepthLevel_scale_bound hρ hρ1 (by norm_num : (0 : ℝ) ≤ 0) hd

end Submission.Obl.br3_selected_profile_affine_block_laws
