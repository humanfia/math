/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/ScalarPrefixes.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 2cc909a2784f1fc0eb6d9171ffb7fd49bfd2b3a0.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/ScalarPrefixes.lean. Written in this workspace by x0559; original attributions retained below.
Relocated to o134 by x0483; imports and namespace changed to this obligation.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit 498fcf6cac4ae18827cb8f6d7c6ad88edd726f24.
Source: Submission/Obl/br3_transport_of_cap_bounds/ScalarPrefixes.lean.
Relocated into o080; original provenance comments retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.ScalarClock

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open scoped BigOperators

/-- One scalar coordinate in the same exact real-depth dyadic tree. -/
noncomputable def scalarDepthBin (ρ d x : ℝ) : ℤ :=
  ⌊(2 : ℝ) ^ parameterDepthLevel ρ d * x⌋

lemma scalarDepthBin_div {ρ a b : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hab : a ≤ b) (x : ℝ) :
    scalarDepthBin ρ b x / ((2 ^ (parameterDepthLevel ρ b - parameterDepthLevel ρ a) : ℕ) : ℤ) =
      scalarDepthBin ρ a x := by
  let k := parameterDepthLevel ρ a
  let l := parameterDepthLevel ρ b
  have hkl : k ≤ l := parameterDepthLevel_mono hρ hρ1 hab
  have hp : (2 : ℝ) ^ l = ((2 ^ (l - k) : ℕ) : ℝ) * (2 : ℝ) ^ k := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_add, Nat.sub_add_cancel hkl]
  change ⌊(2 : ℝ) ^ l * x⌋ / ((2 ^ (l - k) : ℕ) : ℤ) = ⌊(2 : ℝ) ^ k * x⌋
  rw [hp, mul_assoc]
  exact Int.natCast_mul_floor_div_cancel (n := 2 ^ (l - k)) (by positivity) _

lemma scalarDepthBin_nesting {ρ a b x y : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hab : a ≤ b) (h : scalarDepthBin ρ b x = scalarDepthBin ρ b y) :
    scalarDepthBin ρ a x = scalarDepthBin ρ a y := by
  rw [← scalarDepthBin_div hρ hρ1 hab x, ← scalarDepthBin_div hρ hρ1 hab y, h]

lemma scalarDepthBin_children_card_le {α : Type*} (E : Finset α) (f : α → ℝ)
    {ρ a b : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hab : a ≤ b) (q : ℤ) :
    ((E.filter (fun ω => scalarDepthBin ρ a (f ω) = q)).image
      (fun ω => scalarDepthBin ρ b (f ω))).card ≤
      2 ^ (parameterDepthLevel ρ b - parameterDepthLevel ρ a) := by
  classical
  let N : ℕ := 2 ^ (parameterDepthLevel ρ b - parameterDepthLevel ρ a)
  have hN : 0 < (N : ℤ) := by dsimp only [N]; positivity
  have hsub : (E.filter (fun ω => scalarDepthBin ρ a (f ω) = q)).image
      (fun ω => scalarDepthBin ρ b (f ω)) ⊆ Finset.Ico ((N : ℤ) * q) ((N : ℤ) * q + N) := by
    intro z hz
    obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hz
    have hdiv : scalarDepthBin ρ b (f ω) / N = q :=
      (scalarDepthBin_div hρ hρ1 hab (f ω)).trans (Finset.mem_filter.mp hω).2
    have hlo := Int.ediv_mul_le (scalarDepthBin ρ b (f ω)) hN.ne'
    have hhi := Int.emod_lt_of_pos (scalarDepthBin ρ b (f ω)) hN
    have hsum := Int.emod_add_mul_ediv (scalarDepthBin ρ b (f ω)) (N : ℤ)
    rw [hdiv] at hlo hsum
    exact Finset.mem_Ico.mpr ⟨by nlinarith, by nlinarith⟩
  calc
    _ ≤ (Finset.Ico ((N : ℤ) * q) ((N : ℤ) * q + N)).card := Finset.card_le_card hsub
    _ = N := by simp only [Int.card_Ico, add_sub_cancel_left, Int.toNat_natCast]

/-- Clamping negative depths to level zero preserves the same increment
capacity; no nonnegative-depth assumption is needed in this version. -/
lemma parameterDepthLevel_gap_bound_all {ρ a b : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hab : a ≤ b) :
    ((parameterDepthLevel ρ b - parameterDepthLevel ρ a : ℕ) : ℝ) ≤
      (b - a) * (Real.log (1 / ρ) / Real.log 2) + 1 := by
  have hell : 0 ≤ Real.log (1 / ρ) / Real.log 2 :=
    div_nonneg (Real.log_nonneg ((one_le_div hρ).mpr hρ1))
      (Real.log_nonneg (by norm_num))
  by_cases ha : 0 ≤ a
  · exact parameterDepthLevel_gap_bound hρ hρ1 ha hab
  have hlevela : parameterDepthLevel ρ a = 0 := by
    apply Nat.ceil_eq_zero.mpr
    exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge ha) hell
  by_cases hb : 0 ≤ b
  · have hh := parameterDepthLevel_gap_bound hρ hρ1 (by norm_num : (0 : ℝ) ≤ 0) hb
    rw [parameterDepthLevel_zero, Nat.sub_zero, sub_zero] at hh
    rw [hlevela, Nat.sub_zero]
    have hcomp : b * (Real.log (1 / ρ) / Real.log 2) ≤
        (b - a) * (Real.log (1 / ρ) / Real.log 2) := by
      exact mul_le_mul_of_nonneg_right (by linarith) hell
    linarith
  · have hlevelb : parameterDepthLevel ρ b = 0 := by
      apply Nat.ceil_eq_zero.mpr
      exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hb) hell
    rw [hlevelb, Nat.zero_sub, Nat.cast_zero]
    have hh : 0 ≤ (b - a) * (Real.log (1 / ρ) / Real.log 2) :=
      mul_nonneg (sub_nonneg.mpr hab) hell
    linarith

lemma scalarDepthBin_log_capacity {ρ a b : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hab : a ≤ b) :
    Real.log ((2 ^ (parameterDepthLevel ρ b - parameterDepthLevel ρ a) : ℕ) : ℝ) ≤
      (b - a) * Real.log (1 / ρ) + Real.log 2 := by
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  calc
    _ ≤ ((b - a) * (Real.log (1 / ρ) / Real.log 2) + 1) * Real.log 2 :=
      mul_le_mul_of_nonneg_right (parameterDepthLevel_gap_bound_all hρ hρ1 hab) hlog.le
    _ = _ := by field_simp [hlog.ne']

end Submission.Obl.br3_selected_profile_affine_block_laws
