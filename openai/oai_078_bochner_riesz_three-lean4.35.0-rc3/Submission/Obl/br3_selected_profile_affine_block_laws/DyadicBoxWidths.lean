/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/DyadicBoxWidths.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, current commit b8e8179.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/DyadicBoxWidths.lean. Written in this workspace by x0559 and the authors attributed below.
Original attributions retained below; relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit cad7e04d0ac834b513c8aa681591e54946b0a571.
Source: Submission/Obl/br3_transport_of_cap_bounds/DyadicBoxWidths.lean.
Relocated into o080; all previous provenance comments retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.MixedFrames

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

/-- The clamped dyadic side length is comparable to the requested side
length after clamping the depth at zero. The constants are uniform over
negative depths as well as positive depths. -/
lemma dyadic_width_bounds {ρ d : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ρ ^ (max d 0) / 2 ≤ ((2 : ℝ) ^ parameterDepthLevel ρ d)⁻¹ ∧
      ((2 : ℝ) ^ parameterDepthLevel ρ d)⁻¹ ≤ ρ ^ (max d 0) := by
  by_cases hd : 0 ≤ d
  · rw [max_eq_left hd]
    have hprec := parameterDepthLevel_precision_comparison hρ hρ1 hd
    rw [Real.rpow_neg hρ.le] at hprec
    let R := ρ ^ d
    let M := (2 : ℝ) ^ parameterDepthLevel ρ d
    have hR : 0 < R := Real.rpow_pos_of_pos hρ _
    have hM : 0 < M := pow_pos (by norm_num) _
    change R⁻¹ ≤ M ∧ M ≤ 2 * R⁻¹ at hprec
    have hlow : 1 ≤ R * M := by
      calc
        1 = R * R⁻¹ := by simp [hR.ne']
        _ ≤ R * M := mul_le_mul_of_nonneg_left hprec.1 hR.le
    have hhigh : R * M ≤ 2 := by
      calc
        _ ≤ R * (2 * R⁻¹) := mul_le_mul_of_nonneg_left hprec.2 hR.le
        _ = 2 := by field_simp
    change R / 2 ≤ M⁻¹ ∧ M⁻¹ ≤ R
    constructor
    · have h : R / 2 ≤ 1 / M := (le_div_iff₀ hM).mpr (by nlinarith)
      simpa only [one_div] using h
    · have h : 1 / M ≤ R := (div_le_iff₀ hM).mpr (by nlinarith)
      simpa only [one_div] using h
  · have hd' : d ≤ 0 := le_of_not_ge hd
    have hcoef : 0 ≤ Real.log (1 / ρ) / Real.log 2 :=
      div_nonneg (Real.log_nonneg ((one_le_div hρ).mpr hρ1))
        (Real.log_nonneg (by norm_num))
    have hlevel : parameterDepthLevel ρ d = 0 := by
      apply Nat.ceil_eq_zero.mpr
      exact mul_nonpos_of_nonpos_of_nonneg hd' hcoef
    rw [hlevel, max_eq_right hd']
    norm_num

lemma dataGridWidths_bounds {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (L : Fin 4 → ℝ) (k : Fin 4) :
    ρ ^ (max (L k) 0) / 2 ≤ dataGridWidths ρ L k ∧
      dataGridWidths ρ L k ≤ ρ ^ (max (L k) 0) := dyadic_width_bounds hρ hρ1

/-- Exact real-depth admissibility implies a factor-two dyadic side
comparison. Clamping negative depths cannot enlarge the positive depth
difference beyond the nonnegative clock. -/
lemma admissible_dyadic_side_bound {ρ a clock : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hclock : 0 ≤ clock) (ha : |a| ≤ ρ ^ clock) (L : Fin 4 → ℝ)
    (source target : Fin 4) (hdepth : L target - L source ≤ clock) :
    |a| * dataGridWidths ρ L source ≤ 2 * dataGridWidths ρ L target := by
  have hclip : max (L target) 0 ≤ clock + max (L source) 0 := by
    apply max_le
    · linarith [le_max_left (L source) 0]
    · linarith [le_max_right (L source) 0]
  calc
    _ ≤ ρ ^ clock * ρ ^ (max (L source) 0) :=
      mul_le_mul ha (dataGridWidths_bounds hρ hρ1 L source).2
        (dataGridWidths_pos ρ L source).le (Real.rpow_pos_of_pos hρ _).le
    _ = ρ ^ (clock + max (L source) 0) := (Real.rpow_add hρ _ _).symm
    _ ≤ ρ ^ (max (L target) 0) :=
      Real.rpow_le_rpow_of_exponent_ge hρ hρ1 hclip
    _ ≤ 2 * dataGridWidths ρ L target := by
      linarith [(dataGridWidths_bounds hρ hρ1 L target).1]

/-- All four dyadic box comparisons follow from exactly the closed-sided
depth cone of Section 6. No interior margin is required. -/
lemma dataGridShearBound_of_admissible {ρ c r v m : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hv : 0 ≤ v) (hm : 0 ≤ m)
    (hc : |c| ≤ ρ ^ v) (hr : |r| ≤ ρ ^ (m * v)) (L : Fin 4 → ℝ)
    (hYX : L 1 - L 0 ≤ v) (hWX : L 2 - L 0 ≤ m * v)
    (hZW : L 3 - L 2 ≤ v) (hZY : L 3 - L 1 ≤ m * v) :
    DataGridShearBound ρ L c r := by
  exact ⟨admissible_dyadic_side_bound hρ hρ1 hv hc L 0 1 hYX,
    admissible_dyadic_side_bound hρ hρ1 (mul_nonneg hm hv) hr L 0 2 hWX,
    admissible_dyadic_side_bound hρ hρ1 hv hc L 2 3 hZW,
    admissible_dyadic_side_bound hρ hρ1 (mul_nonneg hm hv) hr L 1 3 hZY⟩

section Information

open MeasureTheory

variable {Ω I E0 E1 : Type*} [Fintype Ω] [Nonempty Ω]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
  [Fintype E0] [MeasurableSpace E0] [MeasurableSingletonClass E0]
  [Fintype E1] [MeasurableSpace E1] [MeasurableSingletonClass E1]

/-- The data/label rectangle estimate on the exact closed-sided depth
cone. Only the two old-time data corners need cone inequalities. -/
theorem finiteDataDepthProfile_admissible_label_mixed_le
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → I) (label0 : Ω → E0) (label1 : Ω → E1) (c r : E1 → ℝ)
    {ρ v m : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (hv : 0 ≤ v) (hm : 0 ≤ m)
    (L L' : Fin 4 → ℝ) (hL : ∀ k, L k ≤ L' k) (data0 data1 : Ω → Fin 4 → ℝ)
    (hlabel : Function.FactorsThrough label0 label1)
    (hdet : Function.FactorsThrough data0 (fun ω => (particle ω, label0 ω)))
    (hchange : ∀ ω, data1 ω = blockShear (c (label1 ω)) (r (label1 ω)) (data0 ω))
    (hcoeff : ∀ ω, |c (label1 ω)| ≤ ρ ^ v ∧ |r (label1 ω)| ≤ ρ ^ (m * v))
    (hcone : L 1 - L 0 ≤ v ∧ L 2 - L 0 ≤ m * v ∧
      L 3 - L 2 ≤ v ∧ L 3 - L 1 ≤ m * v)
    (hcone' : L' 1 - L' 0 ≤ v ∧ L' 2 - L' 0 ≤ m * v ∧
      L' 3 - L' 2 ≤ v ∧ L' 3 - L' 1 ≤ m * v) :
    finiteDataDepthProfile μ particle label1 ρ data1 L' -
        finiteDataDepthProfile μ particle label1 ρ data1 L -
        finiteDataDepthProfile μ particle label0 ρ data0 L' +
        finiteDataDepthProfile μ particle label0 ρ data0 L ≤
      2 * Real.log ((19 ^ 4 : ℕ) : ℝ) / Real.log (1 / ρ) := by
  apply finiteDataDepthProfile_label_mixed_le μ particle label0 label1 c r hρ hρ1
    L L' hL data0 data1 hlabel hdet hchange
  · intro ω
    exact dataGridShearBound_of_admissible hρ hρ1.le hv hm
      (hcoeff ω).1 (hcoeff ω).2 L hcone.1 hcone.2.1 hcone.2.2.1 hcone.2.2.2
  · intro ω
    exact dataGridShearBound_of_admissible hρ hρ1.le hv hm
      (hcoeff ω).1 (hcoeff ω).2 L' hcone'.1 hcone'.2.1 hcone'.2.2.1 hcone'.2.2.2

end Information

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
