/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/NestedTime.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0448, commit 46fd597623c5.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/NestedTime.lean.
The source includes the work of x0291 and the attributed x0237 standardization adapters.
Relocated to o134 by x0483; the imports and namespace now belong to this obligation.
-/

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Submission.Obl.br3_isotropic_uniform_rate_gap.NestedGrid

namespace Submission.Obl.br3_selected_profile_affine_block_laws

/-- The same binary time filtration is used at every depth. -/
noncomputable def dyadicTimeCell (n : ℕ) (c : ℝ) : ℤ :=
  ⌊c * (2 : ℝ) ^ n⌋

noncomputable def dyadicTimeWidth (n : ℕ) : ℝ := ((2 : ℝ) ^ n)⁻¹

noncomputable def dyadicTimeRep (n : ℕ) (c : ℝ) : ℝ :=
  (dyadicTimeCell n c : ℝ) / (2 : ℝ) ^ n

theorem dyadicTimeWidth_pos (n : ℕ) : 0 < dyadicTimeWidth n := by
  unfold dyadicTimeWidth
  positivity

theorem dyadicTimeRep_bounds (n : ℕ) (c : ℝ) :
    dyadicTimeRep n c ≤ c ∧ c < dyadicTimeRep n c + dyadicTimeWidth n := by
  have hpow : 0 < (2 : ℝ) ^ n := by positivity
  constructor
  · exact (div_le_iff₀ hpow).mpr (Int.floor_le _)
  · change c < (dyadicTimeCell n c : ℝ) / (2 : ℝ) ^ n + ((2 : ℝ) ^ n)⁻¹
    rw [← one_div, ← add_div]
    exact (lt_div_iff₀ hpow).mpr (Int.lt_floor_add_one _)

/-- Coarser cells are recovered exactly by integer division; no overlap
label or independent rounding of the underlying time is required. -/
theorem dyadicTimeCell_coarsen {r s : ℕ} (hrs : r ≤ s) (c : ℝ) :
    dyadicTimeCell s c / (2 : ℤ) ^ (s - r) = dyadicTimeCell r c := by
  simpa only [Submission.Obl.br3_isotropic_uniform_rate_gap.scalarPrefix,
    dyadicTimeCell, Nat.cast_pow, Nat.cast_ofNat, mul_comm] using
    Submission.Obl.br3_isotropic_uniform_rate_gap.scalarPrefix_div
      (M := 2) (by norm_num) hrs c

theorem dyadicTimeCell_nested {r s : ℕ} (hrs : r ≤ s) {c d : ℝ}
    (h : dyadicTimeCell s c = dyadicTimeCell s d) :
    dyadicTimeCell r c = dyadicTimeCell r d := by
  rw [← dyadicTimeCell_coarsen hrs c, ← dyadicTimeCell_coarsen hrs d, h]

theorem dyadicTimeCell_rep (n : ℕ) (c : ℝ) :
    dyadicTimeCell n (dyadicTimeRep n c) = dyadicTimeCell n c := by
  have hp : (2 : ℝ) ^ n ≠ 0 := by positivity
  unfold dyadicTimeCell dyadicTimeRep
  rw [div_mul_cancel₀ _ hp, Int.floor_intCast]
  rfl

theorem dyadicTimeCell_coarse_rep {r s : ℕ} (hrs : r ≤ s) (c : ℝ) :
    dyadicTimeCell r (dyadicTimeRep s c) = dyadicTimeCell r c :=
  dyadicTimeCell_nested hrs (dyadicTimeCell_rep s c)

theorem dyadicTimeRep_nested {r s : ℕ} (hrs : r ≤ s) (c : ℝ) :
    dyadicTimeRep r c ≤ dyadicTimeRep s c ∧
      dyadicTimeRep s c < dyadicTimeRep r c + dyadicTimeWidth r := by
  have hh := dyadicTimeRep_bounds r (dyadicTimeRep s c)
  have heq : dyadicTimeRep r (dyadicTimeRep s c) = dyadicTimeRep r c := by
    change (dyadicTimeCell r (dyadicTimeRep s c) : ℝ) / (2 : ℝ) ^ r = _
    rw [dyadicTimeCell_coarse_rep hrs c]
    rfl
  rwa [heq] at hh

/-- All children of a fixed parent cell, including parents at negative times. -/
def dyadicTimeChildren (r s : ℕ) (k : ℤ) : Finset ℤ :=
  Finset.Ico (k * (2 : ℤ) ^ (s - r)) ((k + 1) * (2 : ℤ) ^ (s - r))

theorem dyadicTimeCell_mem_children {r s : ℕ} (hrs : r ≤ s) (c : ℝ) :
    dyadicTimeCell s c ∈ dyadicTimeChildren r s (dyadicTimeCell r c) := by
  have hp : 0 < (2 : ℤ) ^ (s - r) := by positivity
  have hh := (Int.ediv_eq_iff_of_pos hp).mp (dyadicTimeCell_coarsen hrs c)
  exact Finset.mem_Ico.mpr ⟨hh.1, by linarith [hh.2]⟩

theorem dyadicTimeChildren_card (r s : ℕ) (k : ℤ) :
    (dyadicTimeChildren r s k).card = 2 ^ (s - r) := by
  unfold dyadicTimeChildren
  rw [Int.card_Ico]
  have hh : (k + 1) * (2 : ℤ) ^ (s - r) - k * (2 : ℤ) ^ (s - r) =
      (2 : ℤ) ^ (s - r) := by ring
  rw [hh]
  norm_cast

/-- Child counts apply to the actual occupied image, with repeated original
labels contributing just one time cell. -/
theorem dyadicTimeChild_image_card {r s : ℕ} (hrs : r ≤ s)
    (S : Finset ℝ) (k : ℤ) (hS : ∀ c ∈ S, dyadicTimeCell r c = k) :
    (S.image (dyadicTimeCell s)).card ≤ 2 ^ (s - r) := by
  have hsub : S.image (dyadicTimeCell s) ⊆ dyadicTimeChildren r s k := by
    intro j hj
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hj
    simpa only [hS c hc] using dyadicTimeCell_mem_children hrs c
  exact (Finset.card_le_card hsub).trans_eq (dyadicTimeChildren_card r s k)

theorem dyadicTimeCell_eq_bounds {n : ℕ} {c d : ℝ}
    (h : dyadicTimeCell n c = dyadicTimeCell n d) :
    |c - d| < dyadicTimeWidth n := by
  have hc := dyadicTimeRep_bounds n c
  have hd := dyadicTimeRep_bounds n d
  have heq : dyadicTimeRep n c = dyadicTimeRep n d := by
    simp only [dyadicTimeRep, h]
  rw [heq] at hc
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Every conditional time cell is normalized without changing its sampled time. -/
theorem dyadicTime_local_time (n : ℕ) (c : ℝ) :
    (c - dyadicTimeRep n c) / dyadicTimeWidth n ∈ Set.Ico (0 : ℝ) 1 := by
  have hc := dyadicTimeRep_bounds n c
  have hw := dyadicTimeWidth_pos n
  exact ⟨div_nonneg (by linarith) hw.le,
    (div_lt_one hw).mpr (by linarith)⟩

/-- Round real depths once, into the common binary filtration. -/
noncomputable def dyadicTimeLevel (ρ u : ℝ) : ℕ :=
  ⌊Real.log (1 / ρ) * u / Real.log 2⌋₊

theorem dyadicTimeLevel_mono {ρ u v : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (huv : u ≤ v) : dyadicTimeLevel ρ u ≤ dyadicTimeLevel ρ v := by
  apply Nat.floor_mono
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left huv (Real.log_pos ((one_lt_div hρ).mpr hρ1)).le)
    (Real.log_pos (by norm_num)).le

/-- Binary rounding changes the intended physical time width by less than two. -/
theorem dyadicTimeWidth_level_bounds {ρ u : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hu : 0 ≤ u) :
    ρ ^ u ≤ dyadicTimeWidth (dyadicTimeLevel ρ u) ∧
      dyadicTimeWidth (dyadicTimeLevel ρ u) < 2 * ρ ^ u := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hprec : 0 < Real.log (1 / ρ) := Real.log_pos ((one_lt_div hρ).mpr hρ1)
  have ha : 0 ≤ Real.log (1 / ρ) * u / Real.log 2 :=
    div_nonneg (mul_nonneg hprec.le hu) hl.le
  have hlo := (le_div_iff₀ hl).mp (Nat.floor_le ha)
  have hhi := (div_lt_iff₀ hl).mp
    (Nat.lt_floor_add_one (Real.log (1 / ρ) * u / Real.log 2))
  simp only [one_div, Real.log_inv] at hlo hhi
  have hrpow : 0 < ρ ^ u := Real.rpow_pos_of_pos hρ u
  have hw := dyadicTimeWidth_pos (dyadicTimeLevel ρ u)
  constructor
  · apply (Real.log_le_log_iff hrpow hw).mp
    rw [Real.log_rpow hρ]
    simp only [dyadicTimeWidth, Real.log_inv, Real.log_pow, dyadicTimeLevel,
      one_div, Real.log_inv]
    nlinarith only [hlo]
  · apply (Real.log_lt_log_iff hw (by positivity)).mp
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hrpow.ne', Real.log_rpow hρ]
    simp only [dyadicTimeWidth, Real.log_inv, Real.log_pow, dyadicTimeLevel,
      one_div, Real.log_inv]
    nlinarith only [hhi]

/-- The number of children has the sharp time exponent, up to one binary digit. -/
theorem dyadicTimeLevel_increment {ρ u v : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hu : 0 ≤ u) (huv : u ≤ v) :
    ((dyadicTimeLevel ρ v - dyadicTimeLevel ρ u : ℕ) : ℝ) * Real.log 2 ≤
      (v - u) * Real.log (1 / ρ) + Real.log 2 := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hprec : 0 < Real.log (1 / ρ) := Real.log_pos ((one_lt_div hρ).mpr hρ1)
  have hv := hu.trans huv
  have hlo := (div_lt_iff₀ hl).mp
    (Nat.lt_floor_add_one (Real.log (1 / ρ) * u / Real.log 2))
  have hhi := (le_div_iff₀ hl).mp
    (Nat.floor_le (div_nonneg (mul_nonneg hprec.le hv) hl.le))
  rw [Nat.cast_sub (dyadicTimeLevel_mono hρ hρ1 huv)]
  unfold dyadicTimeLevel
  nlinarith only [hlo, hhi]

end Submission.Obl.br3_selected_profile_affine_block_laws
