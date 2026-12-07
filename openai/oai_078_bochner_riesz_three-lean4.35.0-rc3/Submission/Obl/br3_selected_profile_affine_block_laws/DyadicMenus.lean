/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/DyadicMenus.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 2cc909a2784f1fc0eb6d9171ffb7fd49bfd2b3a0.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/DyadicMenus.lean. Written in this workspace by x0559; original attributions retained below.
Relocated to o134 by x0483; imports and namespace changed to this obligation.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.RealClockMenus

namespace Submission.Obl.br3_selected_profile_affine_block_laws

def dyadicMenuSize (n : ℕ) : ℕ := 2 ^ n - 1

theorem dyadicMenu_card (n : ℕ) : dyadicMenuSize n + 1 = 2 ^ n := by
  unfold dyadicMenuSize
  exact Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (by positivity))

noncomputable def dyadicMenuTime (n : ℕ) (i : Fin (dyadicMenuSize n + 1)) : ℝ :=
  ((i.val : ℝ) + 1) / ((dyadicMenuSize n + 1 : ℕ) : ℝ)

noncomputable def dyadicMenuGap (n : ℕ) : ℝ :=
  1 / (8 * ((dyadicMenuSize n + 1 : ℕ) : ℝ))

theorem dyadicMenu_den_pos (n : ℕ) : 0 < ((dyadicMenuSize n + 1 : ℕ) : ℝ) := by positivity

theorem dyadicMenuGap_pos (n : ℕ) : 0 < dyadicMenuGap n := by
  unfold dyadicMenuGap
  positivity

theorem dyadicMenuTime_strictMono (n : ℕ) : StrictMono (dyadicMenuTime n) := by
  intro i j hij
  apply (div_lt_div_iff_of_pos_right (dyadicMenu_den_pos n)).mpr
  have hh : (i.val : ℝ) < (j.val : ℝ) := Nat.cast_lt.mpr hij
  linarith only [hh]

theorem dyadicMenuTime_last (n : ℕ) : dyadicMenuTime n (Fin.last (dyadicMenuSize n)) = 1 := by
  unfold dyadicMenuTime
  simp only [Fin.val_last, Nat.cast_add, Nat.cast_one]
  exact div_self (by positivity)

theorem dyadicMenu_gap_mul (n : ℕ) :
    (4 * dyadicMenuGap n) * ((dyadicMenuSize n + 1 : ℕ) : ℝ) = 1 / 2 := by
  unfold dyadicMenuGap
  field_simp
  ring

theorem dyadicMenuTime_lower (n : ℕ) (i : Fin (dyadicMenuSize n + 1)) :
    4 * dyadicMenuGap n ≤ dyadicMenuTime n i := by
  apply (le_div_iff₀ (dyadicMenu_den_pos n)).mpr
  rw [dyadicMenu_gap_mul]
  have hi : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg _
  linarith only [hi]

theorem dyadicMenuTime_gap (n : ℕ) (i j : Fin (dyadicMenuSize n + 1)) (hij : i < j) :
    4 * dyadicMenuGap n ≤ dyadicMenuTime n j - dyadicMenuTime n i := by
  unfold dyadicMenuTime
  rw [← sub_div]
  apply (le_div_iff₀ (dyadicMenu_den_pos n)).mpr
  rw [dyadicMenu_gap_mul]
  have hh : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hij
  linarith only [hh]

/-- A coarse dyadic time occurs at exactly the same real value in every
finer menu. Its time prefix is therefore unchanged by menu refinement. -/
def dyadicMenuEmbed {r s : ℕ} (hrs : r ≤ s)
    (i : Fin (dyadicMenuSize r + 1)) : Fin (dyadicMenuSize s + 1) := by
  have hpow : (dyadicMenuSize r + 1) * 2 ^ (s - r) = dyadicMenuSize s + 1 := by
    rw [dyadicMenu_card, dyadicMenu_card, ← pow_add, Nat.add_sub_of_le hrs]
  have hi : (i.val + 1) * 2 ^ (s - r) ≤ dyadicMenuSize s + 1 := by
    rw [← hpow]
    exact Nat.mul_le_mul_right _ i.isLt
  have hpos : 0 < (i.val + 1) * 2 ^ (s - r) := by positivity
  exact ⟨(i.val + 1) * 2 ^ (s - r) - 1,
    (Nat.sub_lt hpos (by norm_num : (0 : ℕ) < 1)).trans_le hi⟩

theorem dyadicMenuTime_embed {r s : ℕ} (hrs : r ≤ s)
    (i : Fin (dyadicMenuSize r + 1)) :
    dyadicMenuTime s (dyadicMenuEmbed hrs i) = dyadicMenuTime r i := by
  have hpow : (dyadicMenuSize r + 1) * 2 ^ (s - r) = dyadicMenuSize s + 1 := by
    rw [dyadicMenu_card, dyadicMenu_card, ← pow_add, Nat.add_sub_of_le hrs]
  have hpos : 0 < (i.val + 1) * 2 ^ (s - r) := by positivity
  have hind : (dyadicMenuEmbed hrs i).val + 1 = (i.val + 1) * 2 ^ (s - r) :=
    Nat.sub_add_cancel hpos
  have hpowR : ((dyadicMenuSize r + 1 : ℕ) : ℝ) * ((2 ^ (s - r) : ℕ) : ℝ) =
      ((dyadicMenuSize s + 1 : ℕ) : ℝ) := by exact_mod_cast hpow
  have hindR : ((dyadicMenuEmbed hrs i).val : ℝ) + 1 =
      ((i.val : ℝ) + 1) * ((2 ^ (s - r) : ℕ) : ℝ) := by exact_mod_cast hind
  unfold dyadicMenuTime
  rw [hindR, ← hpowR]
  exact mul_div_mul_right _ _ (by positivity : ((2 ^ (s - r) : ℕ) : ℝ) ≠ 0)

end Submission.Obl.br3_selected_profile_affine_block_laws
