import Mathlib

/-! A positive monotone allowance fixed before a later finite menu. -/
set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.ToleranceSchedule

open Finset

noncomputable def prefixAllowance (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  (Icc 0 n).inf' ⟨0, mem_Icc.mpr ⟨le_rfl, Nat.zero_le n⟩⟩ a

theorem prefixAllowance_pos {a : ℕ → ℝ} (ha : ∀ n, 0 < a n) (n : ℕ) :
    0 < prefixAllowance a n := by
  apply (lt_inf'_iff _).mpr
  intro j _hj
  exact ha j

theorem prefixAllowance_le {a : ℕ → ℝ} {i n : ℕ} (hi : i ≤ n) :
    prefixAllowance a n ≤ a i :=
  inf'_le a (mem_Icc.mpr ⟨Nat.zero_le i, hi⟩)

theorem prefixAllowance_antitone (a : ℕ → ℝ) : Antitone (prefixAllowance a) := by
  intro n m hnm
  apply le_inf'
  intro i hi
  exact prefixAllowance_le ((mem_Icc.mp hi).2.trans hnm)

noncomputable def gainIndex (g : ℝ) : ℕ := ⌈1 / g⌉₊

theorem gainIndex_pos {g : ℝ} (hg : 0 < g) : 0 < gainIndex g := by
  apply Nat.ceil_pos.mpr
  positivity

theorem gainIndex_antitone {g h : ℝ} (hg : 0 < g) (hgh : g ≤ h) :
    gainIndex h ≤ gainIndex g :=
  Nat.ceil_mono (one_div_le_one_div_of_le hg hgh)

theorem reciprocal_gainIndex_le {g : ℝ} (hg : 0 < g) :
    1 / (gainIndex g : ℝ) ≤ g := by
  have hi : (0 : ℝ) < gainIndex g := Nat.cast_pos.mpr (gainIndex_pos hg)
  have hh : 1 / g ≤ (gainIndex g : ℝ) := Nat.le_ceil _
  exact (one_div_le hg hi).mp hh

noncomputable def gainAllowance (a : ℕ → ℝ) (g : ℝ) : ℝ :=
  prefixAllowance a (gainIndex g)

theorem gainAllowance_pos {a : ℕ → ℝ} (ha : ∀ n, 0 < a n) (g : ℝ) :
    0 < gainAllowance a g := prefixAllowance_pos ha _

theorem gainAllowance_mono (a : ℕ → ℝ) {g h : ℝ} (hg : 0 < g) (hgh : g ≤ h) :
    gainAllowance a g ≤ gainAllowance a h :=
  prefixAllowance_antitone a (gainIndex_antitone hg hgh)

theorem gainAllowance_le (a : ℕ → ℝ) (g : ℝ) :
    gainAllowance a g ≤ a (gainIndex g) := prefixAllowance_le le_rfl

end Submission.Obl.br3_ren_wang.ToleranceSchedule
