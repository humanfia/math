import Mathlib
import ChallengeDeps
import Submission.Lib.Fooling
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option autoImplicit false

/-!
# Basic definitions for `Submission.FoolingSlackMeet.coverBelow`

The lower conflict graph below the cross row `rstar` splits into two independent sides:

* the **low side**: rows below `rstar` whose black cell is left of the cross column `cstar`;
* the **high side**: rows below `rstar` whose black cell is right of the cross column.

This file sets up the row sets of the two sides, the coincidence filters (`dLow`, `dHigh`) and
small helpers around `Fin` successor/predecessor.
-/

namespace Submission.Obl.FoolingSlackMeet__coverBelow

open Imo2025P6

variable {n : ℕ} [NeZero n]

/-! ## `Fin` successor and predecessor -/

/-- The successor of `a : Fin n` inside `Fin n`, when it exists. -/
def finSucc (a : Fin n) (h : a.val + 1 < n) : Fin n := ⟨a.val + 1, h⟩

@[simp] lemma finSucc_val (a : Fin n) (h : a.val + 1 < n) : (finSucc a h).val = a.val + 1 := rfl

/-- The predecessor of `c : Fin n` inside `Fin n`, when it exists. -/
def finPred (c : Fin n) (h : 0 < c.val) : Fin n := ⟨c.val - 1, by omega⟩

@[simp] lemma finPred_val (c : Fin n) (h : 0 < c.val) : (finPred c h).val = c.val - 1 := rfl

lemma finPred_succ_val (c : Fin n) (h : 0 < c.val) : (finPred c h).val + 1 = c.val := by
  simp [finPred_val]; omega

lemma finSucc_finPred (c : Fin n) (h : 0 < c.val) (h' : (finPred c h).val + 1 < n) :
    finSucc (finPred c h) h' = c := by
  apply Fin.ext
  simp [finSucc_val, finPred_val]; omega

/-- The unique `s` with `s.val + 1 = r.val`, when `r.val > 0`. -/
lemma eq_finPred_of_succ_eq {s r : Fin n} (hr : 0 < r.val) (h : s.val + 1 = r.val) :
    s = finPred r hr := by
  apply Fin.ext
  simp [finPred_val]
  omega

lemma exists_finPred_of_pos {r : Fin n} (hr : 0 < r.val) :
    ∃ s : Fin n, s.val + 1 = r.val := ⟨finPred r hr, finPred_succ_val r hr⟩

/-! ## The two sides of the lower rows -/

/-- Rows strictly below the cross row whose black cell is strictly left of the cross column. -/
def lowRows (σ : Fin n → Fin n) (rstar cstar : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun r => rstar.val < r.val ∧ (σ r).val < cstar.val)

/-- Rows strictly below the cross row whose black cell is strictly right of the cross column. -/
def highRows (σ : Fin n → Fin n) (rstar cstar : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun r => rstar.val < r.val ∧ cstar.val < (σ r).val)

@[simp] lemma mem_lowRows {σ : Fin n → Fin n} {rstar cstar r : Fin n} :
    r ∈ lowRows σ rstar cstar ↔ rstar.val < r.val ∧ (σ r).val < cstar.val := by
  simp [lowRows]

@[simp] lemma mem_highRows {σ : Fin n → Fin n} {rstar cstar r : Fin n} :
    r ∈ highRows σ rstar cstar ↔ rstar.val < r.val ∧ cstar.val < (σ r).val := by
  simp [highRows]

/-- Rows below `rstar` whose own flag and cross flag coincide (low side). -/
def dLow (σ : Fin n → Fin n) (rstar cstar : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun r =>
    rstar.val < r.val ∧ (σ r).val < cstar.val ∧
      ∃ s : Fin n, s.val + 1 = r.val ∧ (σ s).val + 1 = (σ r).val)

/-- Rows below `rstar` whose own flag and cross flag coincide (high side). -/
def dHigh (σ : Fin n → Fin n) (rstar cstar : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun r =>
    rstar.val < r.val ∧ cstar.val < (σ r).val ∧
      ∃ s : Fin n, s.val + 1 = r.val ∧ (σ r).val + 1 = (σ s).val)

/-- The coincidence filter exactly as it appears in the frozen statement. -/
def dStat (σ : Fin n → Fin n) (rstar cstar : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun r =>
    rstar.val < r.val ∧
      ((∃ s : Fin n, s.val + 1 = r.val ∧ (σ s).val + 1 = (σ r).val ∧ (σ r).val < cstar.val) ∨
       (∃ s : Fin n, s.val + 1 = r.val ∧ (σ r).val + 1 = (σ s).val ∧ cstar.val < (σ r).val)))

@[simp] lemma mem_dLow {σ : Fin n → Fin n} {rstar cstar r : Fin n} :
    r ∈ dLow σ rstar cstar ↔
      rstar.val < r.val ∧ (σ r).val < cstar.val ∧
        ∃ s : Fin n, s.val + 1 = r.val ∧ (σ s).val + 1 = (σ r).val := by
  simp [dLow]

@[simp] lemma mem_dHigh {σ : Fin n → Fin n} {rstar cstar r : Fin n} :
    r ∈ dHigh σ rstar cstar ↔
      rstar.val < r.val ∧ cstar.val < (σ r).val ∧
        ∃ s : Fin n, s.val + 1 = r.val ∧ (σ r).val + 1 = (σ s).val := by
  simp [dHigh]

@[simp] lemma mem_dStat {σ : Fin n → Fin n} {rstar cstar r : Fin n} :
    r ∈ dStat σ rstar cstar ↔
      rstar.val < r.val ∧
        ((∃ s : Fin n, s.val + 1 = r.val ∧ (σ s).val + 1 = (σ r).val ∧ (σ r).val < cstar.val) ∨
         (∃ s : Fin n, s.val + 1 = r.val ∧ (σ r).val + 1 = (σ s).val ∧ cstar.val < (σ r).val)) := by
  simp [dStat]

lemma dStat_eq_union (σ : Fin n → Fin n) (rstar cstar : Fin n) :
    dStat σ rstar cstar = dLow σ rstar cstar ∪ dHigh σ rstar cstar := by
  ext r
  simp only [mem_dStat, Finset.mem_union, mem_dLow, mem_dHigh]
  constructor
  · rintro ⟨h1, h2 | h2⟩
    · obtain ⟨s, hs, hc1, hc2⟩ := h2
      exact Or.inl ⟨h1, hc2, s, hs, hc1⟩
    · obtain ⟨s, hs, hc1, hc2⟩ := h2
      exact Or.inr ⟨h1, hc2, s, hs, hc1⟩
  · rintro (⟨h1, h2, s, hs, hc1⟩ | ⟨h1, h2, s, hs, hc1⟩)
    · exact ⟨h1, Or.inl ⟨s, hs, hc1, h2⟩⟩
    · exact ⟨h1, Or.inr ⟨s, hs, hc1, h2⟩⟩

lemma disjoint_dLow_dHigh (σ : Fin n → Fin n) (rstar cstar : Fin n) :
    Disjoint (dLow σ rstar cstar) (dHigh σ rstar cstar) := by
  rw [Finset.disjoint_left]
  intro r hr1 hr2
  simp only [mem_dLow] at hr1
  simp only [mem_dHigh] at hr2
  omega

lemma card_dStat (σ : Fin n → Fin n) (rstar cstar : Fin n) :
    (dStat σ rstar cstar).card = (dLow σ rstar cstar).card + (dHigh σ rstar cstar).card := by
  rw [dStat_eq_union, Finset.card_union_of_disjoint (disjoint_dLow_dHigh σ rstar cstar)]

lemma disjoint_lowRows_highRows (σ : Fin n → Fin n) (rstar cstar : Fin n) :
    Disjoint (lowRows σ rstar cstar) (highRows σ rstar cstar) := by
  rw [Finset.disjoint_left]
  intro r hr1 hr2
  simp only [mem_lowRows] at hr1
  simp only [mem_highRows] at hr2
  omega

lemma below_partition {σ : Fin n → Fin n} (hσ : Function.Injective σ) {rstar cstar : Fin n}
    (hc : cstar = σ rstar) {r : Fin n} (hr : rstar.val < r.val) :
    r ∈ lowRows σ rstar cstar ∨ r ∈ highRows σ rstar cstar := by
  have hne : σ r ≠ cstar := by
    intro h
    have : r = rstar := hσ (by rw [h, ← hc])
    exact absurd (this ▸ hr) (lt_irrefl _)
  rw [mem_lowRows, mem_highRows]
  rcases lt_or_gt_of_ne (fun h : (σ r).val = cstar.val => hne (Fin.ext h)) with h | h
  · exact Or.inl ⟨hr, h⟩
  · exact Or.inr ⟨hr, h⟩

end Submission.Obl.FoolingSlackMeet__coverBelow
