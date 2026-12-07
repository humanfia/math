import Submission.TorusSectors

open scoped BigOperators

namespace Submission.TerminalMatrix

open LeanEval.Analysis.IsingPhaseTransition
open Submission.Helpers Submission.TorusSectors

/-- The four directed half-edges based at every lattice site, ordered east,
north, west, south. -/
abbrev Terminal (L : ℕ) [NeZero L] := IsingSite L × Fin 4

def terminalBondStart {L : ℕ} [NeZero L] : IsingBond L → Terminal L
  | Sum.inl p => (p, 0)
  | Sum.inr p => (p, 1)

def terminalBondEnd {L : ℕ} [NeZero L] : IsingBond L → Terminal L
  | Sum.inl p => (rightNeighbour p, 2)
  | Sum.inr p => (upNeighbour p, 3)

theorem terminalBondStart_ne_end {L : ℕ} [NeZero L] (e : IsingBond L) :
    terminalBondStart e ≠ terminalBondEnd e := by
  cases e <;> intro h <;> have := congr_arg (fun x : Terminal L => x.2) h <;>
    norm_num [terminalBondStart, terminalBondEnd] at this <;> omega

def twistHorizontal : Fin 4 → Bool
  | ⟨0, _⟩ => false
  | ⟨1, _⟩ => true
  | ⟨2, _⟩ => false
  | ⟨3, _⟩ => true

def twistVertical : Fin 4 → Bool
  | ⟨0, _⟩ => false
  | ⟨1, _⟩ => false
  | ⟨2, _⟩ => true
  | ⟨3, _⟩ => true

def terminalBondSign {L : ℕ} [NeZero L] (i : Fin 4)
    (e : IsingBond L) : ℝ :=
  if (twistHorizontal i = true ∧ crossesHorizontalSeam e) ∨
      (twistVertical i = true ∧ crossesVerticalSeam e) then -1 else 1

def localEntry (d e : Fin 4) : ℝ :=
  if d < e then 1 else if e < d then -1 else 0

theorem localEntry_swap (d e : Fin 4) : localEntry e d = -localEntry d e := by
  rcases lt_trichotomy d e with h | h | h
  · simp [localEntry, h, h.not_gt]
  · subst e
    simp [localEntry]
  · simp [localEntry, h, h.not_gt]

def terminalLocalEntry {L : ℕ} [NeZero L]
    (x y : Terminal L) : ℝ :=
  if x.1 = y.1 then localEntry x.2 y.2 else 0

theorem terminalLocalEntry_swap {L : ℕ} [NeZero L]
    (x y : Terminal L) : terminalLocalEntry y x = -terminalLocalEntry x y := by
  by_cases h : x.1 = y.1
  · rw [terminalLocalEntry, terminalLocalEntry, if_pos h.symm, if_pos h,
      localEntry_swap]
  · have hs : y.1 ≠ x.1 := Ne.symm h
    rw [terminalLocalEntry, terminalLocalEntry, if_neg hs, if_neg h, neg_zero]

noncomputable def terminalExternalEntry {L : ℕ} [NeZero L]
    (i : Fin 4) (t : ℝ) (x y : Terminal L) : ℝ :=
  ∑ e : IsingBond L,
    if x = terminalBondStart e ∧ y = terminalBondEnd e then
      t * terminalBondSign i e
    else if x = terminalBondEnd e ∧ y = terminalBondStart e then
      -(t * terminalBondSign i e)
    else 0

theorem terminalExternalEntry_swap {L : ℕ} [NeZero L]
    (i : Fin 4) (t : ℝ) (x y : Terminal L) :
    terminalExternalEntry i t y x = -terminalExternalEntry i t x y := by
  classical
  rw [terminalExternalEntry, terminalExternalEntry, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro e _
  have hne := terminalBondStart_ne_end e
  by_cases hxy : x = terminalBondStart e ∧ y = terminalBondEnd e
  · rcases hxy with ⟨rfl, rfl⟩
    simp [hne, Ne.symm hne]
  · by_cases hyx : x = terminalBondEnd e ∧ y = terminalBondStart e
    · rcases hyx with ⟨rfl, rfl⟩
      simp [hne, Ne.symm hne]
    · have hswap₁ : ¬(y = terminalBondStart e ∧ x = terminalBondEnd e) := by
        rintro ⟨hy, hx⟩
        exact hyx ⟨hx, hy⟩
      have hswap₂ : ¬(y = terminalBondEnd e ∧ x = terminalBondStart e) := by
        rintro ⟨hy, hx⟩
        exact hxy ⟨hx, hy⟩
      simp [hxy, hyx, hswap₁, hswap₂]

theorem terminalExternalEntry_east {L : ℕ} [NeZero L]
    (i : Fin 4) (t : ℝ) (p : IsingSite L) (y : Terminal L) :
    terminalExternalEntry i t (p, 0) y =
      if y = (rightNeighbour p, 2) then
        t * terminalBondSign i (Sum.inl p)
      else 0 := by
  classical
  simp [terminalExternalEntry, terminalBondStart, terminalBondEnd]
  rw [Finset.sum_eq_single p]
  · simp
  · intro x _ hx
    simp [Ne.symm hx]
  · simp

theorem terminalExternalEntry_north {L : ℕ} [NeZero L]
    (i : Fin 4) (t : ℝ) (p : IsingSite L) (y : Terminal L) :
    terminalExternalEntry i t (p, 1) y =
      if y = (upNeighbour p, 3) then
        t * terminalBondSign i (Sum.inr p)
      else 0 := by
  classical
  simp [terminalExternalEntry, terminalBondStart, terminalBondEnd]
  rw [Finset.sum_eq_single p]
  · simp
  · intro x _ hx
    simp [Ne.symm hx]
  · simp

theorem terminalExternalEntry_west {L : ℕ} [NeZero L]
    (i : Fin 4) (t : ℝ) (p : IsingSite L) (y : Terminal L) :
    terminalExternalEntry i t (p, 2) y =
      if y = ((p.1 - 1, p.2), 0) then
        -(t * terminalBondSign i (Sum.inl (p.1 - 1, p.2)))
      else 0 := by
  classical
  simp [terminalExternalEntry, terminalBondStart, terminalBondEnd,
    rightNeighbour]
  let q : IsingSite L := (p.1 - 1, p.2)
  rw [Finset.sum_eq_single q]
  · simp [q]
  · intro x _ hx
    have hne : p ≠ (x.1 + 1, x.2) := by
      intro hp
      apply hx
      simp only [q]
      apply Prod.ext
      · have hcoord := congrArg Prod.fst hp
        dsimp at hcoord ⊢
        rw [hcoord]
        simp
      · have hcoord := congrArg Prod.snd hp
        exact hcoord.symm
    simp [hne]
  · simp

theorem terminalExternalEntry_south {L : ℕ} [NeZero L]
    (i : Fin 4) (t : ℝ) (p : IsingSite L) (y : Terminal L) :
    terminalExternalEntry i t (p, 3) y =
      if y = ((p.1, p.2 - 1), 1) then
        -(t * terminalBondSign i (Sum.inr (p.1, p.2 - 1)))
      else 0 := by
  classical
  simp [terminalExternalEntry, terminalBondStart, terminalBondEnd,
    upNeighbour]
  let q : IsingSite L := (p.1, p.2 - 1)
  rw [Finset.sum_eq_single q]
  · simp [q]
  · intro x _ hx
    have hne : p ≠ (x.1, x.2 + 1) := by
      intro hp
      apply hx
      simp only [q]
      apply Prod.ext
      · have hcoord := congrArg Prod.fst hp
        exact hcoord.symm
      · have hcoord := congrArg Prod.snd hp
        dsimp at hcoord ⊢
        rw [hcoord]
        simp
    simp [hne]
  · simp

/-- The real skew terminal-graph matrix in spin structure `i`. -/
noncomputable def terminalMatrix (L : ℕ) [NeZero L] (i : Fin 4) (t : ℝ) :
    Matrix (Terminal L) (Terminal L) ℝ :=
  fun x y => terminalLocalEntry x y + terminalExternalEntry i t x y

theorem terminalMatrix_swap (L : ℕ) [NeZero L] (i : Fin 4) (t : ℝ)
    (x y : Terminal L) :
    terminalMatrix L i t y x = -terminalMatrix L i t x y := by
  change terminalLocalEntry y x + terminalExternalEntry i t y x =
    -(terminalLocalEntry x y + terminalExternalEntry i t x y)
  rw [terminalLocalEntry_swap, terminalExternalEntry_swap]
  ring

end Submission.TerminalMatrix
