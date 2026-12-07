import Mathlib

set_option autoImplicit false

namespace Submission.Obl.hs304_semialgebraic_generic_simplicial_product

open Set

namespace OrderedCuts

def evenIndex {n : ℕ} (i : Fin (n + 2)) : Fin (2 * n + 3) :=
  ⟨2 * i.val, by have := i.isLt; omega⟩

def oddIndex {n : ℕ} (i : Fin (n + 1)) : Fin (2 * n + 3) :=
  ⟨2 * i.val + 1, by have := i.isLt; omega⟩

/-- Insert one new cut in each consecutive old interval. -/
def interleave {n : ℕ} {α : Type*} (r : Fin (n + 2) → α) (q : Fin (n + 1) → α)
    (i : Fin (2 * n + 3)) : α :=
  if h : i.val % 2 = 0 then r ⟨i.val / 2, by have := i.isLt; omega⟩
  else q ⟨i.val / 2, by have := i.isLt; omega⟩

theorem interleave_even {n : ℕ} {α : Type*} (r : Fin (n + 2) → α)
    (q : Fin (n + 1) → α) (i : Fin (n + 2)) :
    interleave r q (evenIndex i) = r i := by
  have h : (evenIndex i).val % 2 = 0 := by dsimp [evenIndex]; omega
  rw [interleave, dite_eq_left h]
  congr 1
  apply Fin.ext
  dsimp [evenIndex]
  omega

theorem interleave_odd {n : ℕ} {α : Type*} (r : Fin (n + 2) → α)
    (q : Fin (n + 1) → α) (i : Fin (n + 1)) :
    interleave r q (oddIndex i) = q i := by
  have h : (oddIndex i).val % 2 ≠ 0 := by dsimp [oddIndex]; omega
  rw [interleave, dite_eq_right h]
  congr 1
  apply Fin.ext
  dsimp [oddIndex]
  omega

theorem map_interleave {n : ℕ} {α β : Type*} (f : α → β)
    (r : Fin (n + 2) → α) (q : Fin (n + 1) → α) (i : Fin (2 * n + 3)) :
    f (interleave r q i) = interleave (f ∘ r) (f ∘ q) i := by
  unfold interleave
  split_ifs <;> rfl

theorem interleave_monotone {n : ℕ} {α : Type*} [Preorder α]
    (r : Fin (n + 2) → α) (q : Fin (n + 1) → α)
    (hl : ∀ i, r i.castSucc ≤ q i) (hu : ∀ i, q i ≤ r i.succ) :
    Monotone (interleave r q) := by
  apply Fin.monotone_iff_le_succ.mpr
  intro i
  by_cases hi : i.val % 2 = 0
  · let j : Fin (n + 1) := ⟨i.val / 2, by have := i.isLt; omega⟩
    have he : evenIndex j.castSucc = i.castSucc := by
      apply Fin.ext
      dsimp [evenIndex, j]
      omega
    have ho : oddIndex j = i.succ := by
      apply Fin.ext
      dsimp [oddIndex, j]
      omega
    rw [← he, ← ho, interleave_even, interleave_odd]
    exact hl j
  · let j : Fin (n + 1) := ⟨i.val / 2, by have := i.isLt; omega⟩
    have ho : oddIndex j = i.castSucc := by
      apply Fin.ext
      dsimp [oddIndex, j]
      omega
    have he : evenIndex j.succ = i.succ := by
      apply Fin.ext
      dsimp [evenIndex, j]
      omega
    rw [← ho, ← he, interleave_odd, interleave_even]
    exact hu j

theorem interleave_first {n : ℕ} {α : Type*} (r : Fin (n + 2) → α)
    (q : Fin (n + 1) → α) : interleave r q 0 = r 0 := by
  exact interleave_even r q 0

theorem interleave_last {n : ℕ} {α : Type*} (r : Fin (n + 2) → α)
    (q : Fin (n + 1) → α) : interleave r q (Fin.last (2 * n + 2)) = r (Fin.last (n + 1)) := by
  have he : evenIndex (Fin.last (n + 1)) = Fin.last (2 * n + 2) := by
    apply Fin.ext
    dsimp [evenIndex]
    omega
  rw [← he, interleave_even]

/-- A point between the first and last cuts lies in an adjacent closed gap,
including repeated cuts and either outer endpoint. -/
theorem exists_adjacent_bounds {n : ℕ} (r : Fin (n + 2) → ℝ) (hr : Monotone r)
    (t : ℝ) (ht₀ : r 0 ≤ t) (ht₁ : t ≤ r (Fin.last (n + 1))) :
    ∃ i : Fin (n + 1), r i.castSucc ≤ t ∧ t ≤ r i.succ := by
  classical
  by_cases ht : t = r (Fin.last (n + 1))
  · refine ⟨Fin.last n, ?_, ?_⟩
    · exact ht ▸ hr (by change n ≤ n + 1; omega)
    · exact ht.le
  have hlast : t < r (Fin.last (n + 1)) := lt_of_le_of_ne ht₁ ht
  let S := Finset.univ.filter (fun i : Fin (n + 2) => r i ≤ t)
  have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht₀⟩⟩
  let j := S.max' hS
  have hj : r j ≤ t := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
  have hjlt : j.val < n + 1 := by
    have hjle : j.val ≤ n + 1 := by have := j.isLt; omega
    by_contra h
    have heq : j = Fin.last (n + 1) := Fin.ext (by change j.val = n + 1; omega)
    rw [heq] at hj
    exact (not_lt_of_ge hj) hlast
  let i : Fin (n + 1) := ⟨j.val, hjlt⟩
  have hcast : i.castSucc = j := Fin.ext rfl
  refine ⟨i, hcast ▸ hj, ?_⟩
  by_contra h
  have hmem : i.succ ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (lt_of_not_ge h).le⟩
  have hle : i.succ ≤ j := Finset.le_max' S i.succ hmem
  change j.val + 1 ≤ j.val at hle
  omega

end OrderedCuts

end Submission.Obl.hs304_semialgebraic_generic_simplicial_product
