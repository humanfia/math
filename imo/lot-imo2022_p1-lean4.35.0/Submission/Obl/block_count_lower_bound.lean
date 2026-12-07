import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.block_count_lower_bound`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.block_count_lower_bound`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/block_count_lower_bound/`
belong to this obligation.
-/

namespace Submission.Obl.block_count_lower_bound

open Imo2022P1
open scoped Finset

variable {n : ℕ}

/-- The predecessor position of a `Fin` element (the position itself when it is `0`). -/
def prev {m : ℕ} (i : Fin m) : Fin m :=
  ⟨i.val - 1, by have := i.isLt; omega⟩

@[simp] lemma prev_val {m : ℕ} (i : Fin m) : (prev i).val = i.val - 1 := rfl

lemma prev_succ {m : ℕ} (j : ℕ) (hj : j + 1 < m) :
    prev (⟨j + 1, hj⟩ : Fin m) = ⟨j, by omega⟩ := by
  apply Fin.ext
  simp [prev]

/-- The set of positions that start a chain: position `0` and every position whose coin
differs from the coin just before it. -/
def starts (c : Row n) : Finset (Fin (2 * n)) :=
  Finset.univ.filter (fun i : Fin (2 * n) => i.val = 0 ∨ c ⟨i.val - 1, by omega⟩ ≠ c i)

lemma mem_starts_iff (c : Row n) (i : Fin (2 * n)) :
    i ∈ starts c ↔ i.val = 0 ∨ c (prev i) ≠ c i := by
  simp [starts, prev]

lemma zero_mem_starts (c : Row n) (h2n : 0 < 2 * n) :
    (⟨0, h2n⟩ : Fin (2 * n)) ∈ starts c := by
  rw [mem_starts_iff]
  exact Or.inl rfl

/-- The left end of a chain is a chain start unless it is position `0`. -/
lemma chainLeft_ne_prev (c : Row n) (p : Fin (2 * n))
    (hne : (c.chainLeft p).val ≠ 0) :
    c (prev (c.chainLeft p)) ≠ c (c.chainLeft p) := by
  intro heq
  set a := c.chainLeft p with ha
  have hmem : a ∈ (Finset.Iic p).filter
      (fun j : Fin (2 * n) => ∀ i, j ≤ i → i ≤ p → c i = c p) := by
    rw [ha]
    exact Finset.min'_mem _ _
  have ha_le_p : a ≤ p := Finset.mem_Iic.mp (Finset.mem_filter.mp hmem).1
  have hprop : ∀ i, a ≤ i → i ≤ p → c i = c p := (Finset.mem_filter.mp hmem).2
  have hlt : (prev a).val < a.val := by
    rw [prev_val]
    omega
  have hmem' : prev a ∈ (Finset.Iic p).filter
      (fun j : Fin (2 * n) => ∀ i, j ≤ i → i ≤ p → c i = c p) := by
    rw [Finset.mem_filter, Finset.mem_Iic]
    refine ⟨?_, ?_⟩
    · rw [Fin.le_def, prev_val]
      have := Fin.le_def.mp ha_le_p
      omega
    · intro i hi hik
      rw [Fin.le_def, prev_val] at hi
      by_cases hia : (i : ℕ) = a.val - 1
      · have hia' : i = prev a := Fin.ext (by rw [prev_val]; exact hia)
        rw [hia', show c (prev a) = c a from heq]
        exact hprop a le_rfl ha_le_p
      · exact hprop i (Fin.le_def.mpr (by omega)) hik
  have hmin : a ≤ prev a :=
    Finset.min'_le ((Finset.Iic p).filter
      (fun j : Fin (2 * n) => ∀ i, j ≤ i → i ≤ p → c i = c p)) (prev a) hmem'
  have hmin' : (a : ℕ) ≤ (prev a : ℕ) := Fin.le_def.mp hmin
  rw [prev_val] at hmin'
  omega

/-- If every position `m + 1 < N` starts its chain only when it is `0` (which cannot happen),
i.e. the coin at `m` equals the coin at `m + 1` for every `m + 1 < N`, then all positions
below `N` carry the coin of position `0`. -/
lemma eq_zero_of_step {c : Row n} {N : ℕ} (h2n : 0 < 2 * n)
    (hstep : ∀ (m : ℕ) (hm : m + 1 < 2 * n), m + 1 < N →
      c ⟨m, by omega⟩ = c ⟨m + 1, hm⟩) :
    ∀ (m : ℕ) (hm : m < 2 * n), m < N → c ⟨m, hm⟩ = c ⟨0, h2n⟩ := by
  intro m
  induction m with
  | zero => intro hm _; rfl
  | succ m ih =>
    intro hm hmN
    have hm' : m < 2 * n := by omega
    have h1 : c ⟨m, hm'⟩ = c ⟨m + 1, hm⟩ := hstep m hm (by omega)
    exact h1.symm.trans (ih hm' (by omega))

end Submission.Obl.block_count_lower_bound

open Submission.Obl.block_count_lower_bound

theorem Submission.block_count_lower_bound : ∀ (n k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ 2 * n) (c : Imo2022P1.Row n) (hlast : ((Imo2022P1.Row.chainRight c ⟨k - 1, by omega⟩ : ℕ) = 2 * n - 1)) (hub : (2 * n - ((Imo2022P1.Row.chainLeft c ⟨k - 1, by omega⟩ : ℕ)) < n)) (hns : ¬ Imo2022P1.Row.leftmostNSame c), ((Finset.univ : Finset (Fin (2 * n))).filter (fun i : Fin (2 * n) => i.val = 0 ∨ c ⟨i.val - 1, by omega⟩ ≠ c i)).card ≠ 1 ∧ ((Finset.univ : Finset (Fin (2 * n))).filter (fun i : Fin (2 * n) => i.val = 0 ∨ c ⟨i.val - 1, by omega⟩ ≠ c i)).card ≠ 2 := by
  intro n k hk1 hkn c hlast hub hns
  change (starts c).card ≠ 1 ∧ (starts c).card ≠ 2
  have hn : 0 < n := by omega
  have h2n : 0 < 2 * n := by omega
  let p : Fin (2 * n) := ⟨k - 1, by omega⟩
  have hub' : 2 * n - (c.chainLeft p).val < n := hub
  have ha_gt : n < (c.chainLeft p).val := by
    have := (c.chainLeft p).isLt
    omega
  have ha_ne : (c.chainLeft p).val ≠ 0 := by omega
  have hstart : c (prev (c.chainLeft p)) ≠ c (c.chainLeft p) :=
    chainLeft_ne_prev c p ha_ne
  constructor
  · -- the row has not exactly one chain
    intro hcard1
    have hS : starts c = {(⟨0, h2n⟩ : Fin (2 * n))} := by
      rw [Finset.eq_singleton_iff_unique_mem]
      refine ⟨zero_mem_starts c h2n, ?_⟩
      intro b hb
      by_contra hb0
      have hsub : ({b, (⟨0, h2n⟩ : Fin (2 * n))} : Finset (Fin (2 * n))) ⊆ starts c := by
        intro x hx
        rw [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hb
        · exact zero_mem_starts c h2n
      have hle : 2 ≤ (starts c).card := by
        calc 2 = ({b, (⟨0, h2n⟩ : Fin (2 * n))} : Finset (Fin (2 * n))).card :=
              (Finset.card_pair hb0).symm
          _ ≤ (starts c).card := Finset.card_le_card hsub
      omega
    have hstep : ∀ (m : ℕ) (hm : m + 1 < 2 * n), m + 1 < 2 * n →
        c ⟨m, by omega⟩ = c ⟨m + 1, hm⟩ := by
      intro m hm _
      have hi_not : (⟨m + 1, hm⟩ : Fin (2 * n)) ∉ starts c := by
        rw [hS]
        simp
      have hprev : c (prev (⟨m + 1, hm⟩ : Fin (2 * n))) = c ⟨m + 1, hm⟩ := by
        by_contra hcon
        exact hi_not ((mem_starts_iff c _).mpr (Or.inr hcon))
      rw [prev_succ m hm] at hprev
      exact hprev
    have hall : ∀ (m : ℕ) (hm : m < 2 * n), m < 2 * n → c ⟨m, hm⟩ = c ⟨0, h2n⟩ :=
      eq_zero_of_step (N := 2 * n) h2n hstep
    apply hns
    intro j1 j2 hj1 hj2
    exact (hall j1.val j1.isLt j1.isLt).trans (hall j2.val j2.isLt j2.isLt).symm
  · -- the row has not exactly two chains
    intro hcard2
    have ha_mem : c.chainLeft p ∈ starts c := by
      rw [mem_starts_iff]
      exact Or.inr hstart
    have hz_ne : c.chainLeft p ≠ (⟨0, h2n⟩ : Fin (2 * n)) := by
      intro h
      have hval : (c.chainLeft p).val = 0 := by
        have := congrArg Fin.val h
        simpa using this
      omega
    have hS : ({c.chainLeft p, (⟨0, h2n⟩ : Fin (2 * n))} : Finset (Fin (2 * n))) = starts c := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        rw [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact ha_mem
        · exact zero_mem_starts c h2n
      · rw [hcard2, Finset.card_pair hz_ne]
    have hstep : ∀ (m : ℕ) (hm : m + 1 < 2 * n), m + 1 < n →
        c ⟨m, by omega⟩ = c ⟨m + 1, hm⟩ := by
      intro m hm hmn
      have hi_not : (⟨m + 1, hm⟩ : Fin (2 * n)) ∉ starts c := by
        rw [← hS]
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        constructor
        · intro h
          have hval : m + 1 = (c.chainLeft p).val := by
            have := congrArg Fin.val h
            simpa using this
          omega
        · intro h
          have hval : m + 1 = 0 := by
            have := congrArg Fin.val h
            simpa using this
          omega
      have hprev : c (prev (⟨m + 1, hm⟩ : Fin (2 * n))) = c ⟨m + 1, hm⟩ := by
        by_contra hcon
        exact hi_not ((mem_starts_iff c _).mpr (Or.inr hcon))
      rw [prev_succ m hm] at hprev
      exact hprev
    have hall : ∀ (m : ℕ) (hm : m < 2 * n), m < n → c ⟨m, hm⟩ = c ⟨0, h2n⟩ :=
      eq_zero_of_step (N := n) h2n hstep
    apply hns
    intro j1 j2 hj1 hj2
    exact (hall j1.val j1.isLt hj1).trans (hall j2.val j2.isLt hj2).symm
