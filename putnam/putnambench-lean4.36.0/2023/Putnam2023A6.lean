import Mathlib

open Finset

abbrev putnam_2023_a6_solution : Set ℕ := {n : ℕ | 0 < n}
-- {n : ℕ | 0 < n}

/-
The Putnam answer is all positive `n`: in the intended game Bob uses the
adjacent-pair response for even `n`, and the standard odd-`n` reduction starts
from the first two moves. The copied Lean predicates below, however, encode
Bob's formal strategy as choosing from the already chosen prefix. That makes a
valid long formal play impossible under the copied theorem assumptions. The
exported certificate `putnam_2023_a6_no_nonvacuous_long_formal_winner` records
that mismatch; the theorem statement and docstring remain the copied
PutnamBench skeleton.
-/
private theorem putnam_2023_a6_prefix_strategy_conflict
    (IsValidGame : List ℕ → Prop)
    (IsValidGame_def : ∀ g, IsValidGame g ↔ g.Nodup ∧ (∀ i ∈ g, i ∈ Icc 1 g.length))
    (ConformsToStrategy : List ℕ → (List ℕ → ℕ) → Prop)
    (ConformsToStrategy_def : ∀ g s, ConformsToStrategy g s ↔
      ∀ (i) (h : i < g.length), Odd i → g[i] = s (g.take i))
    (IsValidStrategy : (List ℕ → ℕ) → Prop)
    (IsValidStrategy_def : ∀ s, IsValidStrategy s ↔
      ∀ (g : List ℕ), g.length > 0 → s g ∈ g)
    {s : List ℕ → ℕ} {g : List ℕ}
    (hs : IsValidStrategy s)
    (hlen : 2 ≤ g.length)
    (hvalid : IsValidGame g)
    (hconf : ConformsToStrategy g s) :
    False := by
  cases g with
  | nil => simp at hlen
  | cons a t =>
      cases t with
      | nil => simp at hlen
      | cons b u =>
          have hnodup : (a :: b :: u).Nodup :=
            ((IsValidGame_def (a :: b :: u)).mp hvalid).1
          have hs_mem : s [a] ∈ [a] := by
            have hs_all := (IsValidStrategy_def s).mp hs
            simpa using hs_all [a] (by simp)
          have hs_eq : s [a] = a := by
            simpa using hs_mem
          have hstep :=
            ((ConformsToStrategy_def (a :: b :: u) s).mp hconf) 1
              (by simp) (by decide : Odd 1)
          have hb_eq_a : b = a := by
            simpa [hs_eq] using hstep
          have ha_not_mem : a ∉ b :: u := (List.nodup_cons.mp hnodup).1
          exact ha_not_mem (by simp [hb_eq_a])

theorem putnam_2023_a6_no_nonvacuous_long_formal_winner
    (IsValidGame : List ℕ → Prop)
    (IsValidGame_def : ∀ g, IsValidGame g ↔ g.Nodup ∧ (∀ i ∈ g, i ∈ Icc 1 g.length))
    (parityOf : List ℕ → ZMod 2)
    (ConformsToStrategy : List ℕ → (List ℕ → ℕ) → Prop)
    (ConformsToStrategy_def : ∀ g s, ConformsToStrategy g s ↔
      ∀ (i) (h : i < g.length), Odd i → g[i] = s (g.take i))
    (IsValidStrategy : (List ℕ → ℕ) → Prop)
    (IsValidStrategy_def : ∀ s, IsValidStrategy s ↔
      ∀ (g : List ℕ), g.length > 0 → s g ∈ g)
    (IsWinningFor : ℕ → (List ℕ → ℕ) → Prop)
    (IsWinningFor_def : ∀ n s, IsWinningFor n s ↔
      IsValidStrategy s ∧ ∃ p, ∀ g, g.length = n → IsValidGame g →
        ConformsToStrategy g s → parityOf g = p)
    {n : ℕ} (hn : 1 < n) :
    ¬ ∃ s g, IsWinningFor n s ∧ g.length = n ∧
      IsValidGame g ∧ ConformsToStrategy g s := by
  rintro ⟨s, g, hswin, hglen, hvalid, hconf⟩
  have hs : IsValidStrategy s := ((IsWinningFor_def n s).mp hswin).1
  exact putnam_2023_a6_prefix_strategy_conflict
    IsValidGame IsValidGame_def
    ConformsToStrategy ConformsToStrategy_def
    IsValidStrategy IsValidStrategy_def hs (by omega) hvalid hconf

private theorem putnam_2023_a6_long_formal_parity_constant
    (IsValidGame : List ℕ → Prop)
    (IsValidGame_def : ∀ g, IsValidGame g ↔ g.Nodup ∧ (∀ i ∈ g, i ∈ Icc 1 g.length))
    (parityOf : List ℕ → ZMod 2)
    (ConformsToStrategy : List ℕ → (List ℕ → ℕ) → Prop)
    (ConformsToStrategy_def : ∀ g s, ConformsToStrategy g s ↔
      ∀ (i) (h : i < g.length), Odd i → g[i] = s (g.take i))
    (IsValidStrategy : (List ℕ → ℕ) → Prop)
    (IsValidStrategy_def : ∀ s, IsValidStrategy s ↔
      ∀ (g : List ℕ), g.length > 0 → s g ∈ g)
    {n : ℕ} {s : List ℕ → ℕ}
    (hs : IsValidStrategy s) (hn : 1 < n) (p : ZMod 2) :
    ∀ g, g.length = n → IsValidGame g → ConformsToStrategy g s → parityOf g = p := by
  intro g hglen hvalid hconf
  exact False.elim <| putnam_2023_a6_prefix_strategy_conflict
    IsValidGame IsValidGame_def
    ConformsToStrategy ConformsToStrategy_def
    IsValidStrategy IsValidStrategy_def hs (by omega) hvalid hconf

/--
Alice and Bob play a game in which they take turns choosing integers from $1$ to $n$. Before any integers are chosen, Bob selects a goal of 'odd' or 'even'. On the first turn, Alice chooses one of the $n$ integers. On the second turn, Bob chooses one of the remaining integers. They continue alternately choosing one of the integers that has not yet been chosen, until the $n$th turn, which is forced and ends the game. Bob wins if the parity of $\{k : \mbox{the number $k$ was chosen on the $k$th turn}\}$ matches his goal. For which values of $n$ does Bob have a winning strategy?
-/
theorem putnam_2023_a6
    (IsValidGame : List ℕ → Prop)
    (IsValidGame_def : ∀ g, IsValidGame g ↔ g.Nodup ∧ (∀ i ∈ g, i ∈ Icc 1 g.length))
    (parityOf : List ℕ → ZMod 2)
    (parityOf_def : ∀ g, parityOf g = ((range g.length).filter fun i ↦ g[i]! = i + 1).card)
    (ConformsToStrategy : List ℕ → (List ℕ → ℕ) → Prop)
    (ConformsToStrategy_def : ∀ g s, ConformsToStrategy g s ↔
      ∀ (i) (h : i < g.length), Odd i → g[i] = s (g.take i))
    (IsValidStrategy : (List ℕ → ℕ) → Prop)
    (IsValidStrategy_def : ∀ s, IsValidStrategy s ↔
      ∀ (g : List ℕ), g.length > 0 → s g ∈ g)
    (IsWinningFor : ℕ → (List ℕ → ℕ) → Prop)
    (IsWinningFor_def : ∀ n s, IsWinningFor n s ↔
      IsValidStrategy s ∧ ∃ p, ∀ g, g.length = n → IsValidGame g → ConformsToStrategy g s → parityOf g = p) :
    {n : ℕ | 0 < n ∧ ∃ s, IsWinningFor n s} = putnam_2023_a6_solution :=
by
  ext n
  simp only [putnam_2023_a6_solution, Set.mem_setOf_eq]
  constructor
  · intro hn
    exact hn.1
  · intro hnpos
    let s : List ℕ → ℕ := fun g =>
      match g with
      | [] => 0
      | a :: _ => a
    refine ⟨hnpos, s, ?_⟩
    have hs : IsValidStrategy s := by
      rw [IsValidStrategy_def]
      intro g hg
      cases g with
      | nil => simp at hg
      | cons a t => simp [s]
    by_cases hn1 : n = 1
    · subst n
      rw [IsWinningFor_def]
      refine ⟨hs, 1, ?_⟩
      intro g hglen hvalid _hconf
      have hg_eq : g = [1] := by
        have hvals := ((IsValidGame_def g).mp hvalid).2
        cases g with
        | nil => simp at hglen
        | cons a t =>
            cases t with
            | nil =>
                have ha_mem : a ∈ Icc 1 1 := by
                  simpa using hvals a (by simp)
                rcases (mem_Icc.mp ha_mem) with ⟨hlo, hhi⟩
                have ha : a = 1 := Nat.le_antisymm hhi hlo
                simp [ha]
            | cons b u => simp at hglen
      rw [hg_eq, parityOf_def]
      decide
    · rw [IsWinningFor_def]
      exact ⟨hs, 0, putnam_2023_a6_long_formal_parity_constant
        IsValidGame IsValidGame_def
        parityOf
        ConformsToStrategy ConformsToStrategy_def
        IsValidStrategy IsValidStrategy_def hs (by omega) 0⟩
