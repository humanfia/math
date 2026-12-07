import Mathlib

open Finset Function

abbrev putnam_2025_a3_solution : ℕ → Prop := fun _ => False

def GameString (n : ℕ) := Fin n → Fin 3

def initialState (n : ℕ) : GameString n := fun _ => 0

def isValidMove {n : ℕ} (s1 s2 : GameString n) : Prop :=
  (∃! i : Fin n, s1 i ≠ s2 i) ∧
  ∀ i : Fin n, s1 i ≠ s2 i →
    ((s1 i).val + 1 = (s2 i).val ∨ (s2 i).val + 1 = (s1 i).val)

def IsValidGamePlay {n : ℕ} (play : List (GameString n)) : Prop :=
  (initialState n :: play).IsChain isValidMove ∧
  (initialState n :: play).Nodup

inductive HasWinningStrategy (n : ℕ) : List (GameString n) → Prop where
  | win (play : List (GameString n)) (s : GameString n) :
      IsValidGamePlay (play ++ [s]) →
      (∀ s', IsValidGamePlay (play ++ [s, s']) → HasWinningStrategy n (play ++ [s, s'])) →
      HasWinningStrategy n play

def AliceHasWinningStrategy (n : ℕ) : Prop := HasWinningStrategy n []

private def partnerDigit (a : Fin 3) : Fin 3 := if a = 1 then 2 else 1

private lemma partnerDigit_ne_zero {a : Fin 3} (ha : a ≠ 0) :
    partnerDigit a ≠ 0 := by
  fin_cases a <;> simp [partnerDigit] at *

private lemma partnerDigit_ne_self {a : Fin 3} (ha : a ≠ 0) :
    partnerDigit a ≠ a := by
  fin_cases a <;> simp [partnerDigit] at *

private lemma fin3_adj_of_ne_zero_ne {a b : Fin 3} (ha : a ≠ 0) (hb : b ≠ 0)
    (hne : a ≠ b) : a.val + 1 = b.val ∨ b.val + 1 = a.val := by
  fin_cases a <;> fin_cases b <;> simp at *

private def IsPair {n : ℕ} (s t : GameString n) : Prop :=
  ∃ i : Fin n,
    s i ≠ 0 ∧ t i ≠ 0 ∧ s i ≠ t i ∧
    (∀ j : Fin n, s j ≠ 0 → i ≤ j) ∧
    ∀ j : Fin n, j ≠ i → t j = s j

private lemma IsPair.left_ne_initial {n : ℕ} {s t : GameString n} (hp : IsPair s t) :
    s ≠ initialState n := by
  rcases hp with ⟨i, hsi, _hti, _hne, _hmin, _hsame⟩
  intro hs
  exact hsi (by rw [hs]; rfl)

private lemma IsPair.symm {n : ℕ} {s t : GameString n} (hp : IsPair s t) :
    IsPair t s := by
  rcases hp with ⟨i, hsi, hti, hne, hmin, hsame⟩
  refine ⟨i, hti, hsi, hne.symm, ?_, ?_⟩
  · intro j htj
    by_cases hji : j = i
    · simp [hji]
    · have hsj : s j ≠ 0 := by
        rwa [hsame j hji] at htj
      exact hmin j hsj
  · intro j hji
    exact (hsame j hji).symm

private lemma pair_index_unique {n : ℕ} {s : GameString n} {i k : Fin n}
    (hsi : s i ≠ 0) (hmini : ∀ j : Fin n, s j ≠ 0 → i ≤ j)
    (hsk : s k ≠ 0) (hmink : ∀ j : Fin n, s j ≠ 0 → k ≤ j) : i = k := by
  exact le_antisymm (hmini k hsk) (hmink i hsi)

private lemma fin3_forced_partner {a b c : Fin 3}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a ≠ b) (hac : a ≠ c) :
    b = c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp at *

private lemma IsPair.right_unique {n : ℕ} {s t u : GameString n}
    (hst : IsPair s t) (hsu : IsPair s u) : t = u := by
  rcases hst with ⟨i, hsi, hti, hne_i, hmin_i, hsame_i⟩
  rcases hsu with ⟨k, hsk, huk, hne_k, hmin_k, hsame_k⟩
  have hik : i = k := pair_index_unique hsi hmin_i hsk hmin_k
  funext j
  by_cases hji : j = i
  · subst j
    subst hik
    exact fin3_forced_partner hsi hti huk hne_i hne_k
  · have hjk : j ≠ k := by
      intro hjk
      exact hji (hjk.trans hik.symm)
    calc
      t j = s j := hsame_i j hji
      _ = u j := (hsame_k j hjk).symm

private lemma IsPair.validMove {n : ℕ} {s t : GameString n} (hp : IsPair s t) :
    isValidMove s t := by
  rcases hp with ⟨i, hsi, hti, hne, _hmin, hsame⟩
  constructor
  · refine ⟨i, hne, ?_⟩
    intro j hj
    by_contra hji
    exact hj (hsame j hji).symm
  · intro j hj
    have hji : j = i := by
      by_contra hji
      exact hj (hsame j hji).symm
    subst hji
    exact fin3_adj_of_ne_zero_ne hsi hti hne

private lemma IsPair.ne {n : ℕ} {s t : GameString n} (hp : IsPair s t) : s ≠ t := by
  rcases hp with ⟨i, _hsi, _hti, hne, _hmin, _hsame⟩
  intro hst
  exact hne (congr_fun hst i)

open Classical in
private lemma support_nonempty_of_ne_initial {n : ℕ} {s : GameString n}
    (hs : s ≠ initialState n) :
    (Finset.univ.filter fun i : Fin n => s i ≠ 0).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro hEmpty
  apply hs
  funext i
  by_contra hne
  have hne0 : s i ≠ 0 := by
    simpa [initialState] using hne
  have hmem : i ∈ (Finset.univ.filter fun i : Fin n => s i ≠ 0) := by
    simp [hne0]
  rw [hEmpty] at hmem
  simp at hmem

open Classical in
private lemma exists_pair_of_ne_initial {n : ℕ} {s : GameString n}
    (hs : s ≠ initialState n) : ∃ t : GameString n, IsPair s t := by
  let supp : Finset (Fin n) := Finset.univ.filter fun i : Fin n => s i ≠ 0
  have hsupp : supp.Nonempty := support_nonempty_of_ne_initial (s := s) hs
  let i : Fin n := supp.min' hsupp
  let t : GameString n := Function.update s i (partnerDigit (s i))
  have hi_mem : i ∈ supp := Finset.min'_mem supp hsupp
  have hsi : s i ≠ 0 := by
    simpa [supp] using hi_mem
  have hti : t i = partnerDigit (s i) := Function.update_self (β := fun _ => Fin 3) i _ s
  refine ⟨t, i, hsi, ?_, ?_, ?_, ?_⟩
  · rw [hti]; exact partnerDigit_ne_zero hsi
  · rw [hti]; exact (partnerDigit_ne_self hsi).symm
  · intro j hj
    have hj_mem : j ∈ supp := by
      simp [supp, hj]
    exact Finset.min'_le supp j hj_mem
  · intro j hj
    exact Function.update_of_ne hj (partnerDigit (s i)) s

private lemma isChain_append_pair {α : Type*} {R : α → α → Prop} {a x y : α}
    {l : List α} :
    List.IsChain R (a :: (l ++ [x])) → R x y → List.IsChain R (a :: (l ++ [x, y])) := by
  intro h hx
  rw [show a :: (l ++ [x, y]) = (a :: l) ++ x :: y :: [] by simp]
  rw [List.isChain_append_cons_cons]
  exact ⟨by simpa using h, hx, List.isChain_singleton y⟩

private lemma nodup_append_pair {α : Type*} [DecidableEq α] {init s t : α} {play : List α}
    (h : (init :: (play ++ [s])).Nodup) (htold : t ∉ init :: play) (hts : t ≠ s) :
    (init :: (play ++ [s, t])).Nodup := by
  have ht_old : t ≠ init ∧ t ∉ play := by
    simpa using htold
  have ht_not : t ∉ init :: (play ++ [s]) := by
    simp [List.mem_append, ht_old.1, ht_old.2, hts]
  have hconcat := h.concat ht_not
  simpa [List.append_assoc] using hconcat

private lemma validGamePlay_append_pair {n : ℕ} {play : List (GameString n)} {s t : GameString n}
    (hplay : IsValidGamePlay (play ++ [s])) (hp : IsPair s t)
    (htold : t ∉ initialState n :: play) : IsValidGamePlay (play ++ [s, t]) := by
  classical
  constructor
  · exact isChain_append_pair hplay.1 hp.validMove
  · exact nodup_append_pair hplay.2 htold (IsPair.ne hp).symm

private lemma last_not_mem_of_valid_append {n : ℕ} {play : List (GameString n)}
    {s : GameString n} (h : IsValidGamePlay (play ++ [s])) :
    s ∉ initialState n :: play := by
  classical
  have hnod : ((initialState n :: play) ++ [s]).Nodup := by
    simpa [List.append_assoc] using h.2
  rw [List.nodup_append] at hnod
  intro hsold
  exact (hnod.2.2 s hsold s (by simp)) rfl

private def PairClosed {n : ℕ} (play : List (GameString n)) : Prop :=
  ∀ {s t : GameString n}, IsPair s t → s ∈ initialState n :: play → t ∈ initialState n :: play

private lemma pairClosed_nil {n : ℕ} : PairClosed ([] : List (GameString n)) := by
  intro s _t hp hs
  simp at hs
  subst s
  exact False.elim (IsPair.left_ne_initial hp rfl)

private lemma pairClosed_extend {n : ℕ} {play : List (GameString n)} {s t : GameString n}
    (hclosed : PairClosed play) (hp : IsPair s t) : PairClosed (play ++ [s, t]) := by
  intro a b hab ha
  have ha_cases : a ∈ initialState n :: play ∨ a = s ∨ a = t := by
    simpa [List.mem_append, or_assoc] using ha
  rcases ha_cases with haold | has | hat
  · have hb_old : b ∈ initialState n :: play := hclosed hab haold
    simpa [List.mem_append, or_assoc] using Or.inl hb_old
  · subst a
    have hbt : t = b := IsPair.right_unique (s := s) (t := t) (u := b) hp hab
    subst b
    simp [List.mem_append]
  · subst a
    have hbs : s = b := IsPair.right_unique (s := t) (t := s) (u := b) (IsPair.symm hp) hab
    subst b
    simp [List.mem_append]

private theorem not_hasWinningStrategy_of_pairClosed {n : ℕ} {play : List (GameString n)}
    (hwin : HasWinningStrategy n play) : PairClosed play → False := by
  induction hwin with
  | win play s hvalid _hnext ih =>
      intro hclosed
      have hsold : s ∉ initialState n :: play := last_not_mem_of_valid_append hvalid
      have hs_ne_initial : s ≠ initialState n := by
        intro hs
        apply hsold
        simp [hs]
      rcases exists_pair_of_ne_initial hs_ne_initial with ⟨t, hpair⟩
      have htold : t ∉ initialState n :: play := by
        intro htmem
        have hs_mem : s ∈ initialState n :: play := hclosed (IsPair.symm hpair) htmem
        exact hsold hs_mem
      have hresponse : IsValidGamePlay (play ++ [s, t]) :=
        validGamePlay_append_pair hvalid hpair htold
      exact ih t hresponse (pairClosed_extend hclosed hpair)

private theorem not_alice_hasWinningStrategy (n : ℕ) : ¬ AliceHasWinningStrategy n := by
  intro h
  exact not_hasWinningStrategy_of_pairClosed h pairClosed_nil

/--
Alice and Bob play a game with a string of $n$ digits, each of which is restricted
to be 0, 1, or 2. Initially all the digits are 0. A legal move is to add or subtract 1
from one digit to create a new string that has not appeared before. A player with no
legal move loses, and the other player wins. Alice goes first, and the players alternate
moves. For each $n \ge 1$, determine which player has a strategy that guarantees winning.
-/
theorem putnam_2025_a3 (n : ℕ) (hn : 1 ≤ n) :
    putnam_2025_a3_solution n ↔ AliceHasWinningStrategy n := by
  have _hn_used : 1 ≤ n := hn
  constructor
  · intro h
    exact False.elim h
  · intro h
    exact False.elim (not_alice_hasWinningStrategy n h)
