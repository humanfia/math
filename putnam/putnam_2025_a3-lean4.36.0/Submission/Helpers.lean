import ChallengeDeps

open Finset Function

/-!
# Putnam 2025 A3: Bob wins

The strings of `n` digits in `{0,1,2}` are the vertices of a graph where two strings are
adjacent when they differ in exactly one position, by `1` (that is `0 ↔ 1` or `1 ↔ 2`).
A play of the game is a simple path starting at the all-zero string `initialState n`, and a
player who cannot move loses.

The key point is that all the strings except `initialState n` can be paired up so that paired
strings are adjacent: pair a nonzero string with the string obtained by flipping the *first*
nonzero digit between `1` and `2`.  This pairing is a fixed-point-free involution `mirror` of
the nonzero strings, and it gives Bob a mirroring strategy: whenever Alice moves to `v`, Bob
answers with `mirror v`, which is always unvisited.  Consequently Alice never has a winning
strategy (for any `n`, in particular for `n ≥ 1`).
-/

attribute [local instance] Classical.propDecidable

namespace Submission.Helpers

/-! ## The involution `1 ↔ 2` on `Fin 3` -/

/-- The involution of `Fin 3` fixing `0` and swapping `1` and `2`. -/
def flip3 (x : Fin 3) : Fin 3 := if x = 0 then 0 else if x = 1 then 2 else 1

lemma flip3_zero : flip3 0 = 0 := by simp [flip3]

lemma flip3_flip3 : ∀ x : Fin 3, flip3 (flip3 x) = x := by decide

lemma flip3_ne_zero : ∀ x : Fin 3, (flip3 x ≠ 0 ↔ x ≠ 0) := by decide

lemma flip3_eq_self : ∀ x : Fin 3, flip3 x = x → x = 0 := by decide

lemma flip3_val : ∀ x : Fin 3, x ≠ 0 → (x.val + 1 = (flip3 x).val ∨ (flip3 x).val + 1 = x.val) := by
  decide

/-! ## The pairing map on strings -/

/-- Flip the first nonzero digit between `1` and `2`; the all-zero string is fixed. -/
noncomputable def mirror {n : ℕ} (s : GameString n) : GameString n :=
  fun i => if ∀ j : Fin n, j < i → s j = 0 then flip3 (s i) else s i

lemma mirror_apply_def {n : ℕ} (s : GameString n) (i : Fin n) :
    mirror s i = if ∀ j : Fin n, j < i → s j = 0 then flip3 (s i) else s i := rfl

lemma mirror_apply_of_first {n : ℕ} {s : GameString n} {i : Fin n}
    (h : ∀ j : Fin n, j < i → s j = 0) : mirror s i = flip3 (s i) := by
  rw [mirror_apply_def, if_pos h]

lemma mirror_apply_of_not_first {n : ℕ} {s : GameString n} {i : Fin n}
    (h : ¬ ∀ j : Fin n, j < i → s j = 0) : mirror s i = s i := by
  rw [mirror_apply_def, if_neg h]

lemma mirror_apply_self_of_zero {n : ℕ} {s : GameString n} {i : Fin n} (h : s i = 0) :
    mirror s i = s i := by
  by_cases hc : ∀ j : Fin n, j < i → s j = 0
  · rw [mirror_apply_of_first hc, h, flip3_zero]
  · exact mirror_apply_of_not_first hc

lemma mirror_apply_self_of_exists_lt {n : ℕ} {s : GameString n} {i : Fin n}
    (h : ∃ j : Fin n, j < i ∧ s j ≠ 0) : mirror s i = s i := by
  rw [mirror_apply_of_not_first]
  rintro hc
  obtain ⟨j, hj, hsj⟩ := h
  exact hsj (hc j hj)

lemma mirror_ne_zero_iff {n : ℕ} {s : GameString n} {i : Fin n} :
    mirror s i ≠ 0 ↔ s i ≠ 0 := by
  by_cases hc : ∀ j : Fin n, j < i → s j = 0
  · rw [mirror_apply_of_first hc]
    exact flip3_ne_zero (s i)
  · rw [mirror_apply_of_not_first hc]

lemma mirror_eq_zero_iff {n : ℕ} {s : GameString n} :
    mirror s = initialState n ↔ s = initialState n := by
  constructor
  · intro h
    funext i
    by_contra hsi
    exact (mirror_ne_zero_iff.mpr hsi) (by rw [h]; rfl)
  · intro h
    rw [h]
    funext i
    exact mirror_apply_self_of_zero rfl

lemma eq_zero_of_mirror_eq_self {n : ℕ} {s : GameString n} (h : mirror s = s) :
    s = initialState n := by
  funext i
  have key : ∀ k : ℕ, ∀ i : Fin n, i.val = k → s i = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro i hik
      by_contra hsi
      by_cases hc : ∀ j : Fin n, j < i → s j = 0
      · have h2 : s i = flip3 (s i) := by
          rw [← mirror_apply_of_first hc]
          exact (congrFun h i).symm
        exact hsi (flip3_eq_self (s i) h2.symm)
      · push_neg at hc
        obtain ⟨j, hj, hsj⟩ := hc
        exact hsj (ih j.val (by omega) j rfl)
  exact key i.val i rfl

lemma mirror_ne_self {n : ℕ} {s : GameString n} (hs : s ≠ initialState n) : mirror s ≠ s :=
  fun h => hs (eq_zero_of_mirror_eq_self h)

lemma mirror_mirror {n : ℕ} (s : GameString n) : mirror (mirror s) = s := by
  funext i
  by_cases hsi : s i = 0
  · have hm : mirror s i = 0 := by rw [mirror_apply_self_of_zero hsi, hsi]
    rw [mirror_apply_self_of_zero hm, mirror_apply_self_of_zero hsi]
  · by_cases hc : ∀ j : Fin n, j < i → s j = 0
    · have h1 : mirror s i = flip3 (s i) := mirror_apply_of_first hc
      have h2 : ∀ j : Fin n, j < i → mirror s j = 0 := by
        intro j hj
        rw [mirror_apply_self_of_zero (hc j hj), hc j hj]
      have h3 : mirror s i ≠ 0 := by rw [h1]; exact (flip3_ne_zero (s i)).mpr hsi
      rw [mirror_apply_of_first h2, h1, flip3_flip3]
    · obtain ⟨j, hj, hsj⟩ : ∃ j : Fin n, j < i ∧ s j ≠ 0 := by
        by_contra hcon
        push_neg at hcon
        exact hc fun j hj => hcon j hj
      have hex : ∃ j : Fin n, j < i ∧ mirror s j ≠ 0 := ⟨j, hj, mirror_ne_zero_iff.mpr hsj⟩
      rw [mirror_apply_self_of_exists_lt hex, mirror_apply_of_not_first hc]

/-! ## `mirror` gives a legal move -/

lemma eq_zero_of_lt_of_ne_mirror {n : ℕ} {s : GameString n} {i : Fin n}
    (hi : s i ≠ mirror s i) : ∀ j : Fin n, j < i → s j = 0 := by
  by_contra hc
  exact hi (mirror_apply_of_not_first hc).symm

lemma ne_zero_of_ne_mirror {n : ℕ} {s : GameString n} {i : Fin n}
    (hi : s i ≠ mirror s i) : s i ≠ 0 := by
  intro h0
  exact hi (by rw [mirror_apply_self_of_zero h0])

lemma isValidMove_mirror {n : ℕ} {s : GameString n} (hs : s ≠ initialState n) :
    isValidMove s (mirror s) := by
  have hne : mirror s ≠ s := mirror_ne_self hs
  refine ⟨?_, ?_⟩
  · obtain ⟨i, hi⟩ : ∃ i : Fin n, s i ≠ mirror s i := by
      by_contra hc
      push_neg at hc
      exact hne (funext hc).symm
    refine ⟨i, hi, ?_⟩
    intro i' hi'
    rcases lt_trichotomy i i' with h | h | h
    · exact absurd (eq_zero_of_lt_of_ne_mirror hi' i h) (ne_zero_of_ne_mirror hi)
    · exact h.symm
    · exact absurd (eq_zero_of_lt_of_ne_mirror hi i' h) (ne_zero_of_ne_mirror hi')
  · intro i hi
    rw [mirror_apply_of_first (eq_zero_of_lt_of_ne_mirror hi)]
    exact flip3_val (s i) (ne_zero_of_ne_mirror hi)

/-! ## List bookkeeping -/

lemma nodup_append_singleton_iff {α : Type*} {l : List α} {a : α} :
    (l ++ [a]).Nodup ↔ a ∉ l ∧ l.Nodup := by
  rw [← List.concat_eq_append, List.nodup_concat]

lemma not_mem_of_nodup_append_singleton {α : Type*} {l : List α} {a : α}
    (h : (l ++ [a]).Nodup) : a ∉ l :=
  (nodup_append_singleton_iff.mp h).1

/-- A valid play uses no more than all the strings. -/
lemma length_lt_pow {n : ℕ} {play : List (GameString n)} (h : IsValidGamePlay play) :
    play.length < 3 ^ n := by
  have h2 : (initialState n :: play).length ≤ Fintype.card (Fin n → Fin 3) :=
    List.Nodup.length_le_card (α := Fin n → Fin 3) h.2
  have h3 : Fintype.card (Fin n → Fin 3) = 3 ^ n := by simp
  rw [h3] at h2
  simp only [List.length_cons] at h2
  omega

/-! ## Extending a game chain by one move -/

abbrev GameChainFrom {n : ℕ} (R : GameString n → GameString n → Prop)
    (a : GameString n) (l : List (GameString n)) : Prop := List.IsChain R (a :: l)

/-- The first move of a chain that visits `b :: l`: the chain from `a` moves from `a` to `b`. -/
lemma chainFrom_head {n : ℕ} {R : GameString n → GameString n → Prop} {a b : GameString n}
    {l : List (GameString n)} (h : GameChainFrom R a (b :: l)) : R a b := by
  cases h <;> assumption

/-- Enlarging a chain by one move at its end: if a chain from `a` visits `l ++ [b]` and `b`
moves to `c`, then it visits `l ++ [b, c]` as well. -/
lemma chainFrom_append_step {n : ℕ} {R : GameString n → GameString n → Prop}
    {b c : GameString n} (l : List (GameString n)) :
    ∀ {a : GameString n}, GameChainFrom R a (l ++ [b]) → R b c →
      GameChainFrom R a (l ++ [b, c]) := by
  induction l with
  | nil =>
      intro a h hb
      constructor
      · exact chainFrom_head h
      · constructor
        · exact hb
        · constructor
  | cons d l ih =>
      intro a h hb
      cases h
      constructor
      · assumption
      · exact ih ‹GameChainFrom R d (l ++ [b])› hb

/-- A position is *balanced* when the visited strings (the initial string and the play) are
closed under the pairing `mirror`. -/
def Balanced {n : ℕ} (play : List (GameString n)) : Prop :=
  ∀ v ∈ play, mirror v ∈ initialState n :: play

/-- **Bob's mirroring strategy.**  From a balanced position in which Alice is to move
(the play has even length at least two), Alice has no winning strategy. -/
lemma not_hasWinningStrategy_of_balanced {n : ℕ} :
    ∀ k : ℕ, ∀ play : List (GameString n),
      3 ^ n - play.length ≤ k → IsValidGamePlay play → play.length % 2 = 0 →
      2 ≤ play.length → Balanced play → ¬ HasWinningStrategy n play := by
  intro k
  induction k with
  | zero =>
      intro play hk hvalid _ _ _ _
      exfalso
      have hlt : play.length < 3 ^ n := length_lt_pow hvalid
      omega
  | succ k ih =>
      intro play hk hvalid heven hlen hclosed hH
      obtain ⟨s, hvalid_s, hrec⟩ :
          ∃ s : GameString n, IsValidGamePlay (play ++ [s]) ∧
            (∀ s', IsValidGamePlay (play ++ [s, s']) →
              HasWinningStrategy n (play ++ [s, s'])) := by
        cases hH with
        | win _ s h1 h2 => exact ⟨s, h1, h2⟩
      -- Bob answers the move to `s` by moving to `mirror s`
      have hs_ne : s ≠ initialState n := by
        intro hs
        exact (List.nodup_cons.mp hvalid_s.2).1 (by simp [hs])
      have hs_notin : s ∉ initialState n :: play :=
        not_mem_of_nodup_append_singleton (l := initialState n :: play) hvalid_s.2
      have hvalid_st : IsValidGamePlay (play ++ [s, mirror s]) := by
        refine ⟨?_, ?_⟩
        · exact chainFrom_append_step play hvalid_s.1 (isValidMove_mirror hs_ne)
        · show (initialState n :: (play ++ [s, mirror s])).Nodup
          have heq : initialState n :: (play ++ [s, mirror s]) =
              (initialState n :: (play ++ [s])) ++ [mirror s] := by
            simp [List.append_assoc]
          rw [heq, nodup_append_singleton_iff]
          refine ⟨?_, hvalid_s.2⟩
          intro hmem
          rcases List.mem_cons.mp hmem with h | h
          · exact hs_ne (mirror_eq_zero_iff.mp h)
          · rcases List.mem_append.mp h with h | h
            · have h1 : mirror (mirror s) ∈ initialState n :: play := hclosed (mirror s) h
              rw [mirror_mirror] at h1
              exact hs_notin h1
            · exact mirror_ne_self hs_ne (List.mem_singleton.mp h)
      have hclosed' : Balanced (play ++ [s, mirror s]) := by
        intro v hv
        rcases List.mem_append.mp hv with hv | hv
        · have h1 : mirror v ∈ initialState n :: play := hclosed v hv
          simp only [List.mem_cons, List.mem_append] at h1 ⊢
          tauto
        · rcases List.mem_cons.mp hv with rfl | hv
          · simp
          · rw [List.mem_singleton] at hv
            subst hv
            rw [mirror_mirror]
            simp
      have hlen' : 2 ≤ (play ++ [s, mirror s]).length := by simp
      have heven' : (play ++ [s, mirror s]).length % 2 = 0 := by
        have h2 : (play ++ [s, mirror s]).length = play.length + 2 := by simp
        omega
      have hk' : 3 ^ n - (play ++ [s, mirror s]).length ≤ k := by
        have hb : (play ++ [s, mirror s]).length < 3 ^ n := length_lt_pow hvalid_st
        have h2 : (play ++ [s, mirror s]).length = play.length + 2 := by simp
        omega
      exact ih (play ++ [s, mirror s]) hk' hvalid_st heven' hlen' hclosed'
        (hrec (mirror s) hvalid_st)

/-- **Alice never wins.**  After Alice's first move to `s`, Bob answers `mirror s`; the
resulting position is balanced, so Alice has no winning strategy from it. -/
theorem alice_loses (n : ℕ) : ¬ AliceHasWinningStrategy n := by
  intro h
  obtain ⟨s, hvalid_s, hrec⟩ :
      ∃ s : GameString n, IsValidGamePlay [s] ∧
        (∀ s', IsValidGamePlay [s, s'] → HasWinningStrategy n [s, s']) := by
    cases h with
    | win _ s h1 h2 => exact ⟨s, h1, h2⟩
  have hs_ne : s ≠ initialState n := by
    intro hs
    exact (List.nodup_cons.mp hvalid_s.2).1 (by simp [hs])
  have hvalid_st : IsValidGamePlay [s, mirror s] := by
    refine ⟨?_, ?_⟩
    · exact chainFrom_append_step [] hvalid_s.1 (isValidMove_mirror hs_ne)
    · show (initialState n :: [s, mirror s]).Nodup
      rw [List.nodup_cons]
      refine ⟨?_, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨fun h => hs_ne h.symm, fun h => hs_ne (mirror_eq_zero_iff.mp h.symm)⟩
      · rw [List.nodup_cons]
        refine ⟨?_, List.nodup_singleton _⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        exact fun h => mirror_ne_self hs_ne h.symm
  have hclosed : Balanced [s, mirror s] := by
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · simp
    · rw [mirror_mirror]
      simp
  exact not_hasWinningStrategy_of_balanced (3 ^ n) [s, mirror s] (Nat.sub_le _ _) hvalid_st
    (by simp) (by simp) hclosed (hrec (mirror s) hvalid_st)

end Submission.Helpers
