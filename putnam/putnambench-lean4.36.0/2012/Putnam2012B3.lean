import Mathlib

open Matrix Function Real

abbrev putnam_2012_b3_solution : Prop := True
-- True

private theorem putnam_2012_b3_hall_condition
    {n : ℕ} (hn : n ≥ 1)
    {matchups : Fin (2 * n - 1) → Fin (2 * n) → Fin (2 * n)}
    {wins : Fin (2 * n - 1) → Fin (2 * n) → Bool}
    (hmatchupsall : ∀ t1 t2, t1 ≠ t2 → ∃ d, matchups d t1 = t2)
    (hwins : ∀ d t, wins d t = !(wins d (matchups d t))) :
    ∀ A : Finset (Fin (2 * n - 1)),
      A.card ≤
        (A.biUnion fun d =>
          (Finset.univ : Finset (Fin (2 * n))).filter fun t => wins d t = true).card := by
  classical
  intro A
  let winners : Fin (2 * n - 1) → Finset (Fin (2 * n)) :=
    fun d => (Finset.univ : Finset (Fin (2 * n))).filter fun t => wins d t = true
  let W : Finset (Fin (2 * n)) := A.biUnion winners
  change A.card ≤ W.card
  by_contra hle
  have hlt : W.card < A.card := Nat.lt_of_not_ge hle
  have hAcard_le : A.card ≤ 2 * n - 1 := by
    simpa using (Finset.card_le_univ A)
  have hAcard_lt_teams : A.card < 2 * n := by
    omega
  have hWcard_lt_teams : W.card < 2 * n := lt_trans hlt hAcard_lt_teams
  have hWcard_lt_univ : W.card < (Finset.univ : Finset (Fin (2 * n))).card := by
    simpa using hWcard_lt_teams
  obtain ⟨t0, _ht0univ, ht0notW⟩ :=
    Finset.exists_mem_notMem_of_card_lt_card hWcard_lt_univ
  let C : Finset (Fin (2 * n)) := Finset.univ \ W
  have ht0C : t0 ∈ C := by
    simp [C, ht0notW]
  have hday_pos : 0 < 2 * n - 1 := by
    omega
  let defaultDay : Fin (2 * n - 1) := ⟨0, hday_pos⟩
  let dayOf : Fin (2 * n) → Fin (2 * n - 1) :=
    fun t => if h : t0 ≠ t then Classical.choose (hmatchupsall t0 t h) else defaultDay
  have hdayOf {t : Fin (2 * n)} (ht : t0 ≠ t) : matchups (dayOf t) t0 = t := by
    simp [dayOf, ht, Classical.choose_spec (hmatchupsall t0 t ht)]
  have hmaps : Set.MapsTo dayOf (C.erase t0 : Set (Fin (2 * n)))
      (((Finset.univ : Finset (Fin (2 * n - 1))) \ A : Finset (Fin (2 * n - 1))) :
        Set (Fin (2 * n - 1))) := by
    intro t ht
    have htC : t ∈ C := Finset.mem_of_mem_erase ht
    have htne' : t ≠ t0 := (Finset.mem_erase.mp ht).1
    have htne : t0 ≠ t := htne'.symm
    have htnotW : t ∉ W := by
      simpa [C] using htC
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
    intro hdayA
    have hplayed : matchups (dayOf t) t0 = t := hdayOf htne
    have hrel := hwins (dayOf t) t0
    rw [hplayed] at hrel
    have hwin_or : wins (dayOf t) t0 = true ∨ wins (dayOf t) t = true := by
      cases ht0win : wins (dayOf t) t0 <;> cases htwin : wins (dayOf t) t <;>
        simp [ht0win, htwin] at hrel ⊢
    rcases hwin_or with ht0win | htwin
    · have ht0W : t0 ∈ W := by
        change t0 ∈ A.biUnion winners
        exact Finset.mem_biUnion.mpr ⟨dayOf t, hdayA, by simp [winners, ht0win]⟩
      exact ht0notW ht0W
    · have htW : t ∈ W := by
        change t ∈ A.biUnion winners
        exact Finset.mem_biUnion.mpr ⟨dayOf t, hdayA, by simp [winners, htwin]⟩
      exact htnotW htW
  have hinj : (C.erase t0 : Set (Fin (2 * n))).InjOn dayOf := by
    intro t ht u hu htu
    have htne' : t ≠ t0 := (Finset.mem_erase.mp ht).1
    have hune' : u ≠ t0 := (Finset.mem_erase.mp hu).1
    have htplayed : matchups (dayOf t) t0 = t := hdayOf htne'.symm
    have huplayed : matchups (dayOf u) t0 = u := hdayOf hune'.symm
    calc
      t = matchups (dayOf t) t0 := htplayed.symm
      _ = matchups (dayOf u) t0 := by rw [htu]
      _ = u := huplayed
  have hcardinj :
      (C.erase t0).card ≤ (Finset.univ \ A : Finset (Fin (2 * n - 1))).card :=
    Finset.card_le_card_of_injOn dayOf hmaps hinj
  have hCcard : C.card = 2 * n - W.card := by
    change (Finset.univ \ W : Finset (Fin (2 * n))).card = 2 * n - W.card
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ W)]
    simp
  have houtsideDays :
      (Finset.univ \ A : Finset (Fin (2 * n - 1))).card = 2 * n - 1 - A.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A)]
    simp
  have hCerase : (C.erase t0).card = C.card - 1 := Finset.card_erase_of_mem ht0C
  have hineq : 2 * n - W.card - 1 ≤ 2 * n - 1 - A.card := by
    simpa [hCcard, houtsideDays, hCerase] using hcardinj
  omega

/--
A round-robin tournament of $2n$ teams lasted for $2n-1$ days, as follows. On each day, every team played one game against another team, with one team winning and one team losing in each of the $n$ games. Over the course of the tournament, each team played every other team exactly once. Can one necessarily choose one winning team from each day without choosing any team more than once?
-/
theorem putnam_2012_b3
(nmatchupsgames nmatchupsall : (n : ℕ) → (Fin (2 * n - 1) → (Fin (2 * n) → Fin (2 * n))) → Prop)
(nmatchupswins nmatchupswinschoices: (n : ℕ) → (Fin (2 * n - 1) → (Fin (2 * n) → Fin (2 * n))) → (Fin (2 * n - 1) → (Fin (2 * n) → Bool)) → Prop)
(hnmatchupsall : ∀ n matchups, nmatchupsall n matchups ↔ ∀ t1 t2, t1 ≠ t2 → (∃ d, matchups d t1 = t2))
(hnmatchupsgames : ∀ n matchups, nmatchupsgames n matchups ↔ ∀ d, ∀ t, matchups d t ≠ t ∧ matchups d (matchups d t) = t)
(hnmatchupswins : ∀ n matchups wins, nmatchupswins n matchups wins ↔ ∀ d t, wins d t = !(wins d (matchups d t)))
(hnmatchupswinschoices : ∀ n matchups wins, nmatchupswinschoices n matchups wins ↔ ∃ choices, (∀ d, wins d (choices d)) ∧ Function.Injective choices) :
  (∀ n ≥ 1, ∀ matchups wins,
    (nmatchupsgames n matchups ∧ nmatchupsall n matchups ∧ nmatchupswins n matchups wins) →
    nmatchupswinschoices n matchups wins)
  ↔ putnam_2012_b3_solution :=
by
  constructor
  · intro _h
    trivial
  · intro _htrue n hn matchups wins h
    classical
    have _hgames' : ∀ d, ∀ t, matchups d t ≠ t ∧ matchups d (matchups d t) = t :=
      (hnmatchupsgames n matchups).mp h.1
    have hmatchupsall' :
        ∀ t1 t2, t1 ≠ t2 → ∃ d, matchups d t1 = t2 :=
      (hnmatchupsall n matchups).mp h.2.1
    have hwins' : ∀ d t, wins d t = !(wins d (matchups d t)) :=
      (hnmatchupswins n matchups wins).mp h.2.2
    let winners : Fin (2 * n - 1) → Finset (Fin (2 * n)) :=
      fun d => (Finset.univ : Finset (Fin (2 * n))).filter fun t => wins d t = true
    have hHall :
        ∀ A : Finset (Fin (2 * n - 1)), A.card ≤ (A.biUnion winners).card := by
      intro A
      simpa [winners] using
        putnam_2012_b3_hall_condition (n := n) hn
          (matchups := matchups) (wins := wins) hmatchupsall' hwins' A
    obtain ⟨choices, hchoices_inj, hchoices_win⟩ :=
      (Finset.all_card_le_biUnion_card_iff_exists_injective winners).mp hHall
    exact (hnmatchupswinschoices n matchups wins).mpr
      ⟨choices, by
        constructor
        · intro d
          simpa [winners] using hchoices_win d
        · exact hchoices_inj⟩
