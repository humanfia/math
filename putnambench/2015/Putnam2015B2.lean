import Mathlib

abbrev putnam_2015_b2_solution : Prop := True
-- True

private theorem putnam_2015_b2_nextFrom_exists (r : Finset ℕ) (start : ℕ) :
    ∃ t : ℕ, start + t ∉ r := by
  by_cases hr : r.Nonempty
  · refine ⟨r.max' hr + 1, ?_⟩
    intro hmem
    have hle : start + (r.max' hr + 1) ≤ r.max' hr :=
      Finset.le_max' r (start + (r.max' hr + 1)) hmem
    omega
  · refine ⟨0, ?_⟩
    intro hmem
    exact hr ⟨start, hmem⟩

private def putnam_2015_b2_nextFrom (r : Finset ℕ) (start : ℕ) : ℕ :=
  start + Nat.find (putnam_2015_b2_nextFrom_exists r start)

private lemma putnam_2015_b2_nextFrom_not_mem (r : Finset ℕ) (start : ℕ) :
    putnam_2015_b2_nextFrom r start ∉ r := by
  simpa [putnam_2015_b2_nextFrom] using
    Nat.find_spec (putnam_2015_b2_nextFrom_exists r start)

private lemma putnam_2015_b2_start_le_nextFrom (r : Finset ℕ) (start : ℕ) :
    start ≤ putnam_2015_b2_nextFrom r start := by
  simp [putnam_2015_b2_nextFrom]

private lemma putnam_2015_b2_nextFrom_min (r : Finset ℕ) (start m : ℕ)
    (hstart : start ≤ m) (hm : m ∉ r) :
    putnam_2015_b2_nextFrom r start ≤ m := by
  have hfind_le :
      Nat.find (putnam_2015_b2_nextFrom_exists r start) ≤ m - start := by
    exact Nat.find_min' (putnam_2015_b2_nextFrom_exists r start)
      (by simpa [Nat.add_sub_cancel' hstart] using hm)
  dsimp [putnam_2015_b2_nextFrom]
  omega

private lemma putnam_2015_b2_mem_of_lt_nextFrom (r : Finset ℕ) (start m : ℕ)
    (hstart : start ≤ m) (hlt : m < putnam_2015_b2_nextFrom r start) :
    m ∈ r := by
  by_contra hm
  have hle := putnam_2015_b2_nextFrom_min r start m hstart hm
  omega

private lemma putnam_2015_b2_sInf_Ici_diff_finset_eq_nextFrom (r : Finset ℕ)
    (start : ℕ) (hstart_pos : 1 ≤ start)
    (hbefore : ∀ k : ℕ, 1 ≤ k → k < start → k ∈ r) :
    sInf (Set.Ici 1 \ (r : Set ℕ)) = putnam_2015_b2_nextFrom r start := by
  let S : Set ℕ := Set.Ici 1 \ (r : Set ℕ)
  have hmem : putnam_2015_b2_nextFrom r start ∈ S := by
    exact ⟨le_trans hstart_pos (putnam_2015_b2_start_le_nextFrom r start),
      putnam_2015_b2_nextFrom_not_mem r start⟩
  have hne : S.Nonempty := ⟨putnam_2015_b2_nextFrom r start, hmem⟩
  apply le_antisymm
  · exact Nat.sInf_le hmem
  · have hs : sInf S ∈ S := Nat.sInf_mem hne
    have hstart_le : start ≤ sInf S := by
      by_contra hlt
      have hlt' : sInf S < start := Nat.lt_of_not_ge hlt
      exact hs.2 (hbefore (sInf S) hs.1 hlt')
    exact putnam_2015_b2_nextFrom_min r start (sInf S) hstart_le hs.2

private lemma putnam_2015_b2_sInf_Ici_diff_finset_eq_of_first (r : Finset ℕ)
    (a : ℕ) (hapos : 1 ≤ a) (hanot : a ∉ r)
    (hbefore : ∀ k : ℕ, 1 ≤ k → k < a → k ∈ r) :
    sInf (Set.Ici 1 \ (r : Set ℕ)) = a := by
  let S : Set ℕ := Set.Ici 1 \ (r : Set ℕ)
  have hmem : a ∈ S := ⟨hapos, hanot⟩
  have hne : S.Nonempty := ⟨a, hmem⟩
  apply le_antisymm
  · exact Nat.sInf_le hmem
  · have hs : sInf S ∈ S := Nat.sInf_mem hne
    by_contra hlt
    have hlt' : sInf S < a := Nat.lt_of_not_ge hlt
    exact hs.2 (hbefore (sInf S) hs.1 hlt')

private lemma putnam_2015_b2_before_nextFrom_succ (r : Finset ℕ) (start : ℕ)
    (hbefore : ∀ k : ℕ, 1 ≤ k → k < start → k ∈ r) :
    ∀ k : ℕ, 1 ≤ k → k < putnam_2015_b2_nextFrom r start + 1 →
      k ∈ insert (putnam_2015_b2_nextFrom r start) r := by
  intro k hkpos hklt
  by_cases hkeq : k = putnam_2015_b2_nextFrom r start
  · simp [hkeq]
  · have hklt_next : k < putnam_2015_b2_nextFrom r start := by omega
    by_cases hkstart : k < start
    · have hmem : k ∈ r := hbefore k hkpos hkstart
      simp [hmem]
    · have hstartle : start ≤ k := le_of_not_gt hkstart
      have hmem : k ∈ r :=
        putnam_2015_b2_mem_of_lt_nextFrom r start k hstartle hklt_next
      simp [hmem]

private lemma putnam_2015_b2_encard_three_le_Ici_diff_finset (r : Finset ℕ) :
    (3 : ENat) ≤ (Set.Ici 1 \ (r : Set ℕ)).encard := by
  have hinf : (Set.Ici 1 \ (r : Set ℕ)).Infinite := by
    exact Set.Infinite.diff (Set.Ici_infinite (1 : ℕ)) (Finset.finite_toSet r)
  have htop : (Set.Ici 1 \ (r : Set ℕ)).encard = ⊤ :=
    Set.encard_eq_top_iff.mpr hinf
  rw [htop]
  exact le_top

private structure Putnam2015B2State where
  removed : Finset ℕ
  next : ℕ

private def Putnam2015B2State.Valid (st : Putnam2015B2State) : Prop :=
  1 ≤ st.next ∧ st.next ∉ st.removed ∧
    ∀ k : ℕ, 1 ≤ k → k < st.next → k ∈ st.removed

private def Putnam2015B2State.a (st : Putnam2015B2State) : ℕ := st.next
private def Putnam2015B2State.b (st : Putnam2015B2State) : ℕ :=
  putnam_2015_b2_nextFrom (insert st.a st.removed) (st.a + 1)
private def Putnam2015B2State.c (st : Putnam2015B2State) : ℕ :=
  putnam_2015_b2_nextFrom (insert st.b (insert st.a st.removed)) (st.b + 1)
private def Putnam2015B2State.sum (st : Putnam2015B2State) : ℕ :=
  st.a + st.b + st.c
private def Putnam2015B2State.step (st : Putnam2015B2State) : Putnam2015B2State :=
  let removed' := insert st.sum (insert st.c (insert st.b (insert st.a st.removed)))
  { removed := removed', next := putnam_2015_b2_nextFrom removed' (st.c + 1) }

private lemma Putnam2015B2State.valid_before_a_succ {st : Putnam2015B2State}
    (hv : st.Valid) :
    ∀ k : ℕ, 1 ≤ k → k < st.a + 1 → k ∈ insert st.a st.removed := by
  rcases hv with ⟨_, _, hbefore⟩
  intro k hkpos hklt
  by_cases hk : k = st.a
  · simp [hk]
  · have hklt' : k < st.a := by omega
    have hmem : k ∈ st.removed := hbefore k hkpos
      (by simpa [Putnam2015B2State.a] using hklt')
    simp [hmem]

private lemma Putnam2015B2State.valid_step {st : Putnam2015B2State} (hv : st.Valid) :
    st.step.Valid := by
  have hbeforeA := Putnam2015B2State.valid_before_a_succ hv
  have hbeforeB : ∀ k : ℕ, 1 ≤ k → k < st.b + 1 →
      k ∈ insert st.b (insert st.a st.removed) := by
    simpa [Putnam2015B2State.b] using
      putnam_2015_b2_before_nextFrom_succ (insert st.a st.removed) (st.a + 1) hbeforeA
  have hbeforeC : ∀ k : ℕ, 1 ≤ k → k < st.c + 1 →
      k ∈ insert st.c (insert st.b (insert st.a st.removed)) := by
    simpa [Putnam2015B2State.c] using
      putnam_2015_b2_before_nextFrom_succ
        (insert st.b (insert st.a st.removed)) (st.b + 1) hbeforeB
  let removed' := insert st.sum (insert st.c (insert st.b (insert st.a st.removed)))
  have hbeforeRemoved : ∀ k : ℕ, 1 ≤ k → k < st.c + 1 → k ∈ removed' := by
    intro k hkpos hklt
    have hmem := hbeforeC k hkpos hklt
    simp [removed', hmem]
  constructor
  · exact le_trans (by omega : 1 ≤ st.c + 1) (putnam_2015_b2_start_le_nextFrom removed' (st.c + 1))
  constructor
  · simpa [Putnam2015B2State.step, removed'] using
      putnam_2015_b2_nextFrom_not_mem removed' (st.c + 1)
  · intro k hkpos hklt
    by_cases hkc : k < st.c + 1
    · have hmem := hbeforeRemoved k hkpos hkc
      simpa [Putnam2015B2State.step, removed'] using hmem
    · have hstartle : st.c + 1 ≤ k := le_of_not_gt hkc
      have hmem : k ∈ removed' :=
        putnam_2015_b2_mem_of_lt_nextFrom removed' (st.c + 1) k hstartle
          (by simpa [Putnam2015B2State.step, removed'] using hklt)
      simpa [Putnam2015B2State.step, removed'] using hmem

private def putnam_2015_b2_initial : Putnam2015B2State :=
  { removed := ∅, next := 1 }

private def putnam_2015_b2_stateAt : ℕ → Putnam2015B2State
  | 0 => putnam_2015_b2_initial
  | n + 1 => (putnam_2015_b2_stateAt n).step

private def putnam_2015_b2_sumAt (n : ℕ) : ℕ :=
  (putnam_2015_b2_stateAt n).sum

private lemma putnam_2015_b2_initial_valid : putnam_2015_b2_initial.Valid := by
  constructor
  · norm_num [putnam_2015_b2_initial]
  constructor
  · simp [putnam_2015_b2_initial]
  · intro k hkpos hklt
    exfalso
    simp [putnam_2015_b2_initial] at hklt
    omega

private lemma putnam_2015_b2_stateAt_valid :
    ∀ n : ℕ, (putnam_2015_b2_stateAt n).Valid := by
  intro n
  induction n with
  | zero => simpa [putnam_2015_b2_stateAt] using putnam_2015_b2_initial_valid
  | succ n ih => simpa [putnam_2015_b2_stateAt] using Putnam2015B2State.valid_step ih

private lemma putnam_2015_b2_state_selected
    (Smin3 : Set ℕ → (Fin 3 → ℕ))
    (hmin3 : ∀ S : Set ℕ, S.encard ≥ 3 →
      ((Smin3 S) 0 = sInf S ∧ (Smin3 S) 1 = sInf (S \ {(Smin3 S) 0}) ∧
        (Smin3 S) 2 = sInf (S \ {(Smin3 S) 0, (Smin3 S) 1})))
    (st : Putnam2015B2State) (hv : st.Valid) (S : Set ℕ)
    (hS : S = Set.Ici 1 \ (st.removed : Set ℕ)) :
    (Smin3 S) 0 = st.a ∧ (Smin3 S) 1 = st.b ∧ (Smin3 S) 2 = st.c := by
  have hbeforeA := Putnam2015B2State.valid_before_a_succ hv
  rcases hv with ⟨hnextpos, hnextnot, hbefore⟩
  have hcard : S.encard ≥ 3 := by
    rw [hS]
    exact putnam_2015_b2_encard_three_le_Ici_diff_finset st.removed
  have hmins := hmin3 S hcard
  have ha : (Smin3 S) 0 = st.a := by
    rw [hmins.1, hS]
    simpa [Putnam2015B2State.a] using
      putnam_2015_b2_sInf_Ici_diff_finset_eq_of_first
        st.removed st.next hnextpos hnextnot hbefore
  have hset1 : S \ {(Smin3 S) 0} =
      Set.Ici 1 \ ((insert st.a st.removed) : Finset ℕ) := by
    rw [ha, hS]
    ext x
    simp only [Set.mem_diff, Set.mem_Ici, Set.mem_singleton_iff, Finset.mem_coe,
      Finset.mem_insert]
    tauto
  have hb : (Smin3 S) 1 = st.b := by
    rw [hmins.2.1, hset1]
    simpa [Putnam2015B2State.b] using
      putnam_2015_b2_sInf_Ici_diff_finset_eq_nextFrom
        (insert st.a st.removed) (st.a + 1) (by omega) hbeforeA
  have hbeforeB : ∀ k : ℕ, 1 ≤ k → k < st.b + 1 →
      k ∈ insert st.b (insert st.a st.removed) := by
    simpa [Putnam2015B2State.b] using
      putnam_2015_b2_before_nextFrom_succ (insert st.a st.removed) (st.a + 1) hbeforeA
  have hset2 : S \ {(Smin3 S) 0, (Smin3 S) 1} =
      Set.Ici 1 \ ((insert st.b (insert st.a st.removed)) : Finset ℕ) := by
    rw [ha, hb, hS]
    ext x
    simp only [Set.mem_diff, Set.mem_Ici, Set.mem_insert_iff, Set.mem_singleton_iff,
      Finset.mem_coe, Finset.mem_insert]
    tauto
  have hc : (Smin3 S) 2 = st.c := by
    rw [hmins.2.2, hset2]
    simpa [Putnam2015B2State.c] using
      putnam_2015_b2_sInf_Ici_diff_finset_eq_nextFrom
        (insert st.b (insert st.a st.removed)) (st.b + 1) (by omega) hbeforeB
  exact ⟨ha, hb, hc⟩

private lemma putnam_2015_b2_state_sets_model
    (sets : ℕ → Set ℕ)
    (Smin3 : Set ℕ → (Fin 3 → ℕ))
    (sums : ℕ → ℕ)
    (hsets0 : sets 0 = Set.Ici 1)
    (hmin3 : ∀ S : Set ℕ, S.encard ≥ 3 →
      ((Smin3 S) 0 = sInf S ∧ (Smin3 S) 1 = sInf (S \ {(Smin3 S) 0}) ∧
        (Smin3 S) 2 = sInf (S \ {(Smin3 S) 0, (Smin3 S) 1})))
    (hsums : ∀ n : ℕ, sums n =
      (Smin3 (sets n)) 0 + (Smin3 (sets n)) 1 + (Smin3 (sets n)) 2)
    (hsetsn : ∀ n : ℕ, sets (n + 1) =
      sets n \ {(Smin3 (sets n)) 0, (Smin3 (sets n)) 1, (Smin3 (sets n)) 2, sums n}) :
    ∀ n : ℕ, sets n = Set.Ici 1 \ ((putnam_2015_b2_stateAt n).removed : Set ℕ) := by
  intro n
  induction n with
  | zero =>
      ext x
      simp [putnam_2015_b2_stateAt, putnam_2015_b2_initial, hsets0]
  | succ n ih =>
      have hv := putnam_2015_b2_stateAt_valid n
      rcases putnam_2015_b2_state_selected Smin3 hmin3
          (putnam_2015_b2_stateAt n) hv (sets n) ih with
        ⟨ha, hb, hc⟩
      have hsum : sums n = (putnam_2015_b2_stateAt n).sum := by
        rw [hsums n, ha, hb, hc]
        rfl
      rw [hsetsn n]
      rw [ha, hb, hc, hsum, ih]
      ext x
      simp [putnam_2015_b2_stateAt, Putnam2015B2State.step, Putnam2015B2State.sum,
        and_assoc, and_left_comm, and_comm]

private lemma putnam_2015_b2_state_sums_model
    (sets : ℕ → Set ℕ)
    (Smin3 : Set ℕ → (Fin 3 → ℕ))
    (sums : ℕ → ℕ)
    (hsets0 : sets 0 = Set.Ici 1)
    (hmin3 : ∀ S : Set ℕ, S.encard ≥ 3 →
      ((Smin3 S) 0 = sInf S ∧ (Smin3 S) 1 = sInf (S \ {(Smin3 S) 0}) ∧
        (Smin3 S) 2 = sInf (S \ {(Smin3 S) 0, (Smin3 S) 1})))
    (hsums : ∀ n : ℕ, sums n =
      (Smin3 (sets n)) 0 + (Smin3 (sets n)) 1 + (Smin3 (sets n)) 2)
    (hsetsn : ∀ n : ℕ, sets (n + 1) =
      sets n \ {(Smin3 (sets n)) 0, (Smin3 (sets n)) 1, (Smin3 (sets n)) 2, sums n}) :
    ∀ n : ℕ, sums n = putnam_2015_b2_sumAt n := by
  intro n
  have hsets := putnam_2015_b2_state_sets_model sets Smin3 sums hsets0 hmin3 hsums hsetsn n
  have hv := putnam_2015_b2_stateAt_valid n
  rcases putnam_2015_b2_state_selected Smin3 hmin3
      (putnam_2015_b2_stateAt n) hv (sets n) hsets with
    ⟨ha, hb, hc⟩
  rw [hsums n, ha, hb, hc]
  rfl

/--
Given a list of the positive integers $1,2,3,4,\dots$, take the first three numbers $1,2,3$ and their sum $6$ and cross all four numbers off the list. Repeat with the three smallest remaining numbers $4,5,7$ and their sum $16$. Continue in this way, crossing off the three smallest remaining numbers and their sum, and consider the sequence of sums produced: $6,16,27,36,\dots$. Prove or disprove that there is some number in the sequence whose base $10$ representation ends with $2015$.
-/
theorem putnam_2015_b2
(sets : ℕ → Set ℕ)
(Smin3 : Set ℕ → (Fin 3 → ℕ))
(sums : ℕ → ℕ)
(hsets0 : sets 0 = Set.Ici 1)
(hmin3 : ∀ S : Set ℕ, S.encard ≥ 3 → ((Smin3 S) 0 = sInf S ∧ (Smin3 S) 1 = sInf (S \ {(Smin3 S) 0}) ∧ (Smin3 S) 2 = sInf (S \ {(Smin3 S) 0, (Smin3 S) 1})))
(hsums : ∀ n : ℕ, sums n = (Smin3 (sets n)) 0 + (Smin3 (sets n)) 1 + (Smin3 (sets n)) 2)
(hsetsn : ∀ n : ℕ, sets (n + 1) = sets n \ {(Smin3 (sets n)) 0, (Smin3 (sets n)) 1, (Smin3 (sets n)) 2, sums n})
: (∃ n : ℕ, List.IsPrefix [5, 1, 0, 2] (Nat.digits 10 (sums n))) ↔ putnam_2015_b2_solution :=
by
  constructor
  · intro _
    trivial
  · intro _
    refine ⟨1201, ?_⟩
    have hsum1201 : sums 1201 = putnam_2015_b2_sumAt 1201 :=
      putnam_2015_b2_state_sums_model sets Smin3 sums hsets0 hmin3 hsums hsetsn 1201
    have hmodel : putnam_2015_b2_sumAt 1201 = 12015 := by
      native_decide
    rw [hsum1201, hmodel]
    native_decide
