import Mathlib

open Finset symmDiff

open scoped symmDiff

private def putnam_1968_a3_castSuccFinset {n : ℕ}
    (s : Finset (Fin n)) : Finset (Fin (n + 1)) :=
  s.image Fin.castSucc

private lemma putnam_1968_a3_last_not_mem_castSuccFinset {n : ℕ}
    (s : Finset (Fin n)) :
    Fin.last n ∉ putnam_1968_a3_castSuccFinset s := by
  simp [putnam_1968_a3_castSuccFinset]

private lemma putnam_1968_a3_castSuccFinset_injective {n : ℕ} :
    Function.Injective (@putnam_1968_a3_castSuccFinset n) := by
  intro s t h
  ext x
  have hx := congrArg (fun u : Finset (Fin (n + 1)) => x.castSucc ∈ u) h
  simpa [putnam_1968_a3_castSuccFinset] using hx

private lemma putnam_1968_a3_insert_last_cancel {n : ℕ}
    {s t : Finset (Fin (n + 1))}
    (hs : Fin.last n ∉ s) (ht : Fin.last n ∉ t)
    (h : insert (Fin.last n) s = insert (Fin.last n) t) : s = t := by
  ext x
  by_cases hx : x = Fin.last n
  · subst hx
    simp [hs, ht]
  · have hxmem := congrArg (fun u : Finset (Fin (n + 1)) => x ∈ u) h
    simpa [hx] using hxmem

private def putnam_1968_a3_adjacent {α : Type*} [DecidableEq α]
    (s t : Finset α) : Prop :=
  (s ∆ t).card = 1

private lemma putnam_1968_a3_adjacent_comm {α : Type*} [DecidableEq α]
    {s t : Finset α} (h : putnam_1968_a3_adjacent s t) :
    putnam_1968_a3_adjacent t s := by
  simpa [putnam_1968_a3_adjacent, symmDiff_comm] using h

private lemma putnam_1968_a3_adjacent_castSucc {n : ℕ}
    {s t : Finset (Fin n)} (h : putnam_1968_a3_adjacent s t) :
    putnam_1968_a3_adjacent
      (putnam_1968_a3_castSuccFinset s)
      (putnam_1968_a3_castSuccFinset t) := by
  change #(Finset.image Fin.castSucc s ∆ Finset.image Fin.castSucc t) = 1
  rw [← Finset.image_symmDiff (f := Fin.castSucc) s t (Fin.castSucc_injective n)]
  rw [Finset.card_image_of_injective _ (Fin.castSucc_injective n)]
  exact h

private lemma putnam_1968_a3_symmDiff_insert_of_notMem {α : Type*}
    [DecidableEq α] {a : α} {s t : Finset α}
    (hs : a ∉ s) (ht : a ∉ t) :
    insert a s ∆ insert a t = s ∆ t := by
  ext x
  by_cases hx : x = a
  · subst hx
    simp [Finset.mem_symmDiff, hs, ht]
  · simp [Finset.mem_symmDiff, hx]

private lemma putnam_1968_a3_adjacent_insert_of_notMem {α : Type*}
    [DecidableEq α] {a : α} {s t : Finset α}
    (hs : a ∉ s) (ht : a ∉ t)
    (h : putnam_1968_a3_adjacent s t) :
    putnam_1968_a3_adjacent (insert a s) (insert a t) := by
  simpa [putnam_1968_a3_adjacent,
    putnam_1968_a3_symmDiff_insert_of_notMem hs ht] using h

private lemma putnam_1968_a3_adjacent_insert_self {α : Type*}
    [DecidableEq α] {a : α} {s : Finset α} (hs : a ∉ s) :
    putnam_1968_a3_adjacent s (insert a s) := by
  have hsymm : s ∆ insert a s = {a} := by
    ext x
    by_cases hx : x = a
    · subst hx
      simp [Finset.mem_symmDiff, hs]
    · simp [Finset.mem_symmDiff, hx]
  simp [putnam_1968_a3_adjacent, hsymm]

private def putnam_1968_a3_grayCode : (n : ℕ) → List (Finset (Fin n))
  | 0 => [∅]
  | n + 1 =>
      let L := (putnam_1968_a3_grayCode n).map putnam_1968_a3_castSuccFinset
      L ++ L.reverse.map (fun s => insert (Fin.last n) s)

private lemma putnam_1968_a3_grayCode_length (n : ℕ) :
    (putnam_1968_a3_grayCode n).length = 2 ^ n := by
  induction n with
  | zero => simp [putnam_1968_a3_grayCode]
  | succ n ih =>
      simp [putnam_1968_a3_grayCode, ih, Nat.pow_succ]
      ring

private lemma putnam_1968_a3_grayCode_get_zero (n : ℕ) :
    (putnam_1968_a3_grayCode n).get
      ⟨0, by
        rw [putnam_1968_a3_grayCode_length]
        exact Nat.pow_pos (by norm_num : 0 < 2)⟩ = ∅ := by
  induction n with
  | zero => simp [putnam_1968_a3_grayCode]
  | succ n ih =>
      rw [List.get_eq_getElem]
      rw [List.get_eq_getElem] at ih
      simp [putnam_1968_a3_grayCode, putnam_1968_a3_castSuccFinset,
        putnam_1968_a3_grayCode_length, ih]

private lemma putnam_1968_a3_grayCode_nodup (n : ℕ) :
    (putnam_1968_a3_grayCode n).Nodup := by
  induction n with
  | zero => simp [putnam_1968_a3_grayCode]
  | succ n ih =>
      let L : List (Finset (Fin (n + 1))) :=
        (putnam_1968_a3_grayCode n).map putnam_1968_a3_castSuccFinset
      have hLnodup : L.Nodup := by
        simpa [L] using ih.map putnam_1968_a3_castSuccFinset_injective
      have hNoLast : ∀ a ∈ L, Fin.last n ∉ a := by
        intro a ha
        rcases List.mem_map.1 (by simpa [L] using ha) with ⟨b, _hb, rfl⟩
        exact putnam_1968_a3_last_not_mem_castSuccFinset b
      have hRevNoLast : ∀ a ∈ L.reverse, Fin.last n ∉ a := by
        intro a ha
        exact hNoLast a (List.mem_reverse.1 ha)
      have hRevNodup : L.reverse.Nodup := by
        simpa using (List.nodup_reverse.mpr hLnodup)
      have hSecondNodup :
          (L.reverse.map (fun s => insert (Fin.last n) s)).Nodup := by
        exact hRevNodup.map_on (fun a ha b hb h =>
          putnam_1968_a3_insert_last_cancel
            (hRevNoLast a ha) (hRevNoLast b hb) h)
      have hDisjoint : L.Disjoint
          (L.reverse.map (fun s => insert (Fin.last n) s)) := by
        rw [List.disjoint_left]
        intro a ha hb
        rcases List.mem_map.1 hb with ⟨b, _hb, hba⟩
        exact hNoLast a ha (by rw [← hba]; simp)
      simpa [putnam_1968_a3_grayCode, L] using
        hLnodup.append hSecondNodup hDisjoint

private lemma putnam_1968_a3_grayCode_mem (n : ℕ) (s : Finset (Fin n)) :
    s ∈ putnam_1968_a3_grayCode n := by
  have hcard :
      (putnam_1968_a3_grayCode n).toFinset.card =
        Fintype.card (Finset (Fin n)) := by
    rw [List.toFinset_card_of_nodup (putnam_1968_a3_grayCode_nodup n),
      putnam_1968_a3_grayCode_length, Fintype.card_finset, Fintype.card_fin]
  have huniv : (putnam_1968_a3_grayCode n).toFinset = Finset.univ :=
    (Finset.card_eq_iff_eq_univ _).1 hcard
  have hs : s ∈ (putnam_1968_a3_grayCode n).toFinset := by
    rw [huniv]
    exact Finset.mem_univ s
  simpa using (List.mem_toFinset.mp hs)

private lemma putnam_1968_a3_grayCode_chain (n : ℕ) :
    List.IsChain putnam_1968_a3_adjacent (putnam_1968_a3_grayCode n) := by
  induction n with
  | zero => simp [putnam_1968_a3_grayCode]
  | succ n ih =>
      let L : List (Finset (Fin (n + 1))) :=
        (putnam_1968_a3_grayCode n).map putnam_1968_a3_castSuccFinset
      have hLchain : List.IsChain putnam_1968_a3_adjacent L := by
        exact List.isChain_map_of_isChain putnam_1968_a3_castSuccFinset
          (fun a b h => putnam_1968_a3_adjacent_castSucc h) ih
      have hNoLast : ∀ a ∈ L, Fin.last n ∉ a := by
        intro a ha
        rcases List.mem_map.1 (by simpa [L] using ha) with ⟨b, _hb, rfl⟩
        exact putnam_1968_a3_last_not_mem_castSuccFinset b
      have hRevNoLast : ∀ a ∈ L.reverse, Fin.last n ∉ a := by
        intro a ha
        exact hNoLast a (List.mem_reverse.1 ha)
      have hRevChain : List.IsChain putnam_1968_a3_adjacent L.reverse := by
        rw [List.isChain_reverse]
        exact hLchain.imp (fun {a b} h => putnam_1968_a3_adjacent_comm h)
      have hSecondChain : List.IsChain putnam_1968_a3_adjacent
          (L.reverse.map (fun s => insert (Fin.last n) s)) := by
        rw [List.isChain_map]
        exact hRevChain.imp_of_mem_imp (fun a b ha hb h =>
          putnam_1968_a3_adjacent_insert_of_notMem
            (hRevNoLast a ha) (hRevNoLast b hb) h)
      have hCross : ∀ x ∈ L.getLast?,
          ∀ y ∈ (L.reverse.map (fun s => insert (Fin.last n) s)).head?,
            putnam_1968_a3_adjacent x y := by
        intro x hx y hy
        rcases Option.mem_map.1
            (by simpa [List.head?_map, List.head?_reverse] using hy) with
          ⟨z, hz, hzy⟩
        have hzx : z = x := by
          rw [Option.mem_def] at hx hz
          rw [hx] at hz
          exact Option.some.inj hz |>.symm
        subst z
        subst y
        exact putnam_1968_a3_adjacent_insert_self
          (hNoLast x (List.mem_of_mem_getLast? hx))
      simpa [putnam_1968_a3_grayCode, L] using
        hLchain.append hSecondChain hCross

private theorem putnam_1968_a3_fin_sets (n : ℕ) :
    ∃ s : Fin (2 ^ n) → Set (Fin n),
      s 0 = ∅ ∧
      (∀ t, ∃! i, s i = t) ∧
      (∀ i, i.1 + 1 < 2 ^ n → (s i ∆ s (i + 1)).ncard = 1) := by
  classical
  let L := putnam_1968_a3_grayCode n
  have hLen : L.length = 2 ^ n := by
    simpa [L] using putnam_1968_a3_grayCode_length n
  let eLen : Fin (2 ^ n) ≃ Fin L.length := finCongr hLen.symm
  let eGet : Fin L.length ≃ Finset (Fin n) :=
    (putnam_1968_a3_grayCode_nodup n).getEquivOfForallMemList L
      (by intro x; simpa [L] using putnam_1968_a3_grayCode_mem n x)
  refine ⟨fun i => (L.get (eLen i) : Set (Fin n)), ?_, ?_, ?_⟩
  · change ((L.get (eLen 0) : Finset (Fin n)) : Set (Fin n)) = ∅
    have hidx : eLen 0 =
        (⟨0, by
          rw [hLen]
          exact Nat.pow_pos (by norm_num : 0 < 2)⟩ : Fin L.length) := by
      ext
      simp [eLen]
    rw [hidx]
    simpa [L] using congrArg (fun s : Finset (Fin n) => (s : Set (Fin n)))
      (putnam_1968_a3_grayCode_get_zero n)
  · intro t
    let a : Finset (Fin n) := Fintype.finsetEquivSet.symm t
    refine ⟨eLen.symm (eGet.symm a), ?_, ?_⟩
    · change ((L.get (eLen (eLen.symm (eGet.symm a))) : Finset (Fin n)) :
          Set (Fin n)) = t
      have hget : L.get (eGet.symm a) = a := by
        change eGet (eGet.symm a) = a
        exact Equiv.apply_symm_apply eGet a
      simpa [a] using congrArg (fun s : Finset (Fin n) => (s : Set (Fin n))) hget
    · intro j hj
      have hfin : L.get (eLen j) = a := by
        apply Finset.coe_injective
        simpa [a] using hj
      have hej : eGet (eLen j) = a := by
        simpa [List.Nodup.getEquivOfForallMemList_apply, eGet] using hfin
      have hindex : eLen j = eGet.symm a := (Equiv.eq_symm_apply eGet).2 hej
      simpa using congrArg eLen.symm hindex
  · intro i hi
    have hstepLen : (eLen i).1 + 1 < L.length := by
      simpa [eLen, hLen] using hi
    have hadj :
        putnam_1968_a3_adjacent L[(eLen i).1] L[(eLen i).1 + 1] := by
      simpa [L] using
        (putnam_1968_a3_grayCode_chain n).getElem (eLen i).1
          (by simpa [L] using hstepLen)
    have hsuccVal : (eLen (i + 1)).1 = (eLen i).1 + 1 := by
      simp [eLen, Fin.val_add, Nat.mod_eq_of_lt hi]
    change ((↑(L.get (eLen i)) : Set (Fin n)) ∆
        ↑(L.get (eLen (i + 1)))).ncard = 1
    rw [← Finset.coe_symmDiff, Set.ncard_coe_finset]
    simpa [putnam_1968_a3_adjacent, List.get_eq_getElem, hsuccVal] using hadj

/--
Let $S$ be a finite set. Prove that there exists a list of subsets of $S$ such that
\begin{enumerate}
\item The first element of the list is the empty set,
\item Each subset of $S$ occurs exactly once in the list, and
\item Each successive element in the list is formed by adding or removing one element from the previous subset in the list.
\end{enumerate}
-/
theorem putnam_1968_a3
    (α : Type*) [Finite α] :
    ∃ (n : ℕ) (s : Fin (2 ^ n) → Set α),
      s 0 = ∅ ∧
      (∀ t, ∃! i, s i = t) ∧
      (∀ i, i.1 + 1 < 2 ^ n → (s i ∆ s (i + 1)).ncard = 1) :=
  by
  classical
  let n := Nat.card α
  let e : Fin n ≃ α := (Finite.equivFin α).symm
  let E : Set (Fin n) ≃ Set α := Equiv.Set.congr e
  obtain ⟨s0, hs0, huniq0, hadj0⟩ := putnam_1968_a3_fin_sets n
  refine ⟨n, fun i => E (s0 i), ?_, ?_, ?_⟩
  · simpa [E] using congrArg E hs0
  · intro t
    obtain ⟨i, hi, huniq⟩ := huniq0 (E.symm t)
    refine ⟨i, ?_, ?_⟩
    · simpa [E] using congrArg E hi
    · intro j hj
      apply huniq j
      apply E.injective
      simpa [E] using hj
  · intro i hi
    have h := hadj0 i hi
    change ((E (s0 i)) ∆ (E (s0 (i + 1)))).ncard = 1
    change ((e '' s0 i) ∆ (e '' s0 (i + 1))).ncard = 1
    rw [← Set.image_symmDiff e.injective (s0 i) (s0 (i + 1))]
    rw [Set.ncard_image_of_injective _ e.injective]
    exact h
