import Mathlib

open MvPolynomial Set

namespace Putnam2003A5
noncomputable section

private def partialSum (l : List ℤ) (j : ℕ) : ℤ :=
  (l.take (j + 1)).sum

private def listDyck (l : List ℤ) : Prop :=
  (∀ a ∈ l, a = -1 ∨ a = 1) ∧ l.sum = 0 ∧
    ∀ j, j < l.length → 0 ≤ partialSum l j

private def evenDownramp (l : List ℤ) (i j : ℕ) : Prop :=
  i < j ∧ j < l.length ∧ l.getD i 0 = 1 ∧
    (∀ k ∈ Finset.Ioc i j, l.getD k 0 = -1) ∧
    Even (j - i) ∧ partialSum l j = 0

private def listNoEven (l : List ℤ) : Prop :=
  ¬∃ i j, evenDownramp l i j

private def badEnds (l : List ℤ) : Finset ℕ := by
  classical
  exact
  (Finset.range l.length).filter fun j => ∃ i, evenDownramp l i j

private def lastBadEnd? (l : List ℤ) : Option ℕ :=
  if h : (badEnds l).Nonempty then some ((badEnds l).max' h) else none

private def negPrefixIndices (l : List ℤ) : Finset ℕ := by
  classical
  exact (Finset.range l.length).filter fun j => (l.take (j + 1)).sum = -1

private def firstNeg? (l : List ℤ) : Option ℕ :=
  if h : (negPrefixIndices l).Nonempty then some ((negPrefixIndices l).min' h) else none

private def decodeList (l : List ℤ) : List ℤ :=
  match firstNeg? (l.drop 1) with
  | none => l.drop 1
  | some j => (l.drop 1).eraseIdx j

private def insertAt (l : List ℤ) (i : ℕ) (a : ℤ) : List ℤ :=
  l.take i ++ [a] ++ l.drop i

private def embedList (l : List ℤ) : List ℤ :=
  match lastBadEnd? l with
  | none => [1, -1] ++ l
  | some j => 1 :: insertAt l (j + 1) (-1)

private def pathOfList {N : ℕ} (l : List ℤ) (h : l.length = N) : Fin N → ℤ :=
  fun i => l.get (Fin.cast h.symm i)

private lemma ofFn_pathOfList {N : ℕ} (l : List ℤ) (h : l.length = N) :
    List.ofFn (pathOfList l h) = l := by
  unfold pathOfList
  have hc := List.ofFn_congr h (l.get)
  simpa [List.ofFn_get] using hc.symm

private lemma pathOfList_eq_getD {N : ℕ} {l : List ℤ} (h : l.length = N)
    {r : ℕ} (hr : r < N) :
    pathOfList l h ⟨r, hr⟩ = l.getD r 0 := by
  unfold pathOfList
  rw [List.getD_eq_getElem]
  rfl

private lemma lastBadEnd?_some_mem {l : List ℤ} {j : ℕ}
    (h : lastBadEnd? l = some j) : j ∈ badEnds l := by
  unfold lastBadEnd? at h
  by_cases hne : (badEnds l).Nonempty
  · simp [hne] at h
    subst j
    exact Finset.max'_mem _ _
  · simp [hne] at h

private lemma lastBadEnd?_some_ge {l : List ℤ} {j t : ℕ}
    (h : lastBadEnd? l = some j) (ht : t ∈ badEnds l) : t ≤ j := by
  unfold lastBadEnd? at h
  by_cases hne : (badEnds l).Nonempty
  · simp [hne] at h
    subst j
    exact Finset.le_max' _ _ ht
  · simp [hne] at h

private lemma lastBadEnd?_none_not_mem {l : List ℤ} {j : ℕ}
    (h : lastBadEnd? l = none) : j ∉ badEnds l := by
  unfold lastBadEnd? at h
  by_cases hne : (badEnds l).Nonempty
  · simp [hne] at h
  · intro hj
    exact hne ⟨j, hj⟩

private lemma firstNeg?_eq_some_of_min {l : List ℤ} {j : ℕ}
    (hj : j ∈ negPrefixIndices l)
    (hmin : ∀ k ∈ negPrefixIndices l, j ≤ k) :
    firstNeg? l = some j := by
  unfold firstNeg?
  have hne : (negPrefixIndices l).Nonempty := ⟨j, hj⟩
  simp [hne]
  apply le_antisymm
  · exact Finset.min'_le _ _ hj
  · exact hmin _ (Finset.min'_mem _ _)

private lemma firstNeg?_cons_neg_one (l : List ℤ) :
    firstNeg? ((-1 : ℤ) :: l) = some 0 := by
  apply firstNeg?_eq_some_of_min
  · classical
    simp [negPrefixIndices]
  · intro k hk
    exact Nat.zero_le k

private lemma mem_badEnds_of_evenDownramp {l : List ℤ} {i j : ℕ}
    (h : evenDownramp l i j) : j ∈ badEnds l := by
  classical
  have hj : j < l.length := h.2.1
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, ⟨i, h⟩⟩

private lemma downramp_start_unique {l : List ℤ} {a b j : ℕ}
    (haj : a < j) (hbj : b < j)
    (ha : l.getD a 0 = 1) (hb : l.getD b 0 = 1)
    (hdowna : ∀ k ∈ Finset.Ioc a j, l.getD k 0 = -1)
    (hdownb : ∀ k ∈ Finset.Ioc b j, l.getD k 0 = -1) :
    a = b := by
  rcases lt_trichotomy a b with hab | heq | hba
  · have hbmem : b ∈ Finset.Ioc a j := by simp [hab, hbj.le]
    have hbneg := hdowna b hbmem
    omega
  · exact heq
  · have hamem : a ∈ Finset.Ioc b j := by simp [hba, haj.le]
    have haneg := hdownb a hamem
    omega

private lemma length_insertAt (l : List ℤ) (i : ℕ) (a : ℤ) :
    (insertAt l i a).length = l.length + 1 := by
  unfold insertAt
  by_cases hi : i ≤ l.length
  · simp [List.length_take, List.length_drop, Nat.min_eq_left hi]
    omega
  · have hle : l.length ≤ i := le_of_lt (Nat.lt_of_not_ge hi)
    simp [List.length_take, List.length_drop, Nat.min_eq_right hle]
    omega

private lemma sum_insertAt (l : List ℤ) (i : ℕ) (a : ℤ) :
    (insertAt l i a).sum = l.sum + a := by
  unfold insertAt
  rw [List.sum_append, List.sum_append]
  have hsum := List.sum_take_add_sum_drop l i
  simp only [List.sum_singleton]
  omega

private lemma sum_take_insertAt_of_le {l : List ℤ} {i q : ℕ} {a : ℤ}
    (hi : i ≤ l.length) (hq : q ≤ i) :
    ((insertAt l i a).take q).sum = (l.take q).sum := by
  unfold insertAt
  rw [show l.take i ++ [a] ++ l.drop i = l.take i ++ ([a] ++ l.drop i) by simp]
  rw [List.take_append_of_le_length]
  · rw [List.take_take, min_eq_left hq]
  · simpa [List.length_take, Nat.min_eq_left hi] using hq

private lemma take_drop_sum {l : List ℤ} {i r : ℕ} (hi : i ≤ l.length) :
    ((l.take i).sum + ((l.drop i).take r).sum) = (l.take (i + r)).sum := by
  have hlen : (l.take i).length = i := by simp [List.length_take, Nat.min_eq_left hi]
  have hlist : l.take (i + r) = l.take i ++ (l.drop i).take r := by
    nth_rw 1 [← List.take_append_drop i l]
    rw [List.take_append]
    simp [hlen]
  rw [hlist, List.sum_append]

private lemma sum_take_insertAt_of_gt {l : List ℤ} {i q : ℕ} {a : ℤ}
    (hi : i ≤ l.length) (hiq : i < q) :
    ((insertAt l i a).take q).sum = (l.take (q - 1)).sum + a := by
  unfold insertAt
  rw [show l.take i ++ [a] ++ l.drop i = l.take i ++ (a :: l.drop i) by simp]
  rw [List.take_append]
  have hlen : (l.take i).length = i := by simp [List.length_take, Nat.min_eq_left hi]
  simp [hlen]
  have htqi : List.take q (List.take i l) = List.take i l := by
    rw [List.take_of_length_le]
    simpa [hlen] using hiq.le
  rw [htqi]
  cases hqi : q - i with
  | zero => omega
  | succ r =>
      rw [List.take_succ_cons]
      have hir : i + r = q - 1 := by omega
      have hsum := take_drop_sum (l := l) (i := i) (r := r) hi
      rw [← hir, ← hsum]
      simp
      ring

private lemma eraseIdx_insertAt {l : List ℤ} {i : ℕ} {a : ℤ} (hi : i ≤ l.length) :
    (insertAt l i a).eraseIdx i = l := by
  induction i generalizing l with
  | zero =>
      simp [insertAt]
  | succ i ih =>
      cases l with
      | nil => simp at hi
      | cons x xs =>
          have hi' : i ≤ xs.length := by simpa using Nat.succ_le_succ_iff.mp hi
          simp [insertAt]
          simpa [insertAt] using ih (l := xs) hi'

private lemma firstNeg?_insertAt_of_lastBadEnd?_some {l : List ℤ} {J : ℕ}
    (hdy : listDyck l) (hlast : lastBadEnd? l = some J) :
    firstNeg? (insertAt l (J + 1) (-1)) = some (J + 1) := by
  classical
  have hJmem := lastBadEnd?_some_mem hlast
  have hJinfo : J ∈ Finset.range l.length ∧ ∃ i, evenDownramp l i J := by
    simpa [badEnds] using hJmem
  have hJlt : J < l.length := Finset.mem_range.mp hJinfo.1
  rcases hJinfo.2 with ⟨I, hIbad⟩
  have hJzero : partialSum l J = 0 := hIbad.2.2.2.2.2
  have hins : J + 1 ≤ l.length := by omega
  apply firstNeg?_eq_some_of_min
  · have hlen := length_insertAt l (J + 1) (-1)
    have hsum := sum_take_insertAt_of_gt (l := l) (i := J + 1) (q := J + 2) (a := (-1)) hins (by omega)
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · rw [Finset.mem_range, hlen]
      omega
    · simpa [partialSum, hsum, hJzero]
  · intro k hk
    have hkinfo : k ∈ Finset.range (insertAt l (J + 1) (-1)).length ∧
        (List.take (k + 1) (insertAt l (J + 1) (-1))).sum = -1 := by
      simpa [negPrefixIndices] using hk
    by_contra hlt
    have hklt : k < J + 1 := Nat.lt_of_not_ge hlt
    have hsum := sum_take_insertAt_of_le (l := l) (i := J + 1) (q := k + 1) (a := (-1)) hins (by omega)
    have hnon : 0 ≤ (l.take (k + 1)).sum := by
      have hkl : k < l.length := by omega
      simpa [partialSum] using hdy.2.2 k hkl
    have hneg := hkinfo.2
    rw [hsum] at hneg
    omega

private lemma eq_or_mem_of_mem_insertAt {l : List ℤ} {i : ℕ} {a b : ℤ}
    (h : a ∈ insertAt l i b) : a = b ∨ a ∈ l := by
  unfold insertAt at h
  simp only [List.mem_append, List.mem_singleton] at h
  rcases h with (htake | hb) | hdrop
  · exact Or.inr (List.mem_of_mem_take htake)
  · exact Or.inl hb
  · exact Or.inr (List.mem_of_mem_drop hdrop)

private lemma getD_insertAt_before {l : List ℤ} {i k : ℕ} {a : ℤ}
    (hi : i ≤ l.length) (hk : k < i) :
    (insertAt l i a).getD k 0 = l.getD k 0 := by
  unfold insertAt
  rw [show l.take i ++ [a] ++ l.drop i = l.take i ++ ([a] ++ l.drop i) by simp]
  rw [List.getD_append]
  · have hkt : k < (l.take i).length := by simpa [List.length_take, Nat.min_eq_left hi] using hk
    rw [List.getD_eq_getElem _ _ hkt]
    have hkl : k < l.length := lt_of_lt_of_le hk hi
    rw [List.getD_eq_getElem _ _ hkl]
    rw [List.getElem_take]
  · simpa [List.length_take, Nat.min_eq_left hi] using hk

private lemma getD_insertAt_self {l : List ℤ} {i : ℕ} {a : ℤ}
    (hi : i ≤ l.length) :
    (insertAt l i a).getD i 0 = a := by
  unfold insertAt
  rw [show l.take i ++ [a] ++ l.drop i = l.take i ++ ([a] ++ l.drop i) by simp]
  rw [List.getD_append_right]
  · simp [List.length_take, Nat.min_eq_left hi]
  · simp [List.length_take, Nat.min_eq_left hi]

private lemma getD_insertAt_after {l : List ℤ} {i k : ℕ} {a : ℤ}
    (hi : i ≤ l.length) (hk : i < k) :
    (insertAt l i a).getD k 0 = l.getD (k - 1) 0 := by
  unfold insertAt
  rw [show l.take i ++ [a] ++ l.drop i = l.take i ++ ([a] ++ l.drop i) by simp]
  rw [List.getD_append_right]
  · have hlen : (l.take i).length = i := by simp [List.length_take, Nat.min_eq_left hi]
    rw [hlen]
    have hki : k - i = (k - i - 1) + 1 := by omega
    rw [hki]
    simp
    rw [show i + (k - i - 1) = k - 1 by omega]
  · simpa [List.length_take, Nat.min_eq_left hi] using hk.le

private lemma partialSum_succ {l : List ℤ} {j : ℕ} (hj : j + 1 < l.length) :
    partialSum l (j + 1) = partialSum l j + l.getD (j + 1) 0 := by
  unfold partialSum
  rw [List.sum_take_succ l (j + 1) hj]
  rw [List.getD_eq_getElem l 0 hj]

private lemma next_step_one_of_partialSum_zero {l : List ℤ} (hdy : listDyck l)
    {j : ℕ} (hjzero : partialSum l j = 0) (hnext : j + 1 < l.length) :
    l.getD (j + 1) 0 = 1 := by
  have hmem : l.getD (j + 1) 0 ∈ l := by
    rw [List.getD_eq_getElem _ _ hnext]
    exact List.getElem_mem hnext
  rcases hdy.1 _ hmem with hneg | hpos
  · have hpref := hdy.2.2 (j + 1) hnext
    rw [partialSum_succ hnext, hjzero, hneg] at hpref
    norm_num at hpref
  · exact hpos

private lemma first_step_one_of_listDyck {l : List ℤ} (hdy : listDyck l)
    (hlen : 0 < l.length) : l.getD 0 0 = 1 := by
  cases l with
  | nil => cases hlen
  | cons x xs =>
      have hx : x = -1 ∨ x = 1 := hdy.1 x (by simp)
      rcases hx with hneg | hpos
      · have hpref := hdy.2.2 0 (by simp)
        simp [partialSum, hneg] at hpref
      · simp [hpos]

private lemma getD_pair_append_add_two (l : List ℤ) (k : ℕ) :
    ([1, -1] ++ l).getD (k + 2) 0 = l.getD k 0 := by
  rw [List.getD_append_right]
  · norm_num
  · simp

private lemma partialSum_pair_append_add_two (l : List ℤ) (k : ℕ) :
    partialSum ([1, -1] ++ l) (k + 2) = partialSum l k := by
  unfold partialSum
  rw [List.take_append]
  simp

private lemma listNoEven_pair_append_of_lastBadEnd?_none {l : List ℤ}
    (hdy : listDyck l) (hlast : lastBadEnd? l = none) :
    listNoEven ([1, -1] ++ l) := by
  rintro ⟨a, b, hbad⟩
  rcases hbad with ⟨hab, hblen, ha, hdown, heven, hzero⟩
  rcases b with _ | b1
  · omega
  rcases b1 with _ | b2
  · have ha0 : a = 0 := by omega
    subst a
    have hdiff : 1 - 0 = (1 : ℕ) := by norm_num
    rw [hdiff] at heven
    norm_num at heven
  have hbge : 2 ≤ b2 + 2 := by omega
  have hb2lt : b2 < l.length := by simpa using hblen
  by_cases ha_lt_two : a < 2
  · interval_cases a
    · have h2mem : 2 ∈ Finset.Ioc 0 (b2 + 2) := by simp [hbge]
      have h2 := hdown 2 h2mem
      have hllen : 0 < l.length := by omega
      have hfirst := first_step_one_of_listDyck hdy hllen
      rw [getD_pair_append_add_two l 0] at h2
      omega
    · norm_num at ha
  · let a' := a - 2
    let b' := b2
    have ha_eq : a = a' + 2 := by dsimp [a']; omega
    have hb_eq : b2 + 2 = b' + 2 := by rfl
    have ha' : l.getD a' 0 = 1 := by
      rw [ha_eq, getD_pair_append_add_two] at ha
      exact ha
    have hdown' : ∀ k ∈ Finset.Ioc a' b', l.getD k 0 = -1 := by
      intro k hk
      have hk' : k + 2 ∈ Finset.Ioc a (b2 + 2) := by
        simp at hk ⊢
        omega
      have hx := hdown (k + 2) hk'
      rwa [getD_pair_append_add_two] at hx
    have hpar : Even (b' - a') := by
      convert heven using 1; dsimp [a', b']; omega
    have hsum : partialSum l b' = 0 := by
      rw [show b2 + 2 = b' + 2 by rfl, partialSum_pair_append_add_two] at hzero
      exact hzero
    have hbadl : evenDownramp l a' b' := by
      refine ⟨?_, ?_, ha', hdown', hpar, hsum⟩
      · dsimp [a', b']; omega
      · dsimp [b']; exact hb2lt
    exact lastBadEnd?_none_not_mem hlast (mem_badEnds_of_evenDownramp hbadl)

private lemma listNoEven_insertAt_of_lastBadEnd?_some {l : List ℤ} {J : ℕ}
    (hdy : listDyck l) (hlast : lastBadEnd? l = some J) :
    listNoEven (1 :: insertAt l (J + 1) (-1)) := by
  classical
  have hJmem := lastBadEnd?_some_mem hlast
  have hJinfo : J ∈ Finset.range l.length ∧ ∃ i, evenDownramp l i J := by
    simpa [badEnds] using hJmem
  have hJlt : J < l.length := Finset.mem_range.mp hJinfo.1
  rcases hJinfo.2 with ⟨I, hIbad⟩
  rcases hIbad with ⟨hIJ, hJlen, hIstep, hIdown, hIeven, hJzero⟩
  let ins := J + 1
  have hins : ins ≤ l.length := by dsimp [ins]; omega
  have hnextJ : J + 1 < l.length ∨ J + 1 = l.length := by omega
  rintro ⟨a, b, hbad⟩
  rcases hbad with ⟨hab, hblen, ha, hdown, heven, hzero⟩
  rcases b with _ | B
  · omega
  -- `B` is the corresponding index in the tail `insertAt l ins (-1)`.
  by_cases hbefore : B < ins
  · have hq : B + 1 ≤ ins := by omega
    have hsum := sum_take_insertAt_of_le (l := l) (i := ins) (q := B + 1) (a := (-1)) hins hq
    dsimp [ins] at hsum
    have hnon : 0 ≤ (l.take (B + 1)).sum := by
      have hBlt : B < l.length := by dsimp [ins] at hbefore; omega
      simpa [partialSum] using hdy.2.2 B hBlt
    have hpos : 0 < 1 + (l.take (B + 1)).sum := by omega
    have hzero' : 1 + (l.take (B + 1)).sum = 0 := by
      simpa [partialSum, hsum] using hzero
    omega
  · have hBge : ins ≤ B := le_of_not_gt hbefore
    rcases lt_or_eq_of_le hBge with hafter | hBeq
    · -- Endpoint is after the inserted downstep.
      have hEndOrigLt : B - 1 < l.length := by
        have htlen := length_insertAt l ins (-1)
        simp at hblen
        dsimp [ins] at *
        omega
      by_cases ha_before_insert : a ≤ ins
      · -- A downrun crossing the old return would force a downstep immediately after a zero prefix.
        have hcross : J + 3 ∈ Finset.Ioc a (B + 1) := by
          simp
          dsimp [ins] at ha_before_insert hafter
          omega
        have hx := hdown (J + 3) hcross
        have hnext : J + 1 < l.length := by
          dsimp [ins] at hafter hEndOrigLt
          omega
        have hmust1 := next_step_one_of_partialSum_zero hdy hJzero hnext
        have hxrw : (1 :: insertAt l ins (-1)).getD (J + 3) 0 = l.getD (J + 1) 0 := by
          rw [List.getD_cons_succ, getD_insertAt_after]
          · simp
          · exact hins
          · dsimp [ins]; omega
        rw [hxrw, hmust1] at hx
        norm_num at hx
      · have ha_gt : ins < a := Nat.lt_of_not_ge ha_before_insert
        by_cases ha_insert : a = ins + 1
        · subst a
          have hself : (1 :: insertAt l ins (-1)).getD (ins + 1) 0 = -1 := by
            rw [List.getD_cons_succ, getD_insertAt_self hins]
          rw [hself] at ha
          norm_num at ha
        have ha_after : ins + 1 < a := by omega
        have hstartOrigLt : a - 2 < l.length := by
          have htlen := length_insertAt l ins (-1)
          simp at hblen
          dsimp [ins] at *
          omega
        let A := a - 2
        let E := B - 1
        have ha_eq : a = A + 2 := by dsimp [A]; omega
        have hb_eq : B + 1 = E + 2 := by dsimp [E]; omega
        have hAstep : l.getD A 0 = 1 := by
          rw [ha_eq] at ha
          rw [List.getD_cons_succ, getD_insertAt_after] at ha
          · simpa [A] using ha
          · exact hins
          · dsimp [ins, A]; omega
        have hAdown : ∀ k ∈ Finset.Ioc A E, l.getD k 0 = -1 := by
          intro k hk
          have hk' : k + 2 ∈ Finset.Ioc a (B + 1) := by
            simp at hk ⊢
            dsimp [A, E] at hk
            omega
          have hx := hdown (k + 2) hk'
          rw [List.getD_cons_succ, getD_insertAt_after] at hx
          · simpa [A] using hx
          · exact hins
          · have hk_left : A < k := (Finset.mem_Ioc.mp hk).1
            dsimp [A] at hk_left ha_after
            omega
        have hApar : Even (E - A) := by
          convert heven using 1; dsimp [A, E]; omega
        have hEsum : partialSum l E = 0 := by
          have hsum := sum_take_insertAt_of_gt (l := l) (i := ins) (q := B + 1) (a := (-1)) hins (by omega)
          dsimp [ins] at hsum
          have hBpos : 0 < B := by dsimp [ins] at hafter; omega
          simpa [partialSum, hsum, E, Nat.sub_add_cancel hBpos] using hzero
        have hEbad : evenDownramp l A E := by
          refine ⟨?_, ?_, hAstep, hAdown, hApar, hEsum⟩
          · dsimp [A, E]; omega
          · dsimp [E]; exact hEndOrigLt
        have hEle : E ≤ J := lastBadEnd?_some_ge hlast (mem_badEnds_of_evenDownramp hEbad)
        dsimp [E, ins] at hafter hEle
        omega
    · -- Endpoint is exactly the inserted downstep.
      subst B
      by_cases ha0 : a = 0
      · subst a
        have h1mem : 1 ∈ Finset.Ioc 0 (ins + 1) := by simp [ins]
        have hx := hdown 1 h1mem
        have hllen : 0 < l.length := by omega
        have hfirst := first_step_one_of_listDyck hdy hllen
        have hxrw : (1 :: insertAt l ins (-1)).getD 1 0 = l.getD 0 0 := by
          rw [List.getD_cons_succ]
          exact getD_insertAt_before hins (by dsimp [ins]; omega)
        rw [hxrw, hfirst] at hx
        norm_num at hx
      · have hapos : 0 < a := Nat.pos_of_ne_zero ha0
        let A := a - 1
        have ha_eq : a = A + 1 := by dsimp [A]; omega
        have hAleJ : A ≤ J := by
          dsimp [A, ins] at hab
          omega
        have hAlt : A < l.length := by omega
        have hAstep : l.getD A 0 = 1 := by
          rw [ha_eq] at ha
          rw [List.getD_cons_succ] at ha
          rw [getD_insertAt_before hins (by dsimp [A, ins] at hAleJ ⊢; omega)] at ha
          simpa [A] using ha
        have hAdown : ∀ k ∈ Finset.Ioc A J, l.getD k 0 = -1 := by
          intro k hk
          have hk' : k + 1 ∈ Finset.Ioc a (ins + 1) := by
            simp at hk ⊢
            dsimp [A, ins] at hk
            omega
          have hx := hdown (k + 1) hk'
          rw [List.getD_cons_succ] at hx
          rw [getD_insertAt_before hins (by
            have hk_right : k ≤ J := (Finset.mem_Ioc.mp hk).2
            dsimp [ins]
            omega)] at hx
          simpa [A] using hx
        have hAltJ : A < J := by
          by_contra hnot
          have hAJ : A = J := by omega
          have haJ : a = J + 1 := by dsimp [A] at hAJ ha_eq; omega
          have hdiff1 : ins + 1 - a = 1 := by dsimp [ins]; rw [haJ]; omega
          rw [hdiff1] at heven
          norm_num at heven
        have huniq := downramp_start_unique (l := l) (a := A) (b := I) (j := J)
          hAltJ hIJ hAstep hIstep hAdown hIdown
        have haI : a = I + 1 := by dsimp [A] at huniq ha_eq; omega
        have hdiff : ins + 1 - a = J - I + 1 := by dsimp [ins]; rw [haI]; omega
        rw [hdiff] at heven
        have hnot : ¬ Even (J - I + 1) := by
          rintro ⟨s, hs⟩
          rcases hIeven with ⟨t, ht⟩
          omega
        exact hnot heven

private lemma listNoEven_embedList {l : List ℤ} (hdy : listDyck l) :
    listNoEven (embedList l) := by
  unfold embedList
  cases hlast : lastBadEnd? l with
  | none =>
      simpa [hlast] using listNoEven_pair_append_of_lastBadEnd?_none hdy hlast
  | some J =>
      simpa [hlast] using listNoEven_insertAt_of_lastBadEnd?_some hdy hlast

private lemma decodeList_embedList {l : List ℤ} (hdy : listDyck l) :
    decodeList (embedList l) = l := by
  unfold decodeList embedList
  cases hlast : lastBadEnd? l with
  | none =>
      simp [firstNeg?_cons_neg_one]
  | some J =>
      have hJmem := lastBadEnd?_some_mem hlast
      have hJlt : J < l.length := by
        have hJinfo : J ∈ Finset.range l.length ∧ ∃ i, evenDownramp l i J := by
          simpa [badEnds] using hJmem
        exact Finset.mem_range.mp hJinfo.1
      have hins : J + 1 ≤ l.length := by omega
      simp [firstNeg?_insertAt_of_lastBadEnd?_some hdy hlast, eraseIdx_insertAt hins]

private lemma embedList_injective_of_listDyck {l₁ l₂ : List ℤ}
    (h₁ : listDyck l₁) (h₂ : listDyck l₂) (h : embedList l₁ = embedList l₂) :
    l₁ = l₂ := by
  have hd := congrArg decodeList h
  simpa [decodeList_embedList h₁, decodeList_embedList h₂] using hd

private lemma length_embedList {l : List ℤ} :
    (embedList l).length = l.length + 2 := by
  unfold embedList
  cases hlast : lastBadEnd? l with
  | none =>
      simp
  | some j =>
      have hjmem := lastBadEnd?_some_mem hlast
      have hjlt : j < l.length := by
        have hjinfo : j ∈ Finset.range l.length ∧ ∃ i, evenDownramp l i j := by
          simpa [badEnds] using hjmem
        exact Finset.mem_range.mp hjinfo.1
      simp [length_insertAt]

private lemma sum_embedList {l : List ℤ} (hdy : listDyck l) :
    (embedList l).sum = 0 := by
  unfold embedList
  cases hlast : lastBadEnd? l with
  | none =>
      simp [hdy.2.1]
  | some j =>
      have hjmem := lastBadEnd?_some_mem hlast
      have hjlt : j < l.length := by
        have hjinfo : j ∈ Finset.range l.length ∧ ∃ i, evenDownramp l i j := by
          simpa [badEnds] using hjmem
        exact Finset.mem_range.mp hjinfo.1
      simp [sum_insertAt, hdy.2.1]

private lemma listDyck_embedList {l : List ℤ} (hdy : listDyck l) :
    listDyck (embedList l) := by
  refine ⟨?_, sum_embedList hdy, ?_⟩
  · intro a ha
    unfold embedList at ha
    cases hlast : lastBadEnd? l with
    | none =>
        simp [hlast] at ha
        rcases ha with rfl | rfl | hl
        · simp
        · simp
        · exact hdy.1 a hl
    | some j =>
        simp [hlast] at ha
        rcases ha with rfl | htail
        · simp
        · rcases eq_or_mem_of_mem_insertAt htail with rfl | hl
          · simp
          · exact hdy.1 a hl
  · intro j hj
    unfold embedList at hj ⊢
    cases hlast : lastBadEnd? l with
    | none =>
        simp [hlast] at hj ⊢
        rcases j with _ | j
        · simp [partialSum]
        rcases j with _ | r
        · simp [partialSum]
        have hr : r < l.length := by omega
        have hnon := hdy.2.2 r hr
        simpa [partialSum, List.take_append, add_assoc] using hnon
    | some J =>
        have hJmem := lastBadEnd?_some_mem hlast
        have hJinfo : J ∈ Finset.range l.length ∧ ∃ i, evenDownramp l i J := by
          simpa [badEnds] using hJmem
        have hJlt : J < l.length := Finset.mem_range.mp hJinfo.1
        let i := J + 1
        have hi : i ≤ l.length := by dsimp [i]; omega
        have htlen : (insertAt l (J + 1) (-1)).length = l.length + 1 := length_insertAt l (J + 1) (-1)
        simp [hlast] at hj ⊢
        rcases j with _ | q
        · simp [partialSum]
        by_cases hq : q + 1 ≤ i
        · have hsum := sum_take_insertAt_of_le (l := l) (i := i) (q := q + 1) (a := (-1)) hi hq
          dsimp [i] at hsum
          have hqnon : 0 ≤ (l.take (q + 1)).sum := by
            have hq' : q < l.length := by omega
            simpa [partialSum] using hdy.2.2 q hq'
          simp [partialSum, hsum]
          omega
        · have hiq : i < q + 1 := Nat.lt_of_not_ge hq
          have hsum := sum_take_insertAt_of_gt (l := l) (i := i) (q := q + 1) (a := (-1)) hi hiq
          dsimp [i] at hsum hiq
          have hqbound : q ≤ l.length := by omega
          have hqnon : 0 ≤ (l.take q).sum := by
            have hqpos : 0 < q := by omega
            have hlt : q - 1 < l.length := by omega
            simpa [partialSum, Nat.sub_add_cancel hqpos] using hdy.2.2 (q - 1) hlt
          simpa [partialSum, hsum] using hqnon

private lemma sum_take_ofFn_eq_prefix {N : ℕ} (p : Fin N → ℤ) {j : ℕ} (hj : j < N) :
    (List.take (j + 1) (List.ofFn p)).sum =
      ∑ k : Fin N, if k ≤ ⟨j, hj⟩ then p k else 0 := by
  rw [List.sum_take_ofFn]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k _
  simp [Fin.le_def]

private lemma listDyck_of_fin {m : ℕ} {p : Fin (2 * m) → ℤ}
    (hp : range p ⊆ {-1, 1} ∧ ∑ k, p k = 0 ∧
      ∀ j, ∑ k, ite (k ≤ j) (p k) 0 ≥ 0) :
    listDyck (List.ofFn p) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    rw [List.mem_ofFn] at ha
    rcases ha with ⟨i, rfl⟩
    have hmem : p i ∈ ({-1, 1} : Set ℤ) := hp.1 ⟨i, rfl⟩
    simpa using hmem
  · simpa [List.sum_ofFn] using hp.2.1
  · intro j hj
    have hj' : j < 2 * m := by simpa [List.length_ofFn] using hj
    have hprefix := hp.2.2 ⟨j, hj'⟩
    simpa [partialSum, sum_take_ofFn_eq_prefix p hj'] using hprefix

private lemma fin_dyck_of_listDyck {m : ℕ} {l : List ℤ} (hlen : l.length = 2 * m)
    (hdy : listDyck l) :
    range (pathOfList l hlen) ⊆ {-1, 1} ∧
      ∑ k, pathOfList l hlen k = 0 ∧
      ∀ j, ∑ k, ite (k ≤ j) (pathOfList l hlen k) 0 ≥ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rintro a ⟨i, rfl⟩
    have hmem : pathOfList l hlen i ∈ l := by
      unfold pathOfList
      exact List.get_mem _ _
    have hv := hdy.1 _ hmem
    simpa using hv
  · have hsum := congrArg List.sum (ofFn_pathOfList l hlen)
    simpa [List.sum_ofFn, hdy.2.1] using hsum
  · intro j
    have hjlen : j.1 < l.length := by simp [hlen]
    have hnonneg := hdy.2.2 j.1 hjlen
    have hpref := sum_take_ofFn_eq_prefix (pathOfList l hlen) j.2
    rw [← hpref]
    simpa [partialSum, ofFn_pathOfList l hlen] using hnonneg

private lemma fin_noEven_of_listNoEven {m : ℕ} {l : List ℤ} (hlen : l.length = 2 * m)
    (hne : listNoEven l) :
    ¬∃ i j : Fin (2 * m), i < j ∧ pathOfList l hlen i = 1 ∧
      (∀ k ∈ Ioc i j, pathOfList l hlen k = -1) ∧
      Even (j.1 - i.1) ∧ ∑ k, ite (k ≤ j) (pathOfList l hlen k) 0 = 0 := by
  rintro ⟨i, j, hij, hi, hdown, heven, hsum⟩
  apply hne
  refine ⟨i.1, j.1, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, heven, ?_⟩
  · exact hij
  · simp [hlen]
  · simpa [pathOfList_eq_getD hlen i.2] using hi
  · intro k hk
    have hkinfo := Finset.mem_Ioc.mp hk
    have hklt : k < 2 * m := by omega
    let kk : Fin (2 * m) := ⟨k, hklt⟩
    have hkk : kk ∈ Ioc i j := by
      simp [kk, Set.mem_Ioc]
      omega
    have hv := hdown kk hkk
    simpa [kk, pathOfList_eq_getD hlen hklt] using hv
  · have hpref := sum_take_ofFn_eq_prefix (pathOfList l hlen) j.2
    rw [ofFn_pathOfList l hlen] at hpref
    simpa [partialSum] using hpref.trans hsum

end
end Putnam2003A5

open Putnam2003A5

set_option linter.unusedVariables false in
/--
A Dyck $n$-path is a lattice path of $n$ upsteps $(1,1)$ and $n$ downsteps $(1,-1)$ that starts at the origin $O$ and never dips below the $x$-axis. A return is a maximal sequence of contiguous downsteps that terminates on the $x$-axis. Show that there is a one-to-one correspondence between the Dyck $n$-paths with no return of even length and the Dyck $(n-1)$-paths.
-/
theorem putnam_2003_a5
(n : ℕ) (npos : n > 0)
(dyckpath : (m : ℕ) → Set ((Fin (2 * m)) → ℤ))
(hdyckpath : dyckpath = fun m ↦ {p |
      range p ⊆ {-1, 1} ∧ ∑ k, p k = 0 ∧ ∀ j, ∑ k, ite (k ≤ j) (p k) 0 ≥ 0})
(noevenreturn : (m : ℕ) → Set ((Fin (2 * m)) → ℤ))
(hnoevenreturn : noevenreturn = fun m ↦ {p |
      ¬∃ i j, i < j ∧ p i = 1 ∧ (∀ k ∈ Ioc i j, p k = -1) ∧
            Even (j.1 - i.1) ∧ ∑ k, ite (k ≤ j) (p k) 0 = 0})
      : ∃ f : ((Fin (2 * n)) → ℤ) → (Fin (2 * (n - 1)) → ℤ),
            ∀ y ∈ dyckpath (n - 1), ∃! x, x ∈ dyckpath n ∩ noevenreturn n ∧ f x = y :=
by
  classical
  subst dyckpath
  subst noevenreturn
  cases n with
  | zero => omega
  | succ m =>
      cases m with
      | zero =>
          let y0 : Fin (2 * 0) → ℤ := fun i => nomatch i
          let x0 : Fin (2 * 1) → ℤ := pathOfList [1, -1] (by norm_num)
          refine ⟨fun _ => y0, ?_⟩
          intro y hy
          have hy0 : y = y0 := by
            ext i
            exact Fin.elim0 i
          subst y
          have hdyList : listDyck [1, -1] := by
            refine ⟨?_, ?_, ?_⟩
            · intro a ha
              simp at ha
              rcases ha with rfl | rfl <;> simp
            · norm_num
            · intro j hj
              have hj2 : j < 2 := by simpa using hj
              interval_cases j <;> norm_num [partialSum]
          have hxdy := fin_dyck_of_listDyck (m := 1) (l := [1, -1]) (by norm_num) hdyList
          have hxne := fin_noEven_of_listNoEven (m := 1) (l := [1, -1]) (by norm_num) (by
            intro h
            rcases h with ⟨i, j, hij, hjlen, hi, hdown, heven, hsum⟩
            have hj2 : j < 2 := by simpa using hjlen
            have hi2 : i < 2 := by omega
            interval_cases i
            all_goals
              interval_cases j
              all_goals
                simp at hij heven)
          refine ⟨x0, ?_, ?_⟩
          · constructor
            · exact ⟨hxdy, hxne⟩
            · rfl
          · intro z hz
            have hzdy := hz.1.1
            ext i
            fin_cases i
            · have hpref := hzdy.2.2 0
              have hzrange : z 0 = -1 ∨ z 0 = 1 := by
                have : z 0 ∈ ({-1, 1} : Set ℤ) := hzdy.1 ⟨0, rfl⟩
                simpa using this
              rcases hzrange with hzneg | hzpos
              · have h0 : (∑ k : Fin 2, ite (k ≤ 0) (z k) 0) = z 0 := by
                  norm_num [Fin.sum_univ_two]
                rw [h0, hzneg] at hpref
                norm_num at hpref
              · simp [x0, pathOfList, hzpos]
            · have hsum := hzdy.2.1
              have hz0 : z 0 = 1 := by
                have hpref := hzdy.2.2 0
                have hzrange : z 0 = -1 ∨ z 0 = 1 := by
                  have : z 0 ∈ ({-1, 1} : Set ℤ) := hzdy.1 ⟨0, rfl⟩
                  simpa using this
                rcases hzrange with hzneg | hzpos
                · have h0 : (∑ k : Fin 2, ite (k ≤ 0) (z k) 0) = z 0 := by
                    norm_num [Fin.sum_univ_two]
                  rw [h0, hzneg] at hpref
                  norm_num at hpref
                · exact hzpos
              have hz1 : z 1 = -1 := by
                rw [Fin.sum_univ_two] at hsum
                omega
              simp [x0, pathOfList, hz1]
      | succ r =>
          let m := r + 1
          let Dom := {p : Fin (2 * m) → ℤ //
            range p ⊆ {-1, 1} ∧ ∑ k, p k = 0 ∧
              ∀ j, ∑ k, ite (k ≤ j) (p k) 0 ≥ 0}
          let G : Set (Fin (2 * (m + 1)) → ℤ) :=
            {p | (range p ⊆ {-1, 1} ∧ ∑ k, p k = 0 ∧
              ∀ j, ∑ k, ite (k ≤ j) (p k) 0 ≥ 0) ∧
              ¬∃ i j, i < j ∧ p i = 1 ∧ (∀ k ∈ Ioc i j, p k = -1) ∧
                Even (j.1 - i.1) ∧ ∑ k, ite (k ≤ j) (p k) 0 = 0}
          let embed : Dom → {x // x ∈ G} := fun y =>
            let ly := List.ofFn y.1
            have hdy : listDyck ly := listDyck_of_fin y.2
            let lx := embedList ly
            have hlen : lx.length = 2 * (m + 1) := by
              have := length_embedList (l := ly)
              simpa [lx, ly, List.length_ofFn] using! this
            ⟨pathOfList lx hlen, by
              have hdyx := listDyck_embedList hdy
              have hnex := listNoEven_embedList hdy
              exact ⟨fin_dyck_of_listDyck hlen hdyx, fin_noEven_of_listNoEven hlen hnex⟩⟩
          have hemb_inj : Function.Injective embed := by
            intro a b hab
            apply Subtype.ext
            have hvals : (embed a).1 = (embed b).1 := congrArg Subtype.val hab
            have hlist : embedList (List.ofFn a.1) = embedList (List.ofFn b.1) := by
              have hcong := congrArg List.ofFn hvals
              dsimp [embed] at hcong
              rw [ofFn_pathOfList, ofFn_pathOfList] at hcong
              exact hcong
            have hda : listDyck (List.ofFn a.1) := listDyck_of_fin a.2
            have hdb : listDyck (List.ofFn b.1) := listDyck_of_fin b.2
            have hofn := embedList_injective_of_listDyck hda hdb hlist
            exact List.ofFn_inj.mp hofn
          let default : Fin (2 * m) → ℤ := fun _ => 0
          have hdefault : ¬ (range default ⊆ {-1, 1} ∧ ∑ k, default k = 0 ∧
              ∀ j, ∑ k, ite (k ≤ j) (default k) 0 ≥ 0) := by
            intro hd
            have hmem : default ⟨0, by omega⟩ ∈ ({-1, 1} : Set ℤ) := hd.1 ⟨⟨0, by omega⟩, rfl⟩
            norm_num [default] at hmem
          let f : (Fin (2 * (m + 1)) → ℤ) → (Fin (2 * m) → ℤ) := fun x =>
            if h : ∃ y : Dom, (embed y).1 = x then (Classical.choose h).1 else default
          refine ⟨f, ?_⟩
          intro y hy
          have hyD : range y ⊆ {-1, 1} ∧ ∑ k, y k = 0 ∧
              ∀ j, ∑ k, ite (k ≤ j) (y k) 0 ≥ 0 := by
            simpa [m] using hy
          let yy : Dom := ⟨y, hyD⟩
          refine ⟨(embed yy).1, ?_, ?_⟩
          · constructor
            · simpa [G] using (embed yy).2
            · have himg : ∃ y : Dom, (embed y).1 = (embed yy).1 := ⟨yy, rfl⟩
              change (if h : ∃ y : Dom, (embed y).1 = (embed yy).1 then (Classical.choose h).1 else default) = y
              simp [himg]
              let cy := Classical.choose himg
              have hcy : cy = yy := by
                apply hemb_inj
                apply Subtype.ext
                exact Classical.choose_spec himg
              change cy.1 = y
              rw [hcy]
          · intro x hx
            rcases hx with ⟨hxG, hfx⟩
            by_cases himg : ∃ y : Dom, (embed y).1 = x
            · simp [f, himg] at hfx
              let yx := Classical.choose himg
              change yx.1 = y at hfx
              have hyxval : yx.1 = y := hfx
              have hyx : yx = yy := by
                apply Subtype.ext
                exact hyxval
              have hxval : (embed yx).1 = x := Classical.choose_spec himg
              rw [← hxval, hyx]
            · simp [f, himg] at hfx
              subst y
              exact (hdefault hyD).elim
