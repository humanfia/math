import Mathlib

open BigOperators Finset Matrix

private def putnam_2025_b4_rowRank (m : ℕ)
    (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ)
    (i j : Fin (m + 2)) : ℕ :=
  #{k : Fin (m + 2) | A i k ≠ 0 ∧ (k : ℕ) ≤ (j : ℕ)}

private def putnam_2025_b4_colRank (m : ℕ)
    (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ)
    (i j : Fin (m + 2)) : ℕ :=
  #{k : Fin (m + 2) | A k j ≠ 0 ∧ (k : ℕ) ≤ (i : ℕ)}

private lemma putnam_2025_b4_sum_ge (n : ℕ) (k : Fin n) :
    (∑ j : Fin n, if (k : ℕ) ≤ (j : ℕ) then 1 else 0) = n - (k : ℕ) := by
  have hsum :
      (∑ j : Fin n, if (k : ℕ) ≤ (j : ℕ) then 1 else 0) =
        #{j : Fin n | (k : ℕ) ≤ (j : ℕ)} := by
    simp
  rw [hsum]
  have hfilter :
      (Finset.univ.filter (fun j : Fin n => (k : ℕ) ≤ (j : ℕ))) = Finset.Ici k := by
    ext j
    simp [Finset.mem_Ici]
  rw [hfilter]
  simp

private lemma putnam_2025_b4_diag_bound
    (m : ℕ)
    (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ)
    (ha : ∀ (i j : Fin (m + 2)), (i : ℕ) + (j : ℕ) ≤ m → A i j = 0)
    (hb : ∀ (i : Fin (m + 1)) (j : Fin (m + 2)),
      A (Fin.succ i) j = A (Fin.castSucc i) j ∨
      A (Fin.succ i) j = A (Fin.castSucc i) j + 1)
    (hc : ∀ (i : Fin (m + 2)) (j : Fin (m + 1)),
      A i (Fin.succ j) = A i (Fin.castSucc j) ∨
      A i (Fin.succ j) = A i (Fin.castSucc j) + 1) :
    ∀ i j : Fin (m + 2), A i j ≤ (i : ℕ) + (j : ℕ) - m := by
  intro i j
  have hmain :
      ∀ s : ℕ, ∀ i j : Fin (m + 2),
        (i : ℕ) + (j : ℕ) = s → A i j ≤ (i : ℕ) + (j : ℕ) - m := by
    intro s
    induction s using Nat.strong_induction_on with
    | ind s ih =>
        intro i j hs
        by_cases hsm : s ≤ m
        · have hz : A i j = 0 := ha i j (by omega)
          omega
        · have hspos : m < (i : ℕ) + (j : ℕ) := by omega
          by_cases hi : i = 0
          · subst i
            have hj : j ≠ 0 := by
              intro hj
              subst j
              simp at hspos
            obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr hj
            have hstep :
                A 0 (Fin.succ j') ≤ A 0 (Fin.castSucc j') + 1 := by
              rcases hc 0 j' with h | h <;> omega
            have hlt :
                ((0 : Fin (m + 2)) : ℕ) + (Fin.castSucc j' : ℕ) < s := by
              simp at hs ⊢
              omega
            have hpred :
                A 0 (Fin.castSucc j') ≤
                  ((0 : Fin (m + 2)) : ℕ) + (Fin.castSucc j' : ℕ) - m :=
              ih _ hlt 0 (Fin.castSucc j') (by rfl)
            simp at hs ⊢
            omega
          · obtain ⟨i', rfl⟩ := Fin.exists_succ_eq.mpr hi
            have hstep :
                A (Fin.succ i') j ≤ A (Fin.castSucc i') j + 1 := by
              rcases hb i' j with h | h <;> omega
            have hlt :
                (Fin.castSucc i' : ℕ) + (j : ℕ) < s := by
              simp at hs ⊢
              omega
            have hpred :
                A (Fin.castSucc i') j ≤
                  (Fin.castSucc i' : ℕ) + (j : ℕ) - m :=
              ih _ hlt (Fin.castSucc i') j (by rfl)
            simp at hs ⊢
            omega
  exact hmain ((i : ℕ) + (j : ℕ)) i j rfl

private lemma putnam_2025_b4_row_rank_bound
    (m : ℕ)
    (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ)
    (hc : ∀ (i : Fin (m + 2)) (j : Fin (m + 1)),
      A i (Fin.succ j) = A i (Fin.castSucc j) ∨
      A i (Fin.succ j) = A i (Fin.castSucc j) + 1)
    (hdiag : ∀ i j : Fin (m + 2), A i j ≤ (i : ℕ) + (j : ℕ) - m) :
    ∀ i j : Fin (m + 2), A i j ≤ putnam_2025_b4_rowRank m A i j := by
  intro i j
  have hmain :
      ∀ t : ℕ, ∀ j : Fin (m + 2), (j : ℕ) = t →
        A i j ≤ putnam_2025_b4_rowRank m A i j := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
        intro j hjt
        by_cases ht0 : t = 0
        · have hj0 : (j : ℕ) = 0 := by omega
          have hA1 : A i j ≤ 1 := by
            have hd := hdiag i j
            have hiLt : (i : ℕ) < m + 2 := i.isLt
            omega
          by_cases hzero : A i j = 0
          · omega
          · have hpos : 0 < putnam_2025_b4_rowRank m A i j := by
              refine Finset.card_pos.mpr ⟨j, ?_⟩
              simp [hzero]
            omega
        · have hjne : j ≠ 0 := by
            intro hz
            subst j
            exact ht0 (by simpa using hjt.symm)
          obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr hjne
          by_cases hzero : A i (Fin.succ j') = 0
          · omega
          · have hstep :
                A i (Fin.succ j') ≤ A i (Fin.castSucc j') + 1 := by
              rcases hc i j' with h | h <;> omega
            have hlt : (Fin.castSucc j' : ℕ) < t := by
              simp at hjt ⊢
              omega
            have hprev :
                A i (Fin.castSucc j') ≤
                  putnam_2025_b4_rowRank m A i (Fin.castSucc j') :=
              ih _ hlt (Fin.castSucc j') rfl
            let prevSet : Finset (Fin (m + 2)) :=
              Finset.univ.filter
                (fun k => A i k ≠ 0 ∧ (k : ℕ) ≤ (Fin.castSucc j' : ℕ))
            let currSet : Finset (Fin (m + 2)) :=
              Finset.univ.filter
                (fun k => A i k ≠ 0 ∧ (k : ℕ) ≤ (Fin.succ j' : ℕ))
            have hnotmem : Fin.succ j' ∉ prevSet := by
              simp [prevSet]
            have hsubset : insert (Fin.succ j') prevSet ⊆ currSet := by
              intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hxprev
              · simp [currSet, hzero]
              · rcases Finset.mem_filter.mp hxprev with ⟨-, hxA, hxle⟩
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxA, ?_⟩
                simp at hxle ⊢
                omega
            have hcard :
                putnam_2025_b4_rowRank m A i (Fin.castSucc j') + 1 ≤
                  putnam_2025_b4_rowRank m A i (Fin.succ j') := by
              have hle := Finset.card_le_card hsubset
              have hinsert :
                  #(insert (Fin.succ j') prevSet) = #prevSet + 1 := by
                rw [Finset.card_insert_of_notMem hnotmem]
              change #prevSet + 1 ≤ #currSet
              simpa [hinsert, prevSet, currSet, putnam_2025_b4_rowRank] using hle
            omega
  exact hmain (j : ℕ) j rfl

private lemma putnam_2025_b4_col_rank_bound
    (m : ℕ)
    (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ)
    (hb : ∀ (i : Fin (m + 1)) (j : Fin (m + 2)),
      A (Fin.succ i) j = A (Fin.castSucc i) j ∨
      A (Fin.succ i) j = A (Fin.castSucc i) j + 1)
    (hdiag : ∀ i j : Fin (m + 2), A i j ≤ (i : ℕ) + (j : ℕ) - m) :
    ∀ i j : Fin (m + 2), A i j ≤ putnam_2025_b4_colRank m A i j := by
  intro i j
  have hmain :
      ∀ t : ℕ, ∀ i : Fin (m + 2), (i : ℕ) = t →
        A i j ≤ putnam_2025_b4_colRank m A i j := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
        intro i hit
        by_cases ht0 : t = 0
        · have hi0 : (i : ℕ) = 0 := by omega
          have hA1 : A i j ≤ 1 := by
            have hd := hdiag i j
            have hjLt : (j : ℕ) < m + 2 := j.isLt
            omega
          by_cases hzero : A i j = 0
          · omega
          · have hpos : 0 < putnam_2025_b4_colRank m A i j := by
              refine Finset.card_pos.mpr ⟨i, ?_⟩
              simp [hzero]
            omega
        · have hine : i ≠ 0 := by
            intro hz
            subst i
            exact ht0 (by simpa using hit.symm)
          obtain ⟨i', rfl⟩ := Fin.exists_succ_eq.mpr hine
          by_cases hzero : A (Fin.succ i') j = 0
          · omega
          · have hstep :
                A (Fin.succ i') j ≤ A (Fin.castSucc i') j + 1 := by
              rcases hb i' j with h | h <;> omega
            have hlt : (Fin.castSucc i' : ℕ) < t := by
              simp at hit ⊢
              omega
            have hprev :
                A (Fin.castSucc i') j ≤
                  putnam_2025_b4_colRank m A (Fin.castSucc i') j :=
              ih _ hlt (Fin.castSucc i') rfl
            let prevSet : Finset (Fin (m + 2)) :=
              Finset.univ.filter
                (fun k => A k j ≠ 0 ∧ (k : ℕ) ≤ (Fin.castSucc i' : ℕ))
            let currSet : Finset (Fin (m + 2)) :=
              Finset.univ.filter
                (fun k => A k j ≠ 0 ∧ (k : ℕ) ≤ (Fin.succ i' : ℕ))
            have hnotmem : Fin.succ i' ∉ prevSet := by
              simp [prevSet]
            have hsubset : insert (Fin.succ i') prevSet ⊆ currSet := by
              intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hxprev
              · simp [currSet, hzero]
              · rcases Finset.mem_filter.mp hxprev with ⟨-, hxA, hxle⟩
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxA, ?_⟩
                simp at hxle ⊢
                omega
            have hcard :
                putnam_2025_b4_colRank m A (Fin.castSucc i') j + 1 ≤
                  putnam_2025_b4_colRank m A (Fin.succ i') j := by
              have hle := Finset.card_le_card hsubset
              have hinsert :
                  #(insert (Fin.succ i') prevSet) = #prevSet + 1 := by
                rw [Finset.card_insert_of_notMem hnotmem]
              change #prevSet + 1 ≤ #currSet
              simpa [hinsert, prevSet, currSet, putnam_2025_b4_colRank] using hle
            omega
  exact hmain (i : ℕ) i rfl

private lemma putnam_2025_b4_sum_rowRank
    (m : ℕ)
    (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ) :
    (∑ i : Fin (m + 2), ∑ j : Fin (m + 2),
      putnam_2025_b4_rowRank m A i j) =
      ∑ i : Fin (m + 2), ∑ k : Fin (m + 2),
        if A i k ≠ 0 then (m + 2) - (k : ℕ) else 0 := by
  classical
  calc
    (∑ i : Fin (m + 2), ∑ j : Fin (m + 2),
      putnam_2025_b4_rowRank m A i j)
        = ∑ i : Fin (m + 2), ∑ j : Fin (m + 2), ∑ k : Fin (m + 2),
            if A i k ≠ 0 ∧ (k : ℕ) ≤ (j : ℕ) then 1 else 0 := by
          refine Finset.sum_congr rfl ?_
          intro i _
          refine Finset.sum_congr rfl ?_
          intro j _
          unfold putnam_2025_b4_rowRank
          rw [Finset.card_filter]
    _ = ∑ i : Fin (m + 2), ∑ k : Fin (m + 2), ∑ j : Fin (m + 2),
            if A i k ≠ 0 ∧ (k : ℕ) ≤ (j : ℕ) then 1 else 0 := by
          refine Finset.sum_congr rfl ?_
          intro i _
          simpa using
            (Finset.sum_comm
              (s := (Finset.univ : Finset (Fin (m + 2))))
              (t := (Finset.univ : Finset (Fin (m + 2))))
              (f := fun j k =>
                if A i k ≠ 0 ∧ (k : ℕ) ≤ (j : ℕ) then (1 : ℕ) else 0))
    _ = ∑ i : Fin (m + 2), ∑ k : Fin (m + 2),
          if A i k ≠ 0 then (m + 2) - (k : ℕ) else 0 := by
          refine Finset.sum_congr rfl ?_
          intro i _
          refine Finset.sum_congr rfl ?_
          intro k _
          by_cases h : A i k ≠ 0
          · simpa [h] using putnam_2025_b4_sum_ge (m + 2) k
          · simp [h]

private lemma putnam_2025_b4_sum_colRank
    (m : ℕ)
    (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ) :
    (∑ i : Fin (m + 2), ∑ j : Fin (m + 2),
      putnam_2025_b4_colRank m A i j) =
      ∑ i : Fin (m + 2), ∑ j : Fin (m + 2),
        if A i j ≠ 0 then (m + 2) - (i : ℕ) else 0 := by
  classical
  calc
    (∑ i : Fin (m + 2), ∑ j : Fin (m + 2),
      putnam_2025_b4_colRank m A i j)
        = ∑ i : Fin (m + 2), ∑ j : Fin (m + 2), ∑ k : Fin (m + 2),
            if A k j ≠ 0 ∧ (k : ℕ) ≤ (i : ℕ) then 1 else 0 := by
          refine Finset.sum_congr rfl ?_
          intro i _
          refine Finset.sum_congr rfl ?_
          intro j _
          unfold putnam_2025_b4_colRank
          rw [Finset.card_filter]
    _ = ∑ j : Fin (m + 2), ∑ i : Fin (m + 2), ∑ k : Fin (m + 2),
            if A k j ≠ 0 ∧ (k : ℕ) ≤ (i : ℕ) then 1 else 0 := by
          simpa using
            (Finset.sum_comm
              (s := (Finset.univ : Finset (Fin (m + 2))))
              (t := (Finset.univ : Finset (Fin (m + 2))))
              (f := fun i j =>
                ∑ k : Fin (m + 2),
                  if A k j ≠ 0 ∧ (k : ℕ) ≤ (i : ℕ) then (1 : ℕ) else 0))
    _ = ∑ j : Fin (m + 2), ∑ k : Fin (m + 2), ∑ i : Fin (m + 2),
            if A k j ≠ 0 ∧ (k : ℕ) ≤ (i : ℕ) then 1 else 0 := by
          refine Finset.sum_congr rfl ?_
          intro j _
          simpa using
            (Finset.sum_comm
              (s := (Finset.univ : Finset (Fin (m + 2))))
              (t := (Finset.univ : Finset (Fin (m + 2))))
              (f := fun i k =>
                if A k j ≠ 0 ∧ (k : ℕ) ≤ (i : ℕ) then (1 : ℕ) else 0))
    _ = ∑ k : Fin (m + 2), ∑ j : Fin (m + 2), ∑ i : Fin (m + 2),
            if A k j ≠ 0 ∧ (k : ℕ) ≤ (i : ℕ) then 1 else 0 := by
          simpa using
            (Finset.sum_comm
              (s := (Finset.univ : Finset (Fin (m + 2))))
              (t := (Finset.univ : Finset (Fin (m + 2))))
              (f := fun j k =>
                ∑ i : Fin (m + 2),
                  if A k j ≠ 0 ∧ (k : ℕ) ≤ (i : ℕ) then (1 : ℕ) else 0))
    _ = ∑ i : Fin (m + 2), ∑ j : Fin (m + 2),
          if A i j ≠ 0 then (m + 2) - (i : ℕ) else 0 := by
          refine Finset.sum_congr rfl ?_
          intro i _
          refine Finset.sum_congr rfl ?_
          intro j _
          by_cases h : A i j ≠ 0
          · simpa [h] using putnam_2025_b4_sum_ge (m + 2) i
          · simp [h]

private lemma putnam_2025_b4_budget
    (m : ℕ)
    (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ)
    (ha : ∀ (i j : Fin (m + 2)), (i : ℕ) + (j : ℕ) ≤ m → A i j = 0)
    (N : ℕ)
    (hN : N = #{p : Fin (m + 2) × Fin (m + 2) | A p.1 p.2 ≠ 0}) :
    (∑ i : Fin (m + 2), ∑ j : Fin (m + 2),
        if A i j ≠ 0 then (m + 2) - (j : ℕ) else 0) +
      (∑ i : Fin (m + 2), ∑ j : Fin (m + 2),
        if A i j ≠ 0 then (m + 2) - (i : ℕ) else 0) +
      (∑ i : Fin (m + 2), ∑ j : Fin (m + 2),
        if A i j ≠ 0 then (i : ℕ) + (j : ℕ) - m else 0) =
      (m + 4) * N := by
  classical
  have hcell : ∀ i j : Fin (m + 2),
      (if A i j ≠ 0 then (m + 2) - (j : ℕ) else 0) +
        (if A i j ≠ 0 then (m + 2) - (i : ℕ) else 0) +
        (if A i j ≠ 0 then (i : ℕ) + (j : ℕ) - m else 0) =
        if A i j ≠ 0 then m + 4 else 0 := by
    intro i j
    by_cases hA : A i j ≠ 0
    · have hgt : m < (i : ℕ) + (j : ℕ) := by
        by_contra hle
        exact hA (ha i j (Nat.le_of_not_gt hle))
      have hi : (i : ℕ) < m + 2 := i.isLt
      have hj : (j : ℕ) < m + 2 := j.isLt
      simp [hA]
      omega
    · simp [hA]
  rw [hN]
  calc
    (∑ i : Fin (m + 2), ∑ j : Fin (m + 2),
        if A i j ≠ 0 then (m + 2) - (j : ℕ) else 0) +
      (∑ i : Fin (m + 2), ∑ j : Fin (m + 2),
        if A i j ≠ 0 then (m + 2) - (i : ℕ) else 0) +
      (∑ i : Fin (m + 2), ∑ j : Fin (m + 2),
        if A i j ≠ 0 then (i : ℕ) + (j : ℕ) - m else 0)
        = ∑ i : Fin (m + 2), ∑ j : Fin (m + 2),
            ((if A i j ≠ 0 then (m + 2) - (j : ℕ) else 0) +
              (if A i j ≠ 0 then (m + 2) - (i : ℕ) else 0) +
              (if A i j ≠ 0 then (i : ℕ) + (j : ℕ) - m else 0)) := by
          simp_rw [← Finset.sum_add_distrib]
    _ = ∑ i : Fin (m + 2), ∑ j : Fin (m + 2),
          if A i j ≠ 0 then m + 4 else 0 := by
          refine Finset.sum_congr rfl ?_
          intro i _
          refine Finset.sum_congr rfl ?_
          intro j _
          exact hcell i j
    _ = (m + 4) *
          #{p : Fin (m + 2) × Fin (m + 2) | A p.1 p.2 ≠ 0} := by
          rw [← Finset.sum_product'
            (s := (Finset.univ : Finset (Fin (m + 2))))
            (t := (Finset.univ : Finset (Fin (m + 2))))
            (f := fun i j => if A i j ≠ 0 then m + 4 else 0)]
          simp [Finset.sum_ite, Finset.sum_const, mul_comm]

/--
For $n \geq 2$, let $A = [a_{i,j}]_{i,j=1}^n$ be an $n$-by-$n$ matrix of nonnegative integers such that:
(a) $a_{i,j} = 0$ when $i + j \leq n$;
(b) $a_{i+1,j} \in \{a_{i,j}, a_{i,j} + 1\}$ when $1 \leq i \leq n-1$ and $1 \leq j \leq n$; and
(c) $a_{i,j+1} \in \{a_{i,j}, a_{i,j} + 1\}$ when $1 \leq i \leq n$ and $1 \leq j \leq n-1$.

Let $S$ be the sum of the entries of $A$, and let $N$ be the number of nonzero entries of $A$.
Prove that $S \leq \frac{(n+2)N}{3}$.
-/
theorem putnam_2025_b4
    (m : ℕ)
    (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ)
    (ha : ∀ (i j : Fin (m + 2)), (i : ℕ) + (j : ℕ) ≤ m → A i j = 0)
    (hb : ∀ (i : Fin (m + 1)) (j : Fin (m + 2)),
      A (Fin.succ i) j = A (Fin.castSucc i) j ∨
      A (Fin.succ i) j = A (Fin.castSucc i) j + 1)
    (hc : ∀ (i : Fin (m + 2)) (j : Fin (m + 1)),
      A i (Fin.succ j) = A i (Fin.castSucc j) ∨
      A i (Fin.succ j) = A i (Fin.castSucc j) + 1)
    (S : ℕ)
    (hS : S = ∑ i : Fin (m + 2), ∑ j : Fin (m + 2), A i j)
    (N : ℕ)
    (hN : N = #{p : Fin (m + 2) × Fin (m + 2) | A p.1 p.2 ≠ 0}) :
    3 * S ≤ (m + 4) * N := by
  classical
  have hdiag := putnam_2025_b4_diag_bound m A ha hb hc
  have hrowPoint := putnam_2025_b4_row_rank_bound m A hc hdiag
  have hcolPoint := putnam_2025_b4_col_rank_bound m A hb hdiag
  have hrow :
      S ≤ ∑ i : Fin (m + 2), ∑ j : Fin (m + 2),
        putnam_2025_b4_rowRank m A i j := by
    rw [hS]
    refine Finset.sum_le_sum ?_
    intro i _
    refine Finset.sum_le_sum ?_
    intro j _
    exact hrowPoint i j
  have hcol :
      S ≤ ∑ i : Fin (m + 2), ∑ j : Fin (m + 2),
        putnam_2025_b4_colRank m A i j := by
    rw [hS]
    refine Finset.sum_le_sum ?_
    intro i _
    refine Finset.sum_le_sum ?_
    intro j _
    exact hcolPoint i j
  have hdiagSum :
      S ≤ ∑ i : Fin (m + 2), ∑ j : Fin (m + 2),
        if A i j ≠ 0 then (i : ℕ) + (j : ℕ) - m else 0 := by
    rw [hS]
    refine Finset.sum_le_sum ?_
    intro i _
    refine Finset.sum_le_sum ?_
    intro j _
    by_cases hA : A i j ≠ 0
    · simpa [hA] using hdiag i j
    · have hz : A i j = 0 := not_not.mp hA
      simp [hz]
  have hthree :
      3 * S ≤
        (∑ i : Fin (m + 2), ∑ j : Fin (m + 2),
          putnam_2025_b4_rowRank m A i j) +
        (∑ i : Fin (m + 2), ∑ j : Fin (m + 2),
          putnam_2025_b4_colRank m A i j) +
        (∑ i : Fin (m + 2), ∑ j : Fin (m + 2),
          if A i j ≠ 0 then (i : ℕ) + (j : ℕ) - m else 0) := by
    omega
  have hbudget :
      (∑ i : Fin (m + 2), ∑ j : Fin (m + 2),
          putnam_2025_b4_rowRank m A i j) +
        (∑ i : Fin (m + 2), ∑ j : Fin (m + 2),
          putnam_2025_b4_colRank m A i j) +
        (∑ i : Fin (m + 2), ∑ j : Fin (m + 2),
          if A i j ≠ 0 then (i : ℕ) + (j : ℕ) - m else 0) =
        (m + 4) * N := by
    rw [putnam_2025_b4_sum_rowRank, putnam_2025_b4_sum_colRank]
    exact putnam_2025_b4_budget m A ha N hN
  rw [hbudget] at hthree
  exact hthree
