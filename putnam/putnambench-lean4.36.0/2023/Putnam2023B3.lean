import Mathlib

open ProbabilityTheory Set MeasureTheory

private def putnam_2023_b3_canonicalZigZag {k : ℕ} [NeZero k] (y : Fin k → ℝ) : Prop :=
  k = 1 ∨ ((∀ i : Fin k, i + 1 < k → y (i + 1) ≠ y i)) ∧
    (∀ i : Fin k, i + 2 < k → (y (i + 2) < y (i + 1) ↔ y i < y (i + 1)))

private def putnam_2023_b3_canonicalGood
    (n k : ℕ) (x : Fin n → Icc (0 : ℝ) 1) : Prop :=
  ∃ h : NeZero k, ∃ i : Fin k ↪o Fin n,
    @putnam_2023_b3_canonicalZigZag k h ((↑) ∘ x ∘ i)

private noncomputable def putnam_2023_b3_canonicalLength
    (n : ℕ) (x : Fin n → Icc (0 : ℝ) 1) : ℕ := by
  classical
  exact Nat.findGreatest (fun k ↦ putnam_2023_b3_canonicalGood n k x) n

private def putnam_2023_b3_idx0 {n : ℕ} (i : Fin (n - 1)) : Fin n :=
  ⟨i.1, by omega⟩

private def putnam_2023_b3_idx1 {n : ℕ} (i : Fin (n - 1)) : Fin n :=
  ⟨i.1 + 1, by omega⟩

private noncomputable def putnam_2023_b3_adjSign {n : ℕ}
    (x : Fin n → Icc (0 : ℝ) 1) (i : Fin (n - 1)) : Bool :=
  ((x (putnam_2023_b3_idx0 i) : ℝ) < (x (putnam_2023_b3_idx1 i) : ℝ))

private noncomputable def putnam_2023_b3_adjSigns {n : ℕ}
    (x : Fin n → Icc (0 : ℝ) 1) : List Bool :=
  List.ofFn (putnam_2023_b3_adjSign x)

private noncomputable def putnam_2023_b3_zigzagStatistic {n : ℕ}
    (x : Fin n → Icc (0 : ℝ) 1) : ℕ :=
  ((putnam_2023_b3_adjSigns x).destutter (· ≠ ·)).length + 1

private def putnam_2023_b3_noAdjacentTies {n : ℕ}
    (x : Fin n → Icc (0 : ℝ) 1) : Prop :=
  ∀ i : Fin (n - 1),
    (x (putnam_2023_b3_idx0 i) : ℝ) ≠
      (x (putnam_2023_b3_idx1 i) : ℝ)

private def putnam_2023_b3_triple0 {n : ℕ} (i : Fin (n - 2)) : Fin n :=
  ⟨i.1, by omega⟩

private def putnam_2023_b3_triple1 {n : ℕ} (i : Fin (n - 2)) : Fin n :=
  ⟨i.1 + 1, by omega⟩

private def putnam_2023_b3_triple2 {n : ℕ} (i : Fin (n - 2)) : Fin n :=
  ⟨i.1 + 2, by omega⟩

private def putnam_2023_b3_edge0 {n : ℕ} (i : Fin (n - 2)) : Fin (n - 1) :=
  ⟨i.1, by omega⟩

private def putnam_2023_b3_edge1 {n : ℕ} (i : Fin (n - 2)) : Fin (n - 1) :=
  ⟨i.1 + 1, by omega⟩

private def putnam_2023_b3_localMaxAt {n : ℕ}
    (x : Fin n → Icc (0 : ℝ) 1) (i : Fin (n - 2)) : Prop :=
  (x (putnam_2023_b3_triple0 i) : ℝ) < (x (putnam_2023_b3_triple1 i) : ℝ) ∧
    (x (putnam_2023_b3_triple2 i) : ℝ) < (x (putnam_2023_b3_triple1 i) : ℝ)

private def putnam_2023_b3_localMinAt {n : ℕ}
    (x : Fin n → Icc (0 : ℝ) 1) (i : Fin (n - 2)) : Prop :=
  (x (putnam_2023_b3_triple1 i) : ℝ) < (x (putnam_2023_b3_triple0 i) : ℝ) ∧
    (x (putnam_2023_b3_triple1 i) : ℝ) < (x (putnam_2023_b3_triple2 i) : ℝ)

private noncomputable def putnam_2023_b3_localExtremaContribution {n : ℕ}
    (x : Fin n → Icc (0 : ℝ) 1) (i : Fin (n - 2)) : ℝ :=
  by
    classical
    exact
      (if putnam_2023_b3_localMaxAt x i then 1 else 0) +
        (if putnam_2023_b3_localMinAt x i then 1 else 0)

private lemma putnam_2023_b3_edge0_idx0 {n : ℕ} (i : Fin (n - 2)) :
    putnam_2023_b3_idx0 (putnam_2023_b3_edge0 i) =
      putnam_2023_b3_triple0 i := by
  ext
  simp [putnam_2023_b3_idx0, putnam_2023_b3_edge0, putnam_2023_b3_triple0]

private lemma putnam_2023_b3_edge0_idx1 {n : ℕ} (i : Fin (n - 2)) :
    putnam_2023_b3_idx1 (putnam_2023_b3_edge0 i) =
      putnam_2023_b3_triple1 i := by
  ext
  simp [putnam_2023_b3_idx1, putnam_2023_b3_edge0, putnam_2023_b3_triple1]

private lemma putnam_2023_b3_edge1_idx0 {n : ℕ} (i : Fin (n - 2)) :
    putnam_2023_b3_idx0 (putnam_2023_b3_edge1 i) =
      putnam_2023_b3_triple1 i := by
  ext
  simp [putnam_2023_b3_idx0, putnam_2023_b3_edge1, putnam_2023_b3_triple1]

private lemma putnam_2023_b3_edge1_idx1 {n : ℕ} (i : Fin (n - 2)) :
    putnam_2023_b3_idx1 (putnam_2023_b3_edge1 i) =
      putnam_2023_b3_triple2 i := by
  ext
  simp [putnam_2023_b3_idx1, putnam_2023_b3_edge1, putnam_2023_b3_triple2]

private lemma putnam_2023_b3_adjSign_change_iff_localExtrema
    {n : ℕ} {x : Fin n → Icc (0 : ℝ) 1}
    (hno : putnam_2023_b3_noAdjacentTies x) (i : Fin (n - 2)) :
    putnam_2023_b3_adjSign x (putnam_2023_b3_edge0 i) ≠
        putnam_2023_b3_adjSign x (putnam_2023_b3_edge1 i) ↔
      putnam_2023_b3_localMaxAt x i ∨ putnam_2023_b3_localMinAt x i := by
  classical
  have h01 :
      (x (putnam_2023_b3_triple0 i) : ℝ) ≠
        (x (putnam_2023_b3_triple1 i) : ℝ) := by
    simpa [putnam_2023_b3_edge0_idx0, putnam_2023_b3_edge0_idx1]
      using hno (putnam_2023_b3_edge0 i)
  have h12 :
      (x (putnam_2023_b3_triple1 i) : ℝ) ≠
        (x (putnam_2023_b3_triple2 i) : ℝ) := by
    simpa [putnam_2023_b3_edge1_idx0, putnam_2023_b3_edge1_idx1]
      using hno (putnam_2023_b3_edge1 i)
  constructor
  · intro hchg
    by_cases hlt01 :
        (x (putnam_2023_b3_triple0 i) : ℝ) <
          (x (putnam_2023_b3_triple1 i) : ℝ)
    · have hnot12 :
          ¬(x (putnam_2023_b3_triple1 i) : ℝ) <
            (x (putnam_2023_b3_triple2 i) : ℝ) := by
        intro hlt12
        apply hchg
        simp [putnam_2023_b3_adjSign, putnam_2023_b3_edge0_idx0,
          putnam_2023_b3_edge0_idx1, putnam_2023_b3_edge1_idx0,
          putnam_2023_b3_edge1_idx1, hlt01, hlt12]
      have h20 :
          (x (putnam_2023_b3_triple2 i) : ℝ) <
            (x (putnam_2023_b3_triple1 i) : ℝ) := by
        exact lt_of_le_of_ne (le_of_not_gt hnot12) (Ne.symm h12)
      exact Or.inl ⟨hlt01, h20⟩
    · have hlt10 :
          (x (putnam_2023_b3_triple1 i) : ℝ) <
            (x (putnam_2023_b3_triple0 i) : ℝ) := by
        exact lt_of_le_of_ne (le_of_not_gt hlt01) (Ne.symm h01)
      have hlt12 :
          (x (putnam_2023_b3_triple1 i) : ℝ) <
            (x (putnam_2023_b3_triple2 i) : ℝ) := by
        by_contra hnot12
        have hsame :
            putnam_2023_b3_adjSign x (putnam_2023_b3_edge0 i) =
              putnam_2023_b3_adjSign x (putnam_2023_b3_edge1 i) := by
          simp [putnam_2023_b3_adjSign, putnam_2023_b3_edge0_idx0,
            putnam_2023_b3_edge0_idx1, putnam_2023_b3_edge1_idx0,
            putnam_2023_b3_edge1_idx1, hlt01, hnot12]
        exact hchg hsame
      exact Or.inr ⟨hlt10, hlt12⟩
  · rintro (hmax | hmin)
    · rcases hmax with ⟨h01lt, h21lt⟩
      have hnot12 :
          ¬(x (putnam_2023_b3_triple1 i) : ℝ) <
            (x (putnam_2023_b3_triple2 i) : ℝ) := not_lt_of_ge h21lt.le
      simp [putnam_2023_b3_adjSign, putnam_2023_b3_edge0_idx0,
        putnam_2023_b3_edge0_idx1, putnam_2023_b3_edge1_idx0,
        putnam_2023_b3_edge1_idx1, h01lt, hnot12]
    · rcases hmin with ⟨h10lt, h12lt⟩
      have hnot01 :
          ¬(x (putnam_2023_b3_triple0 i) : ℝ) <
            (x (putnam_2023_b3_triple1 i) : ℝ) := not_lt_of_ge h10lt.le
      simp [putnam_2023_b3_adjSign, putnam_2023_b3_edge0_idx0,
        putnam_2023_b3_edge0_idx1, putnam_2023_b3_edge1_idx0,
        putnam_2023_b3_edge1_idx1, hnot01, h12lt]

private def putnam_2023_b3_boolChangeCount : List Bool → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: t =>
      (if a ≠ b then 1 else 0) + putnam_2023_b3_boolChangeCount (b :: t)

private lemma putnam_2023_b3_bool_destutter_length :
    ∀ l : List Bool,
      (l.destutter (fun a b : Bool => a ≠ b)).length =
        if l = [] then 0 else putnam_2023_b3_boolChangeCount l + 1
  | [] => by simp
  | [a] => by simp [putnam_2023_b3_boolChangeCount]
  | a :: b :: t => by
      by_cases h : a ≠ b
      · have ih :=
          putnam_2023_b3_bool_destutter_length (b :: t)
        have ih' :
            (List.destutter' (fun a b : Bool => a ≠ b) b t).length =
              putnam_2023_b3_boolChangeCount (b :: t) + 1 := by
          simpa [List.destutter_cons'] using ih
        simp [List.destutter_cons_cons, h, putnam_2023_b3_boolChangeCount, ih',
          Nat.add_comm, Nat.add_left_comm]
      · have hab : a = b := of_not_not h
        subst b
        have ih :=
          putnam_2023_b3_bool_destutter_length (a :: t)
        have ih' :
            (List.destutter' (fun a b : Bool => a ≠ b) a t).length =
              putnam_2023_b3_boolChangeCount (a :: t) + 1 := by
          simpa [List.destutter_cons'] using ih
        simp [List.destutter_cons_cons, h, putnam_2023_b3_boolChangeCount, ih']

private lemma putnam_2023_b3_boolChangeCount_ofFn :
    ∀ {m : ℕ} (f : Fin m → Bool),
      putnam_2023_b3_boolChangeCount (List.ofFn f) =
        ∑ i : Fin (m - 1),
          if f (putnam_2023_b3_idx0 i) ≠ f (putnam_2023_b3_idx1 i) then 1 else 0
  | 0, f => by
      simp [putnam_2023_b3_boolChangeCount]
  | 1, f => by
      simp [putnam_2023_b3_boolChangeCount]
  | m + 2, f => by
      let g : Fin (m + 1) → Bool := fun i => f i.succ
      have ih := putnam_2023_b3_boolChangeCount_ofFn g
      have htail :
          List.ofFn g = f 1 :: List.ofFn (fun i : Fin m => g i.succ) := by
        rw [List.ofFn_succ]
        rfl
      rw [List.ofFn_succ, htail]
      simp only [putnam_2023_b3_boolChangeCount]
      rw [← htail, ih]
      change
        ((if f 0 ≠ f 1 then 1 else 0) +
            ∑ i : Fin m,
              if g (putnam_2023_b3_idx0 i) ≠ g (putnam_2023_b3_idx1 i) then 1 else 0) =
          ∑ i : Fin (m + 1),
            if f (putnam_2023_b3_idx0 i) ≠ f (putnam_2023_b3_idx1 i) then 1 else 0
      rw [Fin.sum_univ_succ]
      simp [g, putnam_2023_b3_idx0, putnam_2023_b3_idx1, Fin.succ] <;> rfl

private def putnam_2023_b3_triple1Embedding {n : ℕ} : Fin (n - 2) ↪ Fin n where
  toFun := putnam_2023_b3_triple1
  inj' := by
    intro i j hij
    ext
    have : i.1 + 1 = j.1 + 1 := by
      simpa [putnam_2023_b3_triple1] using congrArg Fin.val hij
    omega

private lemma putnam_2023_b3_triple1Embedding_apply {n : ℕ} (i : Fin (n - 2)) :
    putnam_2023_b3_triple1Embedding i = putnam_2023_b3_triple1 i := rfl

private def putnam_2023_b3_endpointFinset {n : ℕ} (hn : 2 ≤ n) : Finset (Fin n) :=
  {⟨0, by omega⟩, ⟨n - 1, by omega⟩}

private noncomputable def putnam_2023_b3_localExtremaIndexFinset {n : ℕ}
    (x : Fin n → Icc (0 : ℝ) 1) : Finset (Fin (n - 2)) :=
  by
    classical
    exact
      Finset.univ.filter fun i : Fin (n - 2) =>
        putnam_2023_b3_localMaxAt x i ∨ putnam_2023_b3_localMinAt x i

private lemma putnam_2023_b3_zigzagStatistic_eq_localExtremaCard
    {n : ℕ} {x : Fin n → Icc (0 : ℝ) 1}
    (hn : 2 ≤ n) (hno : putnam_2023_b3_noAdjacentTies x) :
    putnam_2023_b3_zigzagStatistic x =
      2 + (putnam_2023_b3_localExtremaIndexFinset x).card := by
  classical
  have hnonempty : putnam_2023_b3_adjSigns x ≠ [] := by
    rw [putnam_2023_b3_adjSigns]
    intro h
    have hlen := congrArg List.length h
    simp at hlen
    omega
  rw [putnam_2023_b3_zigzagStatistic]
  have hdest := putnam_2023_b3_bool_destutter_length (putnam_2023_b3_adjSigns x)
  rw [if_neg hnonempty] at hdest
  rw [hdest]
  have hcount :
      putnam_2023_b3_boolChangeCount (putnam_2023_b3_adjSigns x) =
        (putnam_2023_b3_localExtremaIndexFinset x).card := by
    rw [putnam_2023_b3_adjSigns]
    rw [putnam_2023_b3_boolChangeCount_ofFn]
    rw [putnam_2023_b3_localExtremaIndexFinset]
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro i _hi
    have hiff := putnam_2023_b3_adjSign_change_iff_localExtrema hno i
    by_cases hloc :
        putnam_2023_b3_localMaxAt x i ∨ putnam_2023_b3_localMinAt x i
    · have hchg := hiff.mpr hloc
      simp [hloc]
      simpa [putnam_2023_b3_edge0, putnam_2023_b3_edge1] using! hchg
    · have hnochg : ¬ putnam_2023_b3_adjSign x (putnam_2023_b3_edge0 i) ≠
        putnam_2023_b3_adjSign x (putnam_2023_b3_edge1 i) := by
        intro hchg
        exact hloc (hiff.mp hchg)
      have hsame :
          putnam_2023_b3_adjSign x (putnam_2023_b3_edge0 i) =
            putnam_2023_b3_adjSign x (putnam_2023_b3_edge1 i) :=
        of_not_not hnochg
      simp [hloc]
      simpa [putnam_2023_b3_edge0, putnam_2023_b3_edge1] using! hsame
  omega

private noncomputable def putnam_2023_b3_localExtremaFinset {n : ℕ}
    (x : Fin n → Icc (0 : ℝ) 1) : Finset (Fin n) :=
  by
    classical
    exact (putnam_2023_b3_localExtremaIndexFinset x).map putnam_2023_b3_triple1Embedding

private noncomputable def putnam_2023_b3_turnVertices {n : ℕ} (hn : 2 ≤ n)
    (x : Fin n → Icc (0 : ℝ) 1) : Finset (Fin n) :=
  putnam_2023_b3_endpointFinset hn ∪ putnam_2023_b3_localExtremaFinset x

private lemma putnam_2023_b3_endpointFinset_card {n : ℕ} (hn : 2 ≤ n) :
    (putnam_2023_b3_endpointFinset hn).card = 2 := by
  classical
  have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := by
    intro h
    have hval := congrArg Fin.val h
    simp at hval
    omega
  simp [putnam_2023_b3_endpointFinset, hne]

private lemma putnam_2023_b3_endpoint_disjoint_localExtremaFinset
    {n : ℕ} (hn : 2 ≤ n) (x : Fin n → Icc (0 : ℝ) 1) :
    Disjoint (putnam_2023_b3_endpointFinset hn)
      (putnam_2023_b3_localExtremaFinset x) := by
  classical
  rw [Finset.disjoint_left]
  intro a ha hloc
  simp [putnam_2023_b3_endpointFinset] at ha
  rcases ha with ha0 | halast
  · rw [putnam_2023_b3_localExtremaFinset] at hloc
    simp only [putnam_2023_b3_localExtremaIndexFinset, Finset.mem_map,
      Finset.mem_filter, Finset.mem_univ, true_and] at hloc
    rcases hloc with ⟨i, _hi, hia⟩
    have hval := congrArg Fin.val hia
    simp [putnam_2023_b3_triple1Embedding_apply, putnam_2023_b3_triple1] at hval
    have aval : (a : ℕ) = 0 := by
      simp [ha0]
    omega
  · rw [putnam_2023_b3_localExtremaFinset] at hloc
    simp only [putnam_2023_b3_localExtremaIndexFinset, Finset.mem_map,
      Finset.mem_filter, Finset.mem_univ, true_and] at hloc
    rcases hloc with ⟨i, _hi, hia⟩
    have hval := congrArg Fin.val hia
    simp [putnam_2023_b3_triple1Embedding_apply, putnam_2023_b3_triple1] at hval
    have aval : (a : ℕ) = n - 1 := by
      simp [halast]
    have hi_lt : i.1 < n - 2 := i.2
    omega

private lemma putnam_2023_b3_turnVertices_card {n : ℕ} (hn : 2 ≤ n)
    (x : Fin n → Icc (0 : ℝ) 1) :
    (putnam_2023_b3_turnVertices hn x).card =
      2 + (putnam_2023_b3_localExtremaIndexFinset x).card := by
  classical
  rw [putnam_2023_b3_turnVertices, Finset.card_union_of_disjoint
    (putnam_2023_b3_endpoint_disjoint_localExtremaFinset hn x)]
  simp [putnam_2023_b3_endpointFinset_card, putnam_2023_b3_localExtremaFinset]

private lemma putnam_2023_b3_no_mem_between_orderEmbOfFin
    {α : Type*} [LinearOrder α] (s : Finset α) {k : ℕ} (hcard : s.card = k)
    (i : Fin (k - 1)) {a : α} (ha : a ∈ s) :
    ¬(s.orderEmbOfFin hcard (putnam_2023_b3_idx0 i) < a ∧
      a < s.orderEmbOfFin hcard (putnam_2023_b3_idx1 i)) := by
  rintro ⟨hli, hir⟩
  have hrange := (Finset.range_orderEmbOfFin s hcard)
  have : a ∈ Set.range (s.orderEmbOfFin hcard) := by
    simpa [hrange] using ha
  rcases this with ⟨j, rfl⟩
  have hij0 : putnam_2023_b3_idx0 i < j := by
    exact (s.orderEmbOfFin hcard).lt_iff_lt.mp hli
  have hij1 : j < putnam_2023_b3_idx1 i := by
    exact (s.orderEmbOfFin hcard).lt_iff_lt.mp hir
  rw [Fin.lt_def] at hij0 hij1
  simp [putnam_2023_b3_idx0, putnam_2023_b3_idx1] at hij0 hij1
  omega

private lemma putnam_2023_b3_left_endpoint_mem_turnVertices {n : ℕ} (hn : 2 ≤ n)
    (x : Fin n → Icc (0 : ℝ) 1) :
    (⟨0, by omega⟩ : Fin n) ∈ putnam_2023_b3_turnVertices hn x := by
  classical
  simp [putnam_2023_b3_turnVertices, putnam_2023_b3_endpointFinset]

private lemma putnam_2023_b3_right_endpoint_mem_turnVertices {n : ℕ} (hn : 2 ≤ n)
    (x : Fin n → Icc (0 : ℝ) 1) :
    (⟨n - 1, by omega⟩ : Fin n) ∈ putnam_2023_b3_turnVertices hn x := by
  classical
  simp [putnam_2023_b3_turnVertices, putnam_2023_b3_endpointFinset]

private lemma putnam_2023_b3_localExtrema_mem_turnVertices {n : ℕ} (hn : 2 ≤ n)
    {x : Fin n → Icc (0 : ℝ) 1} {i : Fin (n - 2)}
    (hi : putnam_2023_b3_localMaxAt x i ∨ putnam_2023_b3_localMinAt x i) :
    putnam_2023_b3_triple1 i ∈ putnam_2023_b3_turnVertices hn x := by
  classical
  rw [putnam_2023_b3_turnVertices]
  apply Finset.mem_union_right
  rw [putnam_2023_b3_localExtremaFinset, putnam_2023_b3_localExtremaIndexFinset]
  simp [putnam_2023_b3_triple1Embedding_apply, hi]
  exact ⟨i, hi, rfl⟩

private lemma putnam_2023_b3_not_localExtrema_between_consecutive_turnVertices
    {n k : ℕ} (hn : 2 ≤ n) (x : Fin n → Icc (0 : ℝ) 1)
    (hcard : (putnam_2023_b3_turnVertices hn x).card = k)
    (i : Fin (k - 1)) (j : Fin (n - 2))
    (hbetween :
      (putnam_2023_b3_turnVertices hn x).orderEmbOfFin hcard
          (putnam_2023_b3_idx0 i) <
        putnam_2023_b3_triple1 j ∧
      putnam_2023_b3_triple1 j <
        (putnam_2023_b3_turnVertices hn x).orderEmbOfFin hcard
          (putnam_2023_b3_idx1 i)) :
    ¬(putnam_2023_b3_localMaxAt x j ∨ putnam_2023_b3_localMinAt x j) := by
  intro hloc
  exact
    putnam_2023_b3_no_mem_between_orderEmbOfFin
      (putnam_2023_b3_turnVertices hn x) hcard i
      (putnam_2023_b3_localExtrema_mem_turnVertices hn hloc) hbetween

private lemma putnam_2023_b3_exists_adjacent_increase_nat
    (f : ℕ → ℝ) {p q : ℕ} (hpq : p < q) (h : f p < f q) :
    ∃ r, p ≤ r ∧ r < q ∧ f r < f (r + 1) := by
  by_contra hnone
  push_neg at hnone
  have hsum_nonpos :
      (∑ i ∈ Finset.range (q - p), (f (p + (i + 1)) - f (p + i))) ≤ 0 := by
    apply Finset.sum_nonpos
    intro i hi
    have hiq : p + i < q := by
      have hi' : i < q - p := Finset.mem_range.mp hi
      omega
    have hstep := hnone (p + i) (by omega) hiq
    have heq : p + (i + 1) = p + i + 1 := by omega
    rw [heq]
    linarith
  have htel :
      (∑ i ∈ Finset.range (q - p), (f (p + (i + 1)) - f (p + i))) =
        f q - f p := by
    have hshift := Finset.sum_range_sub (fun i => f (p + i)) (q - p)
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm,
      Nat.add_sub_cancel' (le_of_lt hpq)] using hshift
  have : f q - f p ≤ 0 := by simpa [htel] using hsum_nonpos
  linarith

private lemma putnam_2023_b3_exists_adjacent_decrease_nat
    (f : ℕ → ℝ) {p q : ℕ} (hpq : p < q) (h : f q < f p) :
    ∃ r, p ≤ r ∧ r < q ∧ f (r + 1) < f r := by
  have hinc :=
    putnam_2023_b3_exists_adjacent_increase_nat (fun i => -f i) hpq
      (by simpa using neg_lt_neg h)
  rcases hinc with ⟨r, hp, hq, hr⟩
  exact ⟨r, hp, hq, by linarith⟩

private lemma putnam_2023_b3_all_adjacent_increase_nat
    (f : ℕ → ℝ) {p q : ℕ} (hpq : p < q)
    (hinc : ∀ r, p ≤ r → r < q → f r < f (r + 1)) :
    f p < f q := by
  have hsum_pos :
      0 < (∑ i ∈ Finset.range (q - p), (f (p + (i + 1)) - f (p + i))) := by
    apply Finset.sum_pos
    · intro i hi
      have hi' : i < q - p := Finset.mem_range.mp hi
      have hstep := hinc (p + i) (by omega) (by omega)
      have heq : p + (i + 1) = p + i + 1 := by omega
      rw [heq]
      linarith
    · exact ⟨0, by simpa using Nat.sub_pos_of_lt hpq⟩
  have htel :
      (∑ i ∈ Finset.range (q - p), (f (p + (i + 1)) - f (p + i))) =
        f q - f p := by
    have hshift := Finset.sum_range_sub (fun i => f (p + i)) (q - p)
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm,
      Nat.add_sub_cancel' (le_of_lt hpq)] using hshift
  have : 0 < f q - f p := by simpa [htel] using hsum_pos
  linarith

private lemma putnam_2023_b3_all_adjacent_decrease_nat
    (f : ℕ → ℝ) {p q : ℕ} (hpq : p < q)
    (hdec : ∀ r, p ≤ r → r < q → f (r + 1) < f r) :
    f q < f p := by
  have h :=
    putnam_2023_b3_all_adjacent_increase_nat (fun i => -f i) hpq
      (by
        intro r hpr hrq
        have hstep := hdec r hpr hrq
        linarith)
  simpa using h

private lemma putnam_2023_b3_list_ofFn_comp_orderEmb_sublist
    {α : Type} {m n : ℕ} (e : Fin m ↪o Fin n) (f : Fin n → α) :
    (List.ofFn (fun i : Fin m => f (e i))).Sublist (List.ofFn f) := by
  rw [List.ofFn_eq_map, List.ofFn_eq_map]
  change (List.map (f ∘ e) (List.finRange m)).Sublist (List.map f (List.finRange n))
  rw [← List.map_map]
  apply List.Sublist.map
  apply List.sublist_of_subperm_of_sortedLE
  · apply List.Nodup.subperm
    · exact (List.nodup_finRange m).map e.injective
    · intro a _ha
      simp
  · exact (OrderEmbedding.sortedLE_listMap e).mpr (List.sortedLT_finRange m).sortedLE
  · exact (List.sortedLT_finRange n).sortedLE

private noncomputable def putnam_2023_b3_sampleAtNat {n : ℕ}
    (x : Fin n → Icc (0 : ℝ) 1) (i : ℕ) : ℝ :=
  if h : i < n then (x ⟨i, h⟩ : ℝ) else 0

private lemma putnam_2023_b3_sampleAtNat_fin {n : ℕ}
    (x : Fin n → Icc (0 : ℝ) 1) (i : Fin n) :
    putnam_2023_b3_sampleAtNat x i.1 = (x i : ℝ) := by
  simp [putnam_2023_b3_sampleAtNat, i.2]

private noncomputable def putnam_2023_b3_adjSignNat {n : ℕ}
    (x : Fin n → Icc (0 : ℝ) 1) (i : ℕ) : Bool :=
  putnam_2023_b3_sampleAtNat x i < putnam_2023_b3_sampleAtNat x (i + 1)

private lemma putnam_2023_b3_adjSignNat_edge0 {n : ℕ}
    (x : Fin n → Icc (0 : ℝ) 1) (i : Fin (n - 2)) :
    putnam_2023_b3_adjSignNat x i.1 =
      putnam_2023_b3_adjSign x (putnam_2023_b3_edge0 i) := by
  have hi0 : i.1 < n := by omega
  have hi1 : i.1 + 1 < n := by omega
  simp [putnam_2023_b3_adjSignNat, putnam_2023_b3_sampleAtNat,
    putnam_2023_b3_adjSign, putnam_2023_b3_edge0_idx0,
    putnam_2023_b3_edge0_idx1, putnam_2023_b3_triple0,
    putnam_2023_b3_triple1, hi0, hi1]

private lemma putnam_2023_b3_adjSignNat_edge1 {n : ℕ}
    (x : Fin n → Icc (0 : ℝ) 1) (i : Fin (n - 2)) :
    putnam_2023_b3_adjSignNat x (i.1 + 1) =
      putnam_2023_b3_adjSign x (putnam_2023_b3_edge1 i) := by
  have hi1 : i.1 + 1 < n := by omega
  have hi2 : i.1 + 2 < n := by omega
  simp [putnam_2023_b3_adjSignNat, putnam_2023_b3_sampleAtNat,
    putnam_2023_b3_adjSign, putnam_2023_b3_edge1_idx0,
    putnam_2023_b3_edge1_idx1, putnam_2023_b3_triple1,
    putnam_2023_b3_triple2, hi1, hi2, Nat.add_assoc]

private lemma putnam_2023_b3_adjSignNat_eq_on_interval
    {n : ℕ} {x : Fin n → Icc (0 : ℝ) 1}
    (hno : putnam_2023_b3_noAdjacentTies x)
    {p q r : ℕ} (hpq : p < q) (hq : q < n)
    (hpr : p ≤ r) (hrq : r < q)
    (hnoloc : ∀ j : Fin (n - 2), p ≤ j.1 → j.1 + 1 < q →
      ¬(putnam_2023_b3_localMaxAt x j ∨ putnam_2023_b3_localMinAt x j)) :
    putnam_2023_b3_adjSignNat x r = putnam_2023_b3_adjSignNat x p := by
  have hmain :
      ∀ s, p ≤ s → s < q →
        putnam_2023_b3_adjSignNat x s = putnam_2023_b3_adjSignNat x p := by
    intro s hps
    refine Nat.le_induction (m := p) (motive := fun u _ =>
      u < q → putnam_2023_b3_adjSignNat x u = putnam_2023_b3_adjSignNat x p)
      ?base ?step s hps
    · intro _h
      rfl
    · intro m hpm ihm hm1q
      have hmq : m < q := by omega
      have hm_lt_n2 : m < n - 2 := by omega
      let j : Fin (n - 2) := ⟨m, hm_lt_n2⟩
      have hnotloc := hnoloc j hpm (by simpa [j] using hm1q)
      have hnotchg :
          ¬ putnam_2023_b3_adjSignNat x m ≠
            putnam_2023_b3_adjSignNat x (m + 1) := by
        intro hchgNat
        have hchg :
            putnam_2023_b3_adjSign x (putnam_2023_b3_edge0 j) ≠
              putnam_2023_b3_adjSign x (putnam_2023_b3_edge1 j) := by
          simpa [putnam_2023_b3_adjSignNat_edge0 x j,
            putnam_2023_b3_adjSignNat_edge1 x j, j] using hchgNat
        exact hnotloc ((putnam_2023_b3_adjSign_change_iff_localExtrema hno j).mp hchg)
      have hsame : putnam_2023_b3_adjSignNat x m =
          putnam_2023_b3_adjSignNat x (m + 1) := of_not_not hnotchg
      exact hsame.symm.trans (ihm hmq)
  exact hmain r hpr hrq

private lemma putnam_2023_b3_sampleAtNat_adjacent_ne
    {n : ℕ} {x : Fin n → Icc (0 : ℝ) 1}
    (hno : putnam_2023_b3_noAdjacentTies x) {r : ℕ} (hr : r + 1 < n) :
    putnam_2023_b3_sampleAtNat x r ≠ putnam_2023_b3_sampleAtNat x (r + 1) := by
  have hr0 : r < n - 1 := by omega
  have hrn : r < n := by omega
  have hr1n : r + 1 < n := hr
  have hraw := hno ⟨r, hr0⟩
  simpa [putnam_2023_b3_sampleAtNat, putnam_2023_b3_idx0,
    putnam_2023_b3_idx1, hrn, hr1n] using hraw

private lemma putnam_2023_b3_interval_endpoint_order
    {n : ℕ} {x : Fin n → Icc (0 : ℝ) 1}
    (hno : putnam_2023_b3_noAdjacentTies x)
    {p q : ℕ} (hpq : p < q) (hq : q < n)
    (hnoloc : ∀ j : Fin (n - 2), p ≤ j.1 → j.1 + 1 < q →
      ¬(putnam_2023_b3_localMaxAt x j ∨ putnam_2023_b3_localMinAt x j)) :
    (putnam_2023_b3_adjSignNat x p = true →
        putnam_2023_b3_sampleAtNat x p < putnam_2023_b3_sampleAtNat x q) ∧
      (putnam_2023_b3_adjSignNat x p = false →
        putnam_2023_b3_sampleAtNat x q < putnam_2023_b3_sampleAtNat x p) := by
  constructor
  · intro hptrue
    apply putnam_2023_b3_all_adjacent_increase_nat
      (putnam_2023_b3_sampleAtNat x) hpq
    intro r hpr hrq
    have hsign := putnam_2023_b3_adjSignNat_eq_on_interval hno hpq hq hpr hrq hnoloc
    have hsign_true : putnam_2023_b3_adjSignNat x r = true := hsign.trans hptrue
    simpa [putnam_2023_b3_adjSignNat] using hsign_true
  · intro hpfalse
    apply putnam_2023_b3_all_adjacent_decrease_nat
      (putnam_2023_b3_sampleAtNat x) hpq
    intro r hpr hrq
    have hsign := putnam_2023_b3_adjSignNat_eq_on_interval hno hpq hq hpr hrq hnoloc
    have hsign_false : putnam_2023_b3_adjSignNat x r = false := hsign.trans hpfalse
    have hnotlt :
        ¬ putnam_2023_b3_sampleAtNat x r <
          putnam_2023_b3_sampleAtNat x (r + 1) := by
      simpa [putnam_2023_b3_adjSignNat] using hsign_false
    have hne := putnam_2023_b3_sampleAtNat_adjacent_ne hno (r := r) (by omega)
    exact lt_of_le_of_ne (le_of_not_gt hnotlt) (Ne.symm hne)

private lemma putnam_2023_b3_turnVertices_adjacent_ne
    {n k : ℕ} (hn : 2 ≤ n) {x : Fin n → Icc (0 : ℝ) 1}
    (hno : putnam_2023_b3_noAdjacentTies x)
    (hcard : (putnam_2023_b3_turnVertices hn x).card = k)
    (i : Fin (k - 1)) :
    (x ((putnam_2023_b3_turnVertices hn x).orderEmbOfFin hcard
        (putnam_2023_b3_idx1 i)) : ℝ) ≠
      (x ((putnam_2023_b3_turnVertices hn x).orderEmbOfFin hcard
        (putnam_2023_b3_idx0 i)) : ℝ) := by
  classical
  let s := putnam_2023_b3_turnVertices hn x
  let e := s.orderEmbOfFin hcard
  let p : ℕ := (e (putnam_2023_b3_idx0 i)).1
  let q : ℕ := (e (putnam_2023_b3_idx1 i)).1
  have hpq_fin : e (putnam_2023_b3_idx0 i) < e (putnam_2023_b3_idx1 i) := by
    apply e.strictMono
    rw [Fin.lt_def]
    simp [putnam_2023_b3_idx0, putnam_2023_b3_idx1]
  have hpq : p < q := by
    change (e (putnam_2023_b3_idx0 i)).1 <
      (e (putnam_2023_b3_idx1 i)).1
    exact hpq_fin
  have hq : q < n := (e (putnam_2023_b3_idx1 i)).2
  have hnoloc : ∀ j : Fin (n - 2), p ≤ j.1 → j.1 + 1 < q →
      ¬(putnam_2023_b3_localMaxAt x j ∨ putnam_2023_b3_localMinAt x j) := by
    intro j hpj hjq
    apply putnam_2023_b3_not_localExtrema_between_consecutive_turnVertices hn x hcard i j
    constructor
    · rw [Fin.lt_def]
      change p < j.1 + 1
      omega
    · rw [Fin.lt_def]
      change j.1 + 1 < q
      omega
  have horder := putnam_2023_b3_interval_endpoint_order hno hpq hq hnoloc
  have hpfin := putnam_2023_b3_sampleAtNat_fin x (e (putnam_2023_b3_idx0 i))
  have hqfin := putnam_2023_b3_sampleAtNat_fin x (e (putnam_2023_b3_idx1 i))
  by_cases hsign : putnam_2023_b3_adjSignNat x p = true
  · have hlt := horder.1 hsign
    have hlt' :
        (x (e (putnam_2023_b3_idx0 i)) : ℝ) <
          (x (e (putnam_2023_b3_idx1 i)) : ℝ) := by
      simpa [p, q, hpfin, hqfin] using hlt
    exact (ne_of_lt hlt').symm
  · have hfalse : putnam_2023_b3_adjSignNat x p = false := by
      cases h : putnam_2023_b3_adjSignNat x p
      · rfl
      · exact False.elim (hsign h)
    have hlt := horder.2 hfalse
    have hlt' :
        (x (e (putnam_2023_b3_idx1 i)) : ℝ) <
          (x (e (putnam_2023_b3_idx0 i)) : ℝ) := by
      simpa [p, q, hpfin, hqfin] using hlt
    exact ne_of_lt hlt'

private lemma putnam_2023_b3_turnVertices_adjacent_endpoint_order
    {n k : ℕ} (hn : 2 ≤ n) {x : Fin n → Icc (0 : ℝ) 1}
    (hno : putnam_2023_b3_noAdjacentTies x)
    (hcard : (putnam_2023_b3_turnVertices hn x).card = k)
    (i : Fin (k - 1)) :
    (putnam_2023_b3_adjSignNat x
          (((putnam_2023_b3_turnVertices hn x).orderEmbOfFin hcard
            (putnam_2023_b3_idx0 i)) : Fin n).1 = true →
        (x ((putnam_2023_b3_turnVertices hn x).orderEmbOfFin hcard
            (putnam_2023_b3_idx0 i)) : ℝ) <
          (x ((putnam_2023_b3_turnVertices hn x).orderEmbOfFin hcard
            (putnam_2023_b3_idx1 i)) : ℝ)) ∧
      (putnam_2023_b3_adjSignNat x
          (((putnam_2023_b3_turnVertices hn x).orderEmbOfFin hcard
            (putnam_2023_b3_idx0 i)) : Fin n).1 = false →
        (x ((putnam_2023_b3_turnVertices hn x).orderEmbOfFin hcard
            (putnam_2023_b3_idx1 i)) : ℝ) <
          (x ((putnam_2023_b3_turnVertices hn x).orderEmbOfFin hcard
            (putnam_2023_b3_idx0 i)) : ℝ)) := by
  classical
  let s := putnam_2023_b3_turnVertices hn x
  let e := s.orderEmbOfFin hcard
  let p : ℕ := (e (putnam_2023_b3_idx0 i)).1
  let q : ℕ := (e (putnam_2023_b3_idx1 i)).1
  have hpq_fin : e (putnam_2023_b3_idx0 i) < e (putnam_2023_b3_idx1 i) := by
    apply e.strictMono
    rw [Fin.lt_def]
    simp [putnam_2023_b3_idx0, putnam_2023_b3_idx1]
  have hpq : p < q := by
    change (e (putnam_2023_b3_idx0 i)).1 <
      (e (putnam_2023_b3_idx1 i)).1
    exact hpq_fin
  have hq : q < n := (e (putnam_2023_b3_idx1 i)).2
  have hnoloc : ∀ j : Fin (n - 2), p ≤ j.1 → j.1 + 1 < q →
      ¬(putnam_2023_b3_localMaxAt x j ∨ putnam_2023_b3_localMinAt x j) := by
    intro j hpj hjq
    apply putnam_2023_b3_not_localExtrema_between_consecutive_turnVertices hn x hcard i j
    constructor
    · rw [Fin.lt_def]
      change p < j.1 + 1
      omega
    · rw [Fin.lt_def]
      change j.1 + 1 < q
      omega
  have horder := putnam_2023_b3_interval_endpoint_order hno hpq hq hnoloc
  have hpfin := putnam_2023_b3_sampleAtNat_fin x (e (putnam_2023_b3_idx0 i))
  have hqfin := putnam_2023_b3_sampleAtNat_fin x (e (putnam_2023_b3_idx1 i))
  constructor
  · intro hsign
    have hlt := horder.1 hsign
    simpa [s, e, p, q, hpfin, hqfin] using hlt
  · intro hsign
    have hlt := horder.2 hsign
    simpa [s, e, p, q, hpfin, hqfin] using hlt

private lemma putnam_2023_b3_turnVertices_adjacent_sign_eq_on_interval
    {n k : ℕ} (hn : 2 ≤ n) {x : Fin n → Icc (0 : ℝ) 1}
    (hno : putnam_2023_b3_noAdjacentTies x)
    (hcard : (putnam_2023_b3_turnVertices hn x).card = k)
    (i : Fin (k - 1)) {r : ℕ}
    (hrle :
      (((putnam_2023_b3_turnVertices hn x).orderEmbOfFin hcard
        (putnam_2023_b3_idx0 i)) : Fin n).1 ≤ r)
    (hrlt : r <
      (((putnam_2023_b3_turnVertices hn x).orderEmbOfFin hcard
        (putnam_2023_b3_idx1 i)) : Fin n).1) :
    putnam_2023_b3_adjSignNat x r =
      putnam_2023_b3_adjSignNat x
        (((putnam_2023_b3_turnVertices hn x).orderEmbOfFin hcard
          (putnam_2023_b3_idx0 i)) : Fin n).1 := by
  classical
  let s := putnam_2023_b3_turnVertices hn x
  let e := s.orderEmbOfFin hcard
  let p : ℕ := (e (putnam_2023_b3_idx0 i)).1
  let q : ℕ := (e (putnam_2023_b3_idx1 i)).1
  have hpq_fin : e (putnam_2023_b3_idx0 i) < e (putnam_2023_b3_idx1 i) := by
    apply e.strictMono
    rw [Fin.lt_def]
    simp [putnam_2023_b3_idx0, putnam_2023_b3_idx1]
  have hpq : p < q := by
    change (e (putnam_2023_b3_idx0 i)).1 <
      (e (putnam_2023_b3_idx1 i)).1
    exact hpq_fin
  have hq : q < n := (e (putnam_2023_b3_idx1 i)).2
  have hnoloc : ∀ j : Fin (n - 2), p ≤ j.1 → j.1 + 1 < q →
      ¬(putnam_2023_b3_localMaxAt x j ∨ putnam_2023_b3_localMinAt x j) := by
    intro j hpj hjq
    apply putnam_2023_b3_not_localExtrema_between_consecutive_turnVertices hn x hcard i j
    constructor
    · rw [Fin.lt_def]
      change p < j.1 + 1
      omega
    · rw [Fin.lt_def]
      change j.1 + 1 < q
      omega
  exact putnam_2023_b3_adjSignNat_eq_on_interval hno hpq hq
    (by simpa [s, e, p] using hrle) (by simpa [s, e, q] using hrlt) hnoloc

private lemma putnam_2023_b3_turnVertices_middle_localExtrema
    {n k : ℕ} (hn : 2 ≤ n) (x : Fin n → Icc (0 : ℝ) 1)
    (hcard : (putnam_2023_b3_turnVertices hn x).card = k)
    (i : Fin k) (hpos : 0 < (i : ℕ)) (hltlast : (i : ℕ) + 1 < k) :
    ∃ j : Fin (n - 2),
      (putnam_2023_b3_turnVertices hn x).orderEmbOfFin hcard i =
        putnam_2023_b3_triple1 j ∧
      (putnam_2023_b3_localMaxAt x j ∨ putnam_2023_b3_localMinAt x j) := by
  classical
  let s := putnam_2023_b3_turnVertices hn x
  let e := s.orderEmbOfFin hcard
  have hkpos : 0 < k := by omega
  have hmem : e i ∈ s := Finset.orderEmbOfFin_mem s hcard i
  have hnot_left : e i ≠ (⟨0, by omega⟩ : Fin n) := by
    intro h
    let z : Fin k := ⟨0, hkpos⟩
    have hzi : z < i := by
      rw [Fin.lt_def]
      simpa [z] using hpos
    have hlt : (e z : ℕ) < (e i : ℕ) := by
      exact e.strictMono hzi
    have hval : (e i : ℕ) = 0 := by
      simpa using congrArg Fin.val h
    rw [hval] at hlt
    omega
  have hnot_right : e i ≠ (⟨n - 1, by omega⟩ : Fin n) := by
    intro h
    let last : Fin k := ⟨k - 1, by omega⟩
    have hilast : i < last := by
      rw [Fin.lt_def]
      simp [last]
      omega
    have hlt : (e i : ℕ) < (e last : ℕ) := by
      exact e.strictMono hilast
    have hval : (e i : ℕ) = n - 1 := by
      simpa using congrArg Fin.val h
    rw [hval] at hlt
    have hlast_lt : (e last : ℕ) < n := (e last).2
    omega
  have hlocmem : e i ∈ putnam_2023_b3_localExtremaFinset x := by
    have hmem' : e i ∈ putnam_2023_b3_turnVertices hn x := by
      simpa [s] using hmem
    rw [putnam_2023_b3_turnVertices] at hmem'
    rcases Finset.mem_union.mp hmem' with hend | hloc
    · have hend' :
          e i = (⟨0, by omega⟩ : Fin n) ∨
            e i = (⟨n - 1, by omega⟩ : Fin n) := by
        simpa [putnam_2023_b3_endpointFinset] using hend
      rcases hend' with hleft | hright
      · exact False.elim (hnot_left hleft)
      · exact False.elim (hnot_right hright)
    · exact hloc
  simp only [putnam_2023_b3_localExtremaFinset, putnam_2023_b3_localExtremaIndexFinset,
    Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and] at hlocmem
  rcases hlocmem with ⟨j, hloc, hji⟩
  exact ⟨j, by simpa [putnam_2023_b3_triple1Embedding_apply] using hji.symm, hloc⟩

private lemma putnam_2023_b3_turnVertices_canonicalGood_of_card
    {n k : ℕ} (hn : 2 ≤ n) {x : Fin n → Icc (0 : ℝ) 1}
    (hno : putnam_2023_b3_noAdjacentTies x)
    (hcard : (putnam_2023_b3_turnVertices hn x).card = k) :
    putnam_2023_b3_canonicalGood n k x := by
  classical
  let s := putnam_2023_b3_turnVertices hn x
  have hkge2 : 2 ≤ k := by
    have h := putnam_2023_b3_turnVertices_card hn x
    rw [hcard] at h
    omega
  haveI : NeZero k := ⟨by omega⟩
  let e := s.orderEmbOfFin hcard
  refine ⟨inferInstance, e, ?_⟩
  right
  constructor
  · intro i hi
    let j : Fin (k - 1) := ⟨i.1, by omega⟩
    have hne := putnam_2023_b3_turnVertices_adjacent_ne hn hno hcard j
    have hj0 : putnam_2023_b3_idx0 j = i := by
      ext
      simp [j, putnam_2023_b3_idx0]
    have hj1 : putnam_2023_b3_idx1 j = i + 1 := by
      ext
      have hi1 : (i : ℕ) + 1 < k := hi
      simp [j, putnam_2023_b3_idx1, Fin.val_add_one_of_lt' hi1]
    simpa [s, e, Function.comp_def, hj0, hj1] using hne
  · intro i hi
    let i1 : Fin k := ⟨i.1 + 1, by omega⟩
    let i2 : Fin k := ⟨i.1 + 2, by omega⟩
    have hi1_lt : (i : ℕ) + 1 < k := by omega
    have hi2_lt : (i : ℕ) + 2 < k := hi
    have hk2 : 2 < k := by omega
    have hi1_eq : i + 1 = i1 := by
      ext
      simpa [i1] using Fin.val_add_one_of_lt' hi1_lt
    have hi2_eq : i + 2 = i2 := by
      ext
      rw [Fin.val_add]
      simp [i2, Nat.mod_eq_of_lt hk2, Nat.mod_eq_of_lt hi2_lt]
    let jl : Fin (k - 1) := ⟨i.1, by omega⟩
    let jr : Fin (k - 1) := ⟨i.1 + 1, by omega⟩
    rcases putnam_2023_b3_turnVertices_middle_localExtrema hn x hcard i1
        (by simp [i1]) (by simp [i1]; omega) with
      ⟨j, hmid, hloc⟩
    have hmidval : (e i1 : ℕ) = j.1 + 1 := by
      simpa [e, s, putnam_2023_b3_triple1] using congrArg Fin.val hmid
    have hi_i1 : i < i1 := by
      rw [Fin.lt_def]
      simp [i1]
    have hi1_i2 : i1 < i2 := by
      rw [Fin.lt_def]
      simp [i1, i2]
    have he_i_i1 : (e i : ℕ) < (e i1 : ℕ) := by
      exact e.strictMono hi_i1
    have he_i1_i2 : (e i1 : ℕ) < (e i2 : ℕ) := by
      exact e.strictMono hi1_i2
    have hleft_rle :
        (((putnam_2023_b3_turnVertices hn x).orderEmbOfFin hcard
          (putnam_2023_b3_idx0 jl)) : Fin n).1 ≤ j.1 := by
      change (e (putnam_2023_b3_idx0 jl) : ℕ) ≤ j.1
      have hidx : putnam_2023_b3_idx0 jl = i := by
        ext
        simp [jl, putnam_2023_b3_idx0]
      rw [hidx]
      rw [hmidval] at he_i_i1
      omega
    have hleft_rlt :
        j.1 <
          (((putnam_2023_b3_turnVertices hn x).orderEmbOfFin hcard
            (putnam_2023_b3_idx1 jl)) : Fin n).1 := by
      change j.1 < (e (putnam_2023_b3_idx1 jl) : ℕ)
      have hidx : putnam_2023_b3_idx1 jl = i1 := by
        ext
        simp [jl, i1, putnam_2023_b3_idx1]
      rw [hidx, hmidval]
      omega
    have hleftSignEq :=
      putnam_2023_b3_turnVertices_adjacent_sign_eq_on_interval hn hno hcard jl
        (r := j.1) hleft_rle hleft_rlt
    have hleftOrder :=
      putnam_2023_b3_turnVertices_adjacent_endpoint_order hn hno hcard jl
    have hrightOrder :=
      putnam_2023_b3_turnVertices_adjacent_endpoint_order hn hno hcard jr
    rcases hloc with hmax | hmin
    · have hleftImmediate :
          putnam_2023_b3_adjSignNat x j.1 = true := by
        rcases hmax with ⟨hj01, _hj21⟩
        have hj0n : j.1 < n := by omega
        have hj1n : j.1 + 1 < n := by omega
        have hraw :
            putnam_2023_b3_sampleAtNat x j.1 <
              putnam_2023_b3_sampleAtNat x (j.1 + 1) := by
          simpa [putnam_2023_b3_sampleAtNat, putnam_2023_b3_triple0,
            putnam_2023_b3_triple1, hj0n, hj1n] using hj01
        simp [putnam_2023_b3_adjSignNat, hraw]
      have hleftSign :
          putnam_2023_b3_adjSignNat x
              (((putnam_2023_b3_turnVertices hn x).orderEmbOfFin hcard
                (putnam_2023_b3_idx0 jl)) : Fin n).1 = true :=
        hleftSignEq.symm.trans hleftImmediate
      have hleft :
          (x (e i) : ℝ) < (x (e i1) : ℝ) := by
        have hraw := hleftOrder.1 hleftSign
        simpa [s, e, jl, i1, putnam_2023_b3_idx0,
          putnam_2023_b3_idx1] using hraw
      have hrightSign :
          putnam_2023_b3_adjSignNat x
              (((putnam_2023_b3_turnVertices hn x).orderEmbOfFin hcard
                (putnam_2023_b3_idx0 jr)) : Fin n).1 = false := by
        rcases hmax with ⟨_hj01, hj21⟩
        have hj1n : j.1 + 1 < n := by omega
        have hj2n : j.1 + 2 < n := by omega
        have hnot :
            ¬ (x (putnam_2023_b3_triple1 j) : ℝ) <
              (x (putnam_2023_b3_triple2 j) : ℝ) :=
          not_lt_of_ge hj21.le
        change putnam_2023_b3_adjSignNat x (e i1).1 = false
        rw [hmidval]
        have hraw :
            ¬ putnam_2023_b3_sampleAtNat x (j.1 + 1) <
              putnam_2023_b3_sampleAtNat x (j.1 + 2) := by
          simpa [putnam_2023_b3_sampleAtNat, putnam_2023_b3_triple1,
            putnam_2023_b3_triple2, hj1n, hj2n, Nat.add_assoc] using hnot
        simp [putnam_2023_b3_adjSignNat, hraw]
      have hright :
          (x (e i2) : ℝ) < (x (e i1) : ℝ) := by
        have hraw := hrightOrder.2 hrightSign
        simpa [s, e, jr, i1, i2, putnam_2023_b3_idx0,
          putnam_2023_b3_idx1] using hraw
      constructor
      · intro _h
        simpa [Function.comp_def, hi1_eq, hi2_eq] using hleft
      · intro _h
        simpa [Function.comp_def, hi1_eq, hi2_eq] using hright
    · have hleftImmediate :
          putnam_2023_b3_adjSignNat x j.1 = false := by
        rcases hmin with ⟨hj10, _hj12⟩
        have hj0n : j.1 < n := by omega
        have hj1n : j.1 + 1 < n := by omega
        have hnot :
            ¬ (x (putnam_2023_b3_triple0 j) : ℝ) <
              (x (putnam_2023_b3_triple1 j) : ℝ) :=
          not_lt_of_ge hj10.le
        have hraw :
            ¬ putnam_2023_b3_sampleAtNat x j.1 <
              putnam_2023_b3_sampleAtNat x (j.1 + 1) := by
          simpa [putnam_2023_b3_sampleAtNat, putnam_2023_b3_triple0,
            putnam_2023_b3_triple1, hj0n, hj1n] using hnot
        simp [putnam_2023_b3_adjSignNat, hraw]
      have hleftSign :
          putnam_2023_b3_adjSignNat x
              (((putnam_2023_b3_turnVertices hn x).orderEmbOfFin hcard
                (putnam_2023_b3_idx0 jl)) : Fin n).1 = false :=
        hleftSignEq.symm.trans hleftImmediate
      have hleft :
          (x (e i1) : ℝ) < (x (e i) : ℝ) := by
        have hraw := hleftOrder.2 hleftSign
        simpa [s, e, jl, i1, putnam_2023_b3_idx0,
          putnam_2023_b3_idx1] using hraw
      have hrightSign :
          putnam_2023_b3_adjSignNat x
              (((putnam_2023_b3_turnVertices hn x).orderEmbOfFin hcard
                (putnam_2023_b3_idx0 jr)) : Fin n).1 = true := by
        rcases hmin with ⟨_hj10, hj12⟩
        have hj1n : j.1 + 1 < n := by omega
        have hj2n : j.1 + 2 < n := by omega
        change putnam_2023_b3_adjSignNat x (e i1).1 = true
        rw [hmidval]
        have hraw :
            putnam_2023_b3_sampleAtNat x (j.1 + 1) <
              putnam_2023_b3_sampleAtNat x (j.1 + 2) := by
          simpa [putnam_2023_b3_sampleAtNat, putnam_2023_b3_triple1,
            putnam_2023_b3_triple2, hj1n, hj2n, Nat.add_assoc] using hj12
        simp [putnam_2023_b3_adjSignNat, hraw]
      have hright :
          (x (e i1) : ℝ) < (x (e i2) : ℝ) := by
        have hraw := hrightOrder.1 hrightSign
        simpa [s, e, jr, i1, i2, putnam_2023_b3_idx0,
          putnam_2023_b3_idx1] using hraw
      constructor
      · intro hbad
        have hbad' : (x (e i2) : ℝ) < (x (e i1) : ℝ) := by
          simpa [Function.comp_def, hi1_eq, hi2_eq] using hbad
        exact False.elim ((not_lt_of_ge hright.le) hbad')
      · intro hbad
        have hbad' : (x (e i) : ℝ) < (x (e i1) : ℝ) := by
          simpa [Function.comp_def, hi1_eq] using hbad
        exact False.elim ((not_lt_of_ge hleft.le) hbad')

private lemma putnam_2023_b3_turnVertices_canonicalGood
    {n : ℕ} (hn : 2 ≤ n) {x : Fin n → Icc (0 : ℝ) 1}
    (hno : putnam_2023_b3_noAdjacentTies x) :
    putnam_2023_b3_canonicalGood n
      (putnam_2023_b3_turnVertices hn x).card x :=
  putnam_2023_b3_turnVertices_canonicalGood_of_card hn hno rfl

private noncomputable def putnam_2023_b3_selectedAdjWitness
    {n k : ℕ} [NeZero k] (x : Fin n → Icc (0 : ℝ) 1) (e : Fin k ↪o Fin n)
    (hzig : putnam_2023_b3_canonicalZigZag ((↑) ∘ x ∘ e))
    (j : Fin (k - 1)) :
    {r : Fin (n - 1) //
      (e (putnam_2023_b3_idx0 j)).1 ≤ r.1 ∧
        r.1 < (e (putnam_2023_b3_idx1 j)).1 ∧
          putnam_2023_b3_adjSign x r =
            (((x (e (putnam_2023_b3_idx0 j)) : ℝ) <
              (x (e (putnam_2023_b3_idx1 j)) : ℝ)) : Bool)} := by
  classical
  let p : Fin k := putnam_2023_b3_idx0 j
  let q : Fin k := putnam_2023_b3_idx1 j
  have hpq_fin : p < q := by
    simp [p, q, putnam_2023_b3_idx0, putnam_2023_b3_idx1]
  have hpq : (e p).1 < (e q).1 := by
    exact_mod_cast e.strictMono hpq_fin
  have hp_lt_n : (e p).1 < n := (e p).2
  have hq_lt_n : (e q).1 < n := (e q).2
  have hpq_nat : (e p).1 < (e q).1 := hpq
  have hne : (x (e q) : ℝ) ≠ (x (e p) : ℝ) := by
    rcases hzig with hk1 | hrest
    · have : k = 1 := hk1
      have : (j : ℕ) < 0 := by simpa [this] using j.2
      omega
    · have hp1 : p + 1 = q := by
        ext
        have hp_succ_lt : (p : ℕ) + 1 < k := by
          simp [p, putnam_2023_b3_idx0]
          omega
        rw [Fin.val_add_one_of_lt' hp_succ_lt]
        simp [p, q, putnam_2023_b3_idx0, putnam_2023_b3_idx1]
      have hp_succ_lt : (p : ℕ) + 1 < k := by
        simp [p, putnam_2023_b3_idx0]
        omega
      have hraw := hrest.1 p hp_succ_lt
      simpa [Function.comp_def, hp1] using hraw
  by_cases hup : (x (e p) : ℝ) < (x (e q) : ℝ)
  · have hsample :
        putnam_2023_b3_sampleAtNat x (e p).1 <
          putnam_2023_b3_sampleAtNat x (e q).1 := by
      simp [putnam_2023_b3_sampleAtNat, hp_lt_n, hq_lt_n, hup]
    let hw :=
      putnam_2023_b3_exists_adjacent_increase_nat
        (putnam_2023_b3_sampleAtNat x) hpq_nat hsample
    let r := Classical.choose hw
    have hrspec := Classical.choose_spec hw
    have hpr : (e p).1 ≤ r := hrspec.1
    have hrq : r < (e q).1 := hrspec.2.1
    have hrinc :
        putnam_2023_b3_sampleAtNat x r <
          putnam_2023_b3_sampleAtNat x (r + 1) := hrspec.2.2
    have hr_lt_n_sub : r < n - 1 := by omega
    refine ⟨⟨r, hr_lt_n_sub⟩, ?_⟩
    have hrn : r < n := by omega
    have hr1n : r + 1 < n := by omega
    have hadj : (x (putnam_2023_b3_idx0 ⟨r, hr_lt_n_sub⟩) : ℝ) <
        (x (putnam_2023_b3_idx1 ⟨r, hr_lt_n_sub⟩) : ℝ) := by
      simpa [putnam_2023_b3_sampleAtNat, putnam_2023_b3_idx0,
        putnam_2023_b3_idx1, hrn, hr1n] using hrinc
    constructor
    · simpa [p] using hpr
    constructor
    · simpa [q] using hrq
    · have hup_sub :
          x (e (putnam_2023_b3_idx0 j)) < x (e (putnam_2023_b3_idx1 j)) := by
        simpa [p, q] using hup
      simp [putnam_2023_b3_adjSign, hadj, hup_sub]
  · have hdown : (x (e q) : ℝ) < (x (e p) : ℝ) := by
      exact lt_of_le_of_ne (le_of_not_gt hup) hne
    have hsample :
        putnam_2023_b3_sampleAtNat x (e q).1 <
          putnam_2023_b3_sampleAtNat x (e p).1 := by
      simp [putnam_2023_b3_sampleAtNat, hp_lt_n, hq_lt_n, hdown]
    let hw :=
      putnam_2023_b3_exists_adjacent_decrease_nat
        (putnam_2023_b3_sampleAtNat x) hpq_nat hsample
    let r := Classical.choose hw
    have hrspec := Classical.choose_spec hw
    have hpr : (e p).1 ≤ r := hrspec.1
    have hrq : r < (e q).1 := hrspec.2.1
    have hrdec :
        putnam_2023_b3_sampleAtNat x (r + 1) <
          putnam_2023_b3_sampleAtNat x r := hrspec.2.2
    have hr_lt_n_sub : r < n - 1 := by omega
    refine ⟨⟨r, hr_lt_n_sub⟩, ?_⟩
    have hrn : r < n := by omega
    have hr1n : r + 1 < n := by omega
    have hnotadj :
        ¬(x (putnam_2023_b3_idx0 ⟨r, hr_lt_n_sub⟩) : ℝ) <
          (x (putnam_2023_b3_idx1 ⟨r, hr_lt_n_sub⟩) : ℝ) := by
      have hdec : (x (putnam_2023_b3_idx1 ⟨r, hr_lt_n_sub⟩) : ℝ) <
          (x (putnam_2023_b3_idx0 ⟨r, hr_lt_n_sub⟩) : ℝ) := by
        simpa [putnam_2023_b3_sampleAtNat, putnam_2023_b3_idx0,
          putnam_2023_b3_idx1, hrn, hr1n] using hrdec
      exact not_lt_of_ge hdec.le
    constructor
    · simpa [p] using hpr
    constructor
    · simpa [q] using hrq
    · have hle_sub :
          x (e (putnam_2023_b3_idx1 j)) ≤ x (e (putnam_2023_b3_idx0 j)) := by
        simpa [p, q] using hdown.le
      simp [putnam_2023_b3_adjSign, hnotadj, hle_sub]

private noncomputable def putnam_2023_b3_selectedAdjOrderEmb
    {n k : ℕ} [NeZero k] (x : Fin n → Icc (0 : ℝ) 1) (e : Fin k ↪o Fin n)
    (hzig : putnam_2023_b3_canonicalZigZag ((↑) ∘ x ∘ e)) :
    Fin (k - 1) ↪o Fin (n - 1) :=
  OrderEmbedding.ofStrictMono
    (fun j : Fin (k - 1) => (putnam_2023_b3_selectedAdjWitness x e hzig j).1)
    (by
      intro i j hij
      have hi_upper :=
        (putnam_2023_b3_selectedAdjWitness x e hzig i).2.2.1
      have hj_lower :=
        (putnam_2023_b3_selectedAdjWitness x e hzig j).2.1
      have hidx : putnam_2023_b3_idx1 i ≤ putnam_2023_b3_idx0 j := by
        rw [Fin.le_iff_val_le_val]
        simp [putnam_2023_b3_idx0, putnam_2023_b3_idx1]
        omega
      have heidx : (e (putnam_2023_b3_idx1 i)).1 ≤
          (e (putnam_2023_b3_idx0 j)).1 := by
        exact_mod_cast e.monotone hidx
      rw [Fin.lt_def]
      change ((putnam_2023_b3_selectedAdjWitness x e hzig i).1 : ℕ) <
        ((putnam_2023_b3_selectedAdjWitness x e hzig j).1 : ℕ)
      omega)

private noncomputable def putnam_2023_b3_selectedSigns
    {n k : ℕ} (x : Fin n → Icc (0 : ℝ) 1) (e : Fin k ↪o Fin n) :
    List Bool :=
  List.ofFn fun j : Fin (k - 1) =>
    (((x (e (putnam_2023_b3_idx0 j)) : ℝ) <
      (x (e (putnam_2023_b3_idx1 j)) : ℝ)) : Bool)

private lemma putnam_2023_b3_selectedSigns_sublist_adjSigns
    {n k : ℕ} [NeZero k] (x : Fin n → Icc (0 : ℝ) 1) (e : Fin k ↪o Fin n)
    (hzig : putnam_2023_b3_canonicalZigZag ((↑) ∘ x ∘ e)) :
    (putnam_2023_b3_selectedSigns x e).Sublist (putnam_2023_b3_adjSigns x) := by
  let oe := putnam_2023_b3_selectedAdjOrderEmb x e hzig
  have hsub :=
    putnam_2023_b3_list_ofFn_comp_orderEmb_sublist oe (putnam_2023_b3_adjSign x)
  have heq :
      putnam_2023_b3_selectedSigns x e =
        List.ofFn (fun j : Fin (k - 1) => putnam_2023_b3_adjSign x (oe j)) := by
    rw [putnam_2023_b3_selectedSigns]
    apply List.ofFn_inj.mpr
    funext j
    exact (putnam_2023_b3_selectedAdjWitness x e hzig j).2.2.2.symm
  simpa [putnam_2023_b3_adjSigns, heq] using hsub

private lemma putnam_2023_b3_selectedSigns_isChain_aux
    {k : ℕ} [NeZero k] (y : Fin k → ℝ)
    (hzig : putnam_2023_b3_canonicalZigZag y) :
    (List.ofFn fun j : Fin (k - 1) =>
      (((y (putnam_2023_b3_idx0 j)) < (y (putnam_2023_b3_idx1 j))) : Bool)).IsChain
        (· ≠ ·) := by
  rw [List.isChain_ofFn]
  intro i hi
  rcases hzig with hk1 | hrest
  · omega
  · let i0 : Fin k := ⟨i, by omega⟩
    let i1 : Fin k := ⟨i + 1, by omega⟩
    let i2 : Fin k := ⟨i + 2, by omega⟩
    have hi0_succ_lt : (i0 : ℕ) + 1 < k := by
      dsimp [i0]
      omega
    have hi1_succ_lt : (i1 : ℕ) + 1 < k := by
      dsimp [i1]
      omega
    have hi0_two_lt : (i0 : ℕ) + 2 < k := by
      dsimp [i0]
      omega
    have hi0_one : i0 + 1 = i1 := by
      apply Fin.ext
      simpa [i0, i1] using Fin.val_add_one_of_lt' hi0_succ_lt
    have hi1_one : i1 + 1 = i2 := by
      apply Fin.ext
      simpa [i1, i2] using Fin.val_add_one_of_lt' hi1_succ_lt
    have hi0_two : i0 + 2 = i2 := by
      apply Fin.ext
      have h2lt : 2 < k := by omega
      have hlt : (i0 : ℕ) + ((2 : Fin k) : ℕ) < k := by
        simpa [i0, Nat.mod_eq_of_lt h2lt] using hi0_two_lt
      simpa [i0, i2, Nat.mod_eq_of_lt h2lt] using Fin.val_add_eq_of_add_lt hlt
    have hiff : y i2 < y i1 ↔ y i0 < y i1 := by
      simpa [hi0_one, hi0_two] using hrest.2 i0 hi0_two_lt
    have hne21 : y i2 ≠ y i1 := by
      have hraw := hrest.1 i1 hi1_succ_lt
      simpa [hi1_one] using hraw
    change (((y i0) < (y i1)) : Bool) ≠ (((y i1) < (y i2)) : Bool)
    by_cases hA : y i0 < y i1
    · have hC : y i2 < y i1 := hiff.mpr hA
      have hnotB : ¬ y i1 < y i2 := not_lt_of_ge hC.le
      simp [hA, hnotB]
    · have hnotC : ¬ y i2 < y i1 := fun hc => hA (hiff.mp hc)
      have hB : y i1 < y i2 := by
        exact lt_of_le_of_ne (le_of_not_gt hnotC) (Ne.symm hne21)
      simp [hA, hB]

private lemma putnam_2023_b3_selectedSigns_isChain
    {n k : ℕ} [NeZero k] (x : Fin n → Icc (0 : ℝ) 1) (e : Fin k ↪o Fin n)
    (hzig : putnam_2023_b3_canonicalZigZag ((↑) ∘ x ∘ e)) :
    (putnam_2023_b3_selectedSigns x e).IsChain (· ≠ ·) := by
  simpa [putnam_2023_b3_selectedSigns, Function.comp_def]
    using putnam_2023_b3_selectedSigns_isChain_aux ((↑) ∘ x ∘ e) hzig

private lemma putnam_2023_b3_canonicalGood_le_zigzagStatistic
    {n k : ℕ} (x : Fin n → Icc (0 : ℝ) 1)
    (hgood : putnam_2023_b3_canonicalGood n k x) :
    k ≤ putnam_2023_b3_zigzagStatistic x := by
  rcases hgood with ⟨hk_nezero, e, hzig⟩
  haveI : NeZero k := hk_nezero
  have hkpos : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have hsub := putnam_2023_b3_selectedSigns_sublist_adjSigns x e hzig
  have hchain := putnam_2023_b3_selectedSigns_isChain x e hzig
  have hlen :=
    List.IsChain.length_le_length_destutter_ne hsub hchain
  have hsel_len : (putnam_2023_b3_selectedSigns x e).length = k - 1 := by
    simp [putnam_2023_b3_selectedSigns]
  have hle :
      k - 1 ≤
        ((putnam_2023_b3_adjSigns x).destutter
          (fun x y : Bool => x ≠ y)).length := by
    simpa [hsel_len] using hlen
  change
    k ≤
      ((putnam_2023_b3_adjSigns x).destutter
        (fun x y : Bool => x ≠ y)).length + 1
  omega

private lemma putnam_2023_b3_canonicalGood_one
    {n : ℕ} (hn : 1 ≤ n) (x : Fin n → Icc (0 : ℝ) 1) :
    putnam_2023_b3_canonicalGood n 1 x := by
  classical
  let e : Fin 1 ↪o Fin n :=
    OrderEmbedding.ofStrictMono
      (fun _ : Fin 1 => (⟨0, by omega⟩ : Fin n))
      (by
        intro i j hij
        rw [Fin.lt_def] at hij
        omega)
  exact ⟨inferInstance, e, Or.inl rfl⟩

private lemma putnam_2023_b3_canonicalLength_eq_zigzagStatistic
    {n : ℕ} (hn : 2 ≤ n) {x : Fin n → Icc (0 : ℝ) 1}
    (hno : putnam_2023_b3_noAdjacentTies x) :
    putnam_2023_b3_canonicalLength n x =
      putnam_2023_b3_zigzagStatistic x := by
  classical
  let P : ℕ → Prop := fun k ↦ putnam_2023_b3_canonicalGood n k x
  have hP1 : P 1 := putnam_2023_b3_canonicalGood_one (by omega) x
  have hfind_good : P (Nat.findGreatest P n) :=
    Nat.findGreatest_spec (P := P) (m := 1) (n := n) (by omega) hP1
  have hupper :
      Nat.findGreatest P n ≤ putnam_2023_b3_zigzagStatistic x :=
    putnam_2023_b3_canonicalGood_le_zigzagStatistic x hfind_good
  have hstat :
      putnam_2023_b3_zigzagStatistic x =
        (putnam_2023_b3_turnVertices hn x).card := by
    have hzig := putnam_2023_b3_zigzagStatistic_eq_localExtremaCard hn hno
    have hcard := putnam_2023_b3_turnVertices_card hn x
    omega
  have hstat_card :
      (putnam_2023_b3_turnVertices hn x).card =
        putnam_2023_b3_zigzagStatistic x := hstat.symm
  have hgood_stat : P (putnam_2023_b3_zigzagStatistic x) :=
    putnam_2023_b3_turnVertices_canonicalGood_of_card hn hno hstat_card
  have hstat_le_n : putnam_2023_b3_zigzagStatistic x ≤ n := by
    rw [hstat]
    simpa using Finset.card_le_univ (putnam_2023_b3_turnVertices hn x)
  have hlower :
      putnam_2023_b3_zigzagStatistic x ≤ Nat.findGreatest P n :=
    Nat.le_findGreatest (P := P) (m := putnam_2023_b3_zigzagStatistic x)
      (n := n) hstat_le_n hgood_stat
  apply le_antisymm
  · simpa [putnam_2023_b3_canonicalLength, P] using hupper
  · simpa [putnam_2023_b3_canonicalLength, P] using hlower

private lemma putnam_2023_b3_localExtremaContribution_sum_eq_card
    {n : ℕ} (x : Fin n → Icc (0 : ℝ) 1) :
    ∑ i : Fin (n - 2), putnam_2023_b3_localExtremaContribution x i =
      ((putnam_2023_b3_localExtremaIndexFinset x).card : ℝ) := by
  classical
  rw [putnam_2023_b3_localExtremaIndexFinset]
  rw [Finset.card_filter]
  rw [Nat.cast_sum]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  apply Finset.sum_congr rfl
  intro i _hi
  by_cases hmax : putnam_2023_b3_localMaxAt x i
  · by_cases hmin : putnam_2023_b3_localMinAt x i
    · rcases hmax with ⟨h01, _h21⟩
      rcases hmin with ⟨h10, _h12⟩
      exact False.elim ((not_lt_of_ge h01.le) h10)
    · simp [putnam_2023_b3_localExtremaContribution, hmax, hmin]
  · by_cases hmin : putnam_2023_b3_localMinAt x i
    · simp [putnam_2023_b3_localExtremaContribution, hmax, hmin]
    · simp [putnam_2023_b3_localExtremaContribution, hmax, hmin]

private lemma putnam_2023_b3_zigzagStatistic_eq_localExtremaContribution_sum
    {n : ℕ} (hn : 2 ≤ n) {x : Fin n → Icc (0 : ℝ) 1}
    (hno : putnam_2023_b3_noAdjacentTies x) :
    (putnam_2023_b3_zigzagStatistic x : ℝ) =
      2 + ∑ i : Fin (n - 2),
        putnam_2023_b3_localExtremaContribution x i := by
  classical
  have hzig := putnam_2023_b3_zigzagStatistic_eq_localExtremaCard hn hno
  have hsum := putnam_2023_b3_localExtremaContribution_sum_eq_card x
  calc
    (putnam_2023_b3_zigzagStatistic x : ℝ)
        = (2 + (putnam_2023_b3_localExtremaIndexFinset x).card : ℕ) := by
          exact_mod_cast hzig
    _ = 2 + ((putnam_2023_b3_localExtremaIndexFinset x).card : ℝ) := by
          norm_num
    _ = 2 + ∑ i : Fin (n - 2), putnam_2023_b3_localExtremaContribution x i := by
          rw [← hsum]

private abbrev putnam_2023_b3_I01 := Icc (0 : ℝ) 1

private lemma putnam_2023_b3_coordinateProjection_measurePreserving
    {n m : ℕ} (e : Fin m ↪ Fin n) :
    MeasurePreserving
      (fun x : Fin n → putnam_2023_b3_I01 => fun j : Fin m => x (e j)) := by
  classical
  let μn : Fin n → Measure putnam_2023_b3_I01 := fun _ => volume
  have hsrc : (volume : Measure (Fin n → putnam_2023_b3_I01)) = Measure.pi μn := by
    rw [MeasureTheory.volume_pi]
  let μm : Fin m → Measure putnam_2023_b3_I01 := fun _ => volume
  have htgt : (volume : Measure (Fin m → putnam_2023_b3_I01)) = Measure.pi μm := by
    rw [MeasureTheory.volume_pi]
  refine ⟨by fun_prop, ?_⟩
  rw [hsrc, htgt]
  have hindep : iIndepFun (fun i (x : Fin n → putnam_2023_b3_I01) => x i)
      (Measure.pi μn) := by
    exact ProbabilityTheory.iIndepFun_pi (μ := μn) (X := fun _ y => y)
      (fun _ => aemeasurable_id)
  have hsub := hindep.precomp e.injective
  have hmap := (ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map
      (μ := Measure.pi μn)
      (f := fun j (x : Fin n → putnam_2023_b3_I01) => x (e j))
      (fun j => (measurable_pi_apply (e j)).aemeasurable)).mp hsub
  rw [hmap]
  congr
  funext j
  have h_eval := (MeasureTheory.measurePreserving_eval μn (e j)).map_eq
  simpa [μn, μm] using h_eval

private def putnam_2023_b3_tripleEmbedding {n : ℕ} (i : Fin (n - 2)) :
    Fin 3 ↪ Fin n where
  toFun := fun j =>
    match j with
    | ⟨0, _⟩ => putnam_2023_b3_triple0 i
    | ⟨1, _⟩ => putnam_2023_b3_triple1 i
    | ⟨2, _⟩ => putnam_2023_b3_triple2 i
  inj' := by
    intro a b h
    fin_cases a <;> fin_cases b <;>
      simp [putnam_2023_b3_triple0, putnam_2023_b3_triple1,
        putnam_2023_b3_triple2] at h ⊢

private def putnam_2023_b3_adjacentEmbedding {n : ℕ} (i : Fin (n - 1)) :
    Fin 2 ↪ Fin n where
  toFun := fun j =>
    match j with
    | ⟨0, _⟩ => putnam_2023_b3_idx0 i
    | ⟨1, _⟩ => putnam_2023_b3_idx1 i
  inj' := by
    intro a b h
    fin_cases a <;> fin_cases b <;>
      simp [putnam_2023_b3_idx0, putnam_2023_b3_idx1] at h ⊢

private lemma putnam_2023_b3_tripleEmbedding_0 {n : ℕ} (i : Fin (n - 2)) :
    putnam_2023_b3_tripleEmbedding i 0 = putnam_2023_b3_triple0 i := rfl

private lemma putnam_2023_b3_tripleEmbedding_1 {n : ℕ} (i : Fin (n - 2)) :
    putnam_2023_b3_tripleEmbedding i 1 = putnam_2023_b3_triple1 i := rfl

private lemma putnam_2023_b3_tripleEmbedding_2 {n : ℕ} (i : Fin (n - 2)) :
    putnam_2023_b3_tripleEmbedding i 2 = putnam_2023_b3_triple2 i := rfl

private lemma putnam_2023_b3_adjacentEmbedding_0 {n : ℕ} (i : Fin (n - 1)) :
    putnam_2023_b3_adjacentEmbedding i 0 = putnam_2023_b3_idx0 i := rfl

private lemma putnam_2023_b3_adjacentEmbedding_1 {n : ℕ} (i : Fin (n - 1)) :
    putnam_2023_b3_adjacentEmbedding i 1 = putnam_2023_b3_idx1 i := rfl

private lemma putnam_2023_b3_prod_pair_ne_ae :
    ∀ᵐ z : putnam_2023_b3_I01 × (Fin 1 → putnam_2023_b3_I01)
      ∂((volume : Measure putnam_2023_b3_I01).prod
        (Measure.pi fun _ : Fin 1 => (volume : Measure putnam_2023_b3_I01))),
      (z.1 : ℝ) ≠ (z.2 0 : ℝ) := by
  rw [Measure.ae_prod_iff_ae_ae]
  · exact Filter.Eventually.of_forall fun x => by
      have h := MeasureTheory.Measure.ae_eval_ne
        (μ := fun _ : Fin 1 => (volume : Measure putnam_2023_b3_I01))
        (i := (0 : Fin 1)) x
      exact h.mono fun y hy hreal => hy (Subtype.ext hreal.symm)
  · exact (measurableSet_eq_fun
      (measurable_subtype_coe.comp measurable_fst)
      (measurable_subtype_coe.comp
        ((measurable_pi_apply (0 : Fin 1)).comp measurable_snd))).compl

private lemma putnam_2023_b3_pair_ne_ae :
    ∀ᵐ y : Fin 2 → putnam_2023_b3_I01,
      (y 0 : ℝ) ≠ (y 1 : ℝ) := by
  let e := MeasurableEquiv.piFinSuccAbove
    (fun _ : Fin 2 => putnam_2023_b3_I01) (0 : Fin 2)
  rw [MeasureTheory.volume_pi]
  suffices
    ∀ᵐ y : Fin 2 → putnam_2023_b3_I01
      ∂Measure.pi (fun _ : Fin 2 => (volume : Measure putnam_2023_b3_I01)),
      ((e y).1 : ℝ) ≠ ((e y).2 0 : ℝ) by
    exact this.mono fun y hy => by
      simpa [e, MeasurableEquiv.piFinSuccAbove, Fin.tail] using hy
  have hpull := (MeasureTheory.measurePreserving_piFinSuccAbove
    (fun _ : Fin 2 => (volume : Measure putnam_2023_b3_I01))
      (0 : Fin 2)).quasiMeasurePreserving.ae putnam_2023_b3_prod_pair_ne_ae
  simpa [e] using hpull

private lemma putnam_2023_b3_adjacent_ne_ae
    {n : ℕ} (i : Fin (n - 1)) :
    ∀ᵐ x : Fin n → putnam_2023_b3_I01,
      (x (putnam_2023_b3_idx0 i) : ℝ) ≠
        (x (putnam_2023_b3_idx1 i) : ℝ) := by
  let e := putnam_2023_b3_adjacentEmbedding i
  have hmp := putnam_2023_b3_coordinateProjection_measurePreserving e
  have hpull :
      ∀ᵐ x : Fin n → putnam_2023_b3_I01,
        (((fun j : Fin 2 => x (e j)) 0 : putnam_2023_b3_I01) : ℝ) ≠
          (((fun j : Fin 2 => x (e j)) 1 : putnam_2023_b3_I01) : ℝ) :=
    hmp.quasiMeasurePreserving.ae putnam_2023_b3_pair_ne_ae
  exact hpull.mono fun x hx => by
    simpa [e, putnam_2023_b3_adjacentEmbedding_0, putnam_2023_b3_adjacentEmbedding_1] using hx

private lemma putnam_2023_b3_noAdjacentTies_ae
    {n : ℕ} :
    ∀ᵐ x : Fin n → putnam_2023_b3_I01,
      putnam_2023_b3_noAdjacentTies x := by
  classical
  exact (Filter.eventually_all.mpr fun i => putnam_2023_b3_adjacent_ne_ae i).mono
    fun x hx i => hx i

private lemma putnam_2023_b3_canonicalLength_ae_eq_localExtrema_sum
    {n : ℕ} (hn : 2 ≤ n) :
    (fun x : Fin n → putnam_2023_b3_I01 =>
        (putnam_2023_b3_canonicalLength n x : ℝ)) =ᵐ[
          (volume : Measure (Fin n → putnam_2023_b3_I01))]
      fun x =>
        2 + ∑ i : Fin (n - 2),
          putnam_2023_b3_localExtremaContribution x i := by
  exact putnam_2023_b3_noAdjacentTies_ae.mono fun x hno => by
    have hlen := putnam_2023_b3_canonicalLength_eq_zigzagStatistic hn hno
    have hsum := putnam_2023_b3_zigzagStatistic_eq_localExtremaContribution_sum hn hno
    calc
      (putnam_2023_b3_canonicalLength n x : ℝ)
          = (putnam_2023_b3_zigzagStatistic x : ℝ) := by exact_mod_cast hlen
      _ = 2 + ∑ i : Fin (n - 2),
            putnam_2023_b3_localExtremaContribution x i := hsum

private lemma putnam_2023_b3_below_integral (y : putnam_2023_b3_I01) :
    ∫ t : putnam_2023_b3_I01,
      ({t' : putnam_2023_b3_I01 | t' < y}).indicator (fun _ => (1 : ℝ)) t =
        (y : ℝ) := by
  rw [integral_indicator]
  · rw [MeasureTheory.setIntegral_const]
    rw [show ({t' : putnam_2023_b3_I01 | t' < y}) = Iio y by rfl]
    rw [Measure.real, unitInterval.volume_Iio]
    simp [ENNReal.toReal_ofReal y.2.1]
  · measurability

private lemma putnam_2023_b3_above_integral (y : putnam_2023_b3_I01) :
    ∫ t : putnam_2023_b3_I01,
      ({t' : putnam_2023_b3_I01 | y < t'}).indicator (fun _ => (1 : ℝ)) t =
        1 - (y : ℝ) := by
  rw [integral_indicator]
  · rw [MeasureTheory.setIntegral_const]
    rw [show ({t' : putnam_2023_b3_I01 | y < t'}) = Ioi y by rfl]
    rw [Measure.real, unitInterval.volume_Ioi]
    simp [ENNReal.toReal_ofReal (sub_nonneg.mpr y.2.2)]
  · measurability

private lemma putnam_2023_b3_pair_below_integral
    (y : putnam_2023_b3_I01) :
    ∫ p : Fin 2 → putnam_2023_b3_I01,
      ({p : Fin 2 → putnam_2023_b3_I01 |
          (p 0 : ℝ) < (y : ℝ) ∧ (p 1 : ℝ) < (y : ℝ)}).indicator
            (fun _ => (1 : ℝ)) p = (y : ℝ) ^ 2 := by
  rw [← show
      (∫ p : Fin 2 → putnam_2023_b3_I01,
        (∏ i : Fin 2,
          ({t' : putnam_2023_b3_I01 | t' < y}).indicator
            (fun _ => (1 : ℝ)) (p i))) = (y : ℝ) ^ 2 by
    rw [MeasureTheory.volume_pi]
    rw [MeasureTheory.integral_fintype_prod_eq_prod]
    simp [putnam_2023_b3_below_integral, pow_two]]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun p => by
    simp only [Set.indicator, Fin.prod_univ_two]
    by_cases h0 : p 0 < y
    · by_cases h1 : p 1 < y <;> simp [h0, h1]
    · simp [h0]

private lemma putnam_2023_b3_pair_above_integral
    (y : putnam_2023_b3_I01) :
    ∫ p : Fin 2 → putnam_2023_b3_I01,
      ({p : Fin 2 → putnam_2023_b3_I01 |
          (y : ℝ) < (p 0 : ℝ) ∧ (y : ℝ) < (p 1 : ℝ)}).indicator
            (fun _ => (1 : ℝ)) p = (1 - (y : ℝ)) ^ 2 := by
  rw [← show
      (∫ p : Fin 2 → putnam_2023_b3_I01,
        (∏ i : Fin 2,
          ({t' : putnam_2023_b3_I01 | y < t'}).indicator
            (fun _ => (1 : ℝ)) (p i))) = (1 - (y : ℝ)) ^ 2 by
    rw [MeasureTheory.volume_pi]
    rw [MeasureTheory.integral_fintype_prod_eq_prod]
    simp [putnam_2023_b3_above_integral, pow_two]]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun p => by
    simp only [Set.indicator, Fin.prod_univ_two]
    by_cases h0 : y < p 0
    · by_cases h1 : y < p 1 <;> simp [h0, h1]
    · simp [h0]

private lemma putnam_2023_b3_integral_sq_unit :
    ∫ y : putnam_2023_b3_I01, ((y : ℝ) ^ 2 : ℝ) = (1 / 3 : ℝ) := by
  rw [show
      (∫ y : putnam_2023_b3_I01, ((y : ℝ) ^ 2 : ℝ)) =
        ∫ x in Set.Icc (0 : ℝ) 1, x ^ 2 from
    MeasureTheory.integral_subtype (s := Set.Icc (0 : ℝ) 1) measurableSet_Icc
      (fun x : ℝ => x ^ 2)]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc]
  rw [← intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num)]
  rw [integral_pow]
  norm_num

private lemma putnam_2023_b3_integral_one_sub_sq_unit :
    ∫ y : putnam_2023_b3_I01, ((1 - (y : ℝ)) ^ 2 : ℝ) =
      (1 / 3 : ℝ) := by
  rw [show
      (∫ y : putnam_2023_b3_I01, ((1 - (y : ℝ)) ^ 2 : ℝ)) =
        ∫ x in Set.Icc (0 : ℝ) 1, (1 - x) ^ 2 from
    MeasureTheory.integral_subtype (s := Set.Icc (0 : ℝ) 1) measurableSet_Icc
      (fun x : ℝ => (1 - x) ^ 2)]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc]
  rw [← intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num)]
  rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ 2) (1 : ℝ)
    (a := 0) (b := 1)]
  norm_num [integral_pow]

private lemma putnam_2023_b3_local_max3_integral :
    ∫ x : Fin 3 → putnam_2023_b3_I01,
      ({x : Fin 3 → putnam_2023_b3_I01 |
          (x 0 : ℝ) < (x 1 : ℝ) ∧ (x 2 : ℝ) < (x 1 : ℝ)}).indicator
            (fun _ => (1 : ℝ)) x = (1 / 3 : ℝ) := by
  let e := MeasurableEquiv.piFinSuccAbove
    (fun _ : Fin 3 => putnam_2023_b3_I01) (1 : Fin 3)
  rw [MeasureTheory.volume_pi]
  change
    (∫ x : Fin 3 → putnam_2023_b3_I01,
      ({z : putnam_2023_b3_I01 × (Fin 2 → putnam_2023_b3_I01) |
          (z.2 0 : ℝ) < (z.1 : ℝ) ∧ (z.2 1 : ℝ) < (z.1 : ℝ)}).indicator
            (fun _ => (1 : ℝ)) (e x)
        ∂Measure.pi (fun _ : Fin 3 => (volume : Measure putnam_2023_b3_I01))) =
      (1 / 3 : ℝ)
  rw [(MeasureTheory.measurePreserving_piFinSuccAbove
    (fun _ : Fin 3 => (volume : Measure putnam_2023_b3_I01))
      (1 : Fin 3)).integral_comp']
  rw [MeasureTheory.integral_prod, ← MeasureTheory.volume_pi]
  · refine Eq.trans ?_ putnam_2023_b3_integral_sq_unit
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun y => ?_
    beta_reduce
    rw [← putnam_2023_b3_pair_below_integral y]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    simp [Set.indicator_apply]
  · refine (integrable_const (1 : ℝ)).indicator ?_
    rw [Set.setOf_and]
    exact (measurableSet_lt
        (measurable_subtype_coe.comp ((measurable_pi_apply 0).comp measurable_snd))
        (measurable_subtype_coe.comp measurable_fst)).inter
      (measurableSet_lt
        (measurable_subtype_coe.comp ((measurable_pi_apply 1).comp measurable_snd))
        (measurable_subtype_coe.comp measurable_fst))

private lemma putnam_2023_b3_local_min3_integral :
    ∫ x : Fin 3 → putnam_2023_b3_I01,
      ({x : Fin 3 → putnam_2023_b3_I01 |
          (x 1 : ℝ) < (x 0 : ℝ) ∧ (x 1 : ℝ) < (x 2 : ℝ)}).indicator
            (fun _ => (1 : ℝ)) x = (1 / 3 : ℝ) := by
  let e := MeasurableEquiv.piFinSuccAbove
    (fun _ : Fin 3 => putnam_2023_b3_I01) (1 : Fin 3)
  rw [MeasureTheory.volume_pi]
  change
    (∫ x : Fin 3 → putnam_2023_b3_I01,
      ({z : putnam_2023_b3_I01 × (Fin 2 → putnam_2023_b3_I01) |
          (z.1 : ℝ) < (z.2 0 : ℝ) ∧ (z.1 : ℝ) < (z.2 1 : ℝ)}).indicator
            (fun _ => (1 : ℝ)) (e x)
        ∂Measure.pi (fun _ : Fin 3 => (volume : Measure putnam_2023_b3_I01))) =
      (1 / 3 : ℝ)
  rw [(MeasureTheory.measurePreserving_piFinSuccAbove
    (fun _ : Fin 3 => (volume : Measure putnam_2023_b3_I01))
      (1 : Fin 3)).integral_comp']
  rw [MeasureTheory.integral_prod, ← MeasureTheory.volume_pi]
  · refine Eq.trans ?_ putnam_2023_b3_integral_one_sub_sq_unit
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun y => ?_
    beta_reduce
    rw [← putnam_2023_b3_pair_above_integral y]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    simp [Set.indicator_apply]
  · refine (integrable_const (1 : ℝ)).indicator ?_
    rw [Set.setOf_and]
    exact (measurableSet_lt (measurable_subtype_coe.comp measurable_fst)
        (measurable_subtype_coe.comp ((measurable_pi_apply 0).comp measurable_snd))).inter
      (measurableSet_lt (measurable_subtype_coe.comp measurable_fst)
        (measurable_subtype_coe.comp ((measurable_pi_apply 1).comp measurable_snd)))

private lemma putnam_2023_b3_localMaxAt_integral
    {n : ℕ} (i : Fin (n - 2)) :
    ∫ x : Fin n → putnam_2023_b3_I01,
      ({x : Fin n → putnam_2023_b3_I01 | putnam_2023_b3_localMaxAt x i}).indicator
        (fun _ => (1 : ℝ)) x = (1 / 3 : ℝ) := by
  let e := putnam_2023_b3_tripleEmbedding i
  have hmp := putnam_2023_b3_coordinateProjection_measurePreserving e
  rw [← putnam_2023_b3_local_max3_integral]
  rw [← hmp.map_eq]
  rw [MeasureTheory.integral_map
    (hφ := hmp.aemeasurable)
    (hfm := by
      exact ((aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : Fin 3 → putnam_2023_b3_I01 => (1 : ℝ))
        (Measure.map (fun x : Fin n → putnam_2023_b3_I01 => fun j : Fin 3 => x (e j)) volume))).indicator
        (by measurability))
    (f :=
    fun y : Fin 3 → putnam_2023_b3_I01 =>
      ({y : Fin 3 → putnam_2023_b3_I01 |
          (y 0 : ℝ) < (y 1 : ℝ) ∧ (y 2 : ℝ) < (y 1 : ℝ)}).indicator
        (fun _ => (1 : ℝ)) y)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    classical
    change
      ({x : Fin n → putnam_2023_b3_I01 | putnam_2023_b3_localMaxAt x i}).indicator
          (fun _ => (1 : ℝ)) x =
        ({y : Fin 3 → putnam_2023_b3_I01 |
            (y 0 : ℝ) < (y 1 : ℝ) ∧ (y 2 : ℝ) < (y 1 : ℝ)}).indicator
          (fun _ => (1 : ℝ)) (fun j : Fin 3 => x (e j))
    have hiff :
        x ∈ {x : Fin n → putnam_2023_b3_I01 | putnam_2023_b3_localMaxAt x i} ↔
          (fun j : Fin 3 => x (e j)) ∈
            {y : Fin 3 → putnam_2023_b3_I01 |
              (y 0 : ℝ) < (y 1 : ℝ) ∧ (y 2 : ℝ) < (y 1 : ℝ)} := by
      simp [putnam_2023_b3_localMaxAt, e, putnam_2023_b3_tripleEmbedding_0,
        putnam_2023_b3_tripleEmbedding_1, putnam_2023_b3_tripleEmbedding_2]
    rw [Set.indicator_apply, Set.indicator_apply]
    by_cases h : x ∈ {x : Fin n → putnam_2023_b3_I01 | putnam_2023_b3_localMaxAt x i}
    · rw [if_pos h, if_pos (hiff.mp h)]
    · have hp :
          (fun j : Fin 3 => x (e j)) ∉
            {y : Fin 3 → putnam_2023_b3_I01 |
              (y 0 : ℝ) < (y 1 : ℝ) ∧ (y 2 : ℝ) < (y 1 : ℝ)} := by
        intro hp
        exact h (hiff.mpr hp)
      rw [if_neg h, if_neg hp]

private lemma putnam_2023_b3_localMinAt_integral
    {n : ℕ} (i : Fin (n - 2)) :
    ∫ x : Fin n → putnam_2023_b3_I01,
      ({x : Fin n → putnam_2023_b3_I01 | putnam_2023_b3_localMinAt x i}).indicator
        (fun _ => (1 : ℝ)) x = (1 / 3 : ℝ) := by
  let e := putnam_2023_b3_tripleEmbedding i
  have hmp := putnam_2023_b3_coordinateProjection_measurePreserving e
  rw [← putnam_2023_b3_local_min3_integral]
  rw [← hmp.map_eq]
  rw [MeasureTheory.integral_map
    (hφ := hmp.aemeasurable)
    (hfm := by
      exact ((aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : Fin 3 → putnam_2023_b3_I01 => (1 : ℝ))
        (Measure.map (fun x : Fin n → putnam_2023_b3_I01 => fun j : Fin 3 => x (e j)) volume))).indicator
        (by measurability))
    (f :=
    fun y : Fin 3 → putnam_2023_b3_I01 =>
      ({y : Fin 3 → putnam_2023_b3_I01 |
          (y 1 : ℝ) < (y 0 : ℝ) ∧ (y 1 : ℝ) < (y 2 : ℝ)}).indicator
        (fun _ => (1 : ℝ)) y)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    classical
    change
      ({x : Fin n → putnam_2023_b3_I01 | putnam_2023_b3_localMinAt x i}).indicator
          (fun _ => (1 : ℝ)) x =
        ({y : Fin 3 → putnam_2023_b3_I01 |
            (y 1 : ℝ) < (y 0 : ℝ) ∧ (y 1 : ℝ) < (y 2 : ℝ)}).indicator
          (fun _ => (1 : ℝ)) (fun j : Fin 3 => x (e j))
    have hiff :
        x ∈ {x : Fin n → putnam_2023_b3_I01 | putnam_2023_b3_localMinAt x i} ↔
          (fun j : Fin 3 => x (e j)) ∈
            {y : Fin 3 → putnam_2023_b3_I01 |
              (y 1 : ℝ) < (y 0 : ℝ) ∧ (y 1 : ℝ) < (y 2 : ℝ)} := by
      simp [putnam_2023_b3_localMinAt, e, putnam_2023_b3_tripleEmbedding_0,
        putnam_2023_b3_tripleEmbedding_1, putnam_2023_b3_tripleEmbedding_2]
    rw [Set.indicator_apply, Set.indicator_apply]
    by_cases h : x ∈ {x : Fin n → putnam_2023_b3_I01 | putnam_2023_b3_localMinAt x i}
    · rw [if_pos h, if_pos (hiff.mp h)]
    · have hp :
          (fun j : Fin 3 => x (e j)) ∉
            {y : Fin 3 → putnam_2023_b3_I01 |
              (y 1 : ℝ) < (y 0 : ℝ) ∧ (y 1 : ℝ) < (y 2 : ℝ)} := by
        intro hp
        exact h (hiff.mpr hp)
      rw [if_neg h, if_neg hp]

private lemma putnam_2023_b3_measurable_eval_real {n : ℕ} (i : Fin n) :
    Measurable (fun x : Fin n → putnam_2023_b3_I01 => (x i : ℝ)) :=
  continuous_subtype_val.measurable.comp (measurable_pi_apply i)

private lemma putnam_2023_b3_measurableSet_localMaxAt
    {n : ℕ} (i : Fin (n - 2)) :
    MeasurableSet
      {x : Fin n → putnam_2023_b3_I01 | putnam_2023_b3_localMaxAt x i} := by
  change MeasurableSet
    {x : Fin n → putnam_2023_b3_I01 |
      (x (putnam_2023_b3_triple0 i) : ℝ) <
          (x (putnam_2023_b3_triple1 i) : ℝ) ∧
        (x (putnam_2023_b3_triple2 i) : ℝ) <
          (x (putnam_2023_b3_triple1 i) : ℝ)}
  exact
    (measurableSet_lt
      (putnam_2023_b3_measurable_eval_real (putnam_2023_b3_triple0 i))
      (putnam_2023_b3_measurable_eval_real (putnam_2023_b3_triple1 i))).inter
    (measurableSet_lt
      (putnam_2023_b3_measurable_eval_real (putnam_2023_b3_triple2 i))
      (putnam_2023_b3_measurable_eval_real (putnam_2023_b3_triple1 i)))

private lemma putnam_2023_b3_measurableSet_localMinAt
    {n : ℕ} (i : Fin (n - 2)) :
    MeasurableSet
      {x : Fin n → putnam_2023_b3_I01 | putnam_2023_b3_localMinAt x i} := by
  change MeasurableSet
    {x : Fin n → putnam_2023_b3_I01 |
      (x (putnam_2023_b3_triple1 i) : ℝ) <
          (x (putnam_2023_b3_triple0 i) : ℝ) ∧
        (x (putnam_2023_b3_triple1 i) : ℝ) <
          (x (putnam_2023_b3_triple2 i) : ℝ)}
  exact
    (measurableSet_lt
      (putnam_2023_b3_measurable_eval_real (putnam_2023_b3_triple1 i))
      (putnam_2023_b3_measurable_eval_real (putnam_2023_b3_triple0 i))).inter
    (measurableSet_lt
      (putnam_2023_b3_measurable_eval_real (putnam_2023_b3_triple1 i))
      (putnam_2023_b3_measurable_eval_real (putnam_2023_b3_triple2 i)))

private lemma putnam_2023_b3_localMaxAt_indicator_eq
    {n : ℕ} (i : Fin (n - 2))
    [∀ x : Fin n → putnam_2023_b3_I01, Decidable (putnam_2023_b3_localMaxAt x i)] :
    (fun x : Fin n → putnam_2023_b3_I01 =>
        if putnam_2023_b3_localMaxAt x i then (1 : ℝ) else 0) =
      fun x =>
        ({x : Fin n → putnam_2023_b3_I01 |
            putnam_2023_b3_localMaxAt x i}).indicator
          (fun _ => (1 : ℝ)) x := by
  funext x
  rw [Set.indicator_apply]
  by_cases h : putnam_2023_b3_localMaxAt x i <;> simp [h]

private lemma putnam_2023_b3_localMinAt_indicator_eq
    {n : ℕ} (i : Fin (n - 2))
    [∀ x : Fin n → putnam_2023_b3_I01, Decidable (putnam_2023_b3_localMinAt x i)] :
    (fun x : Fin n → putnam_2023_b3_I01 =>
        if putnam_2023_b3_localMinAt x i then (1 : ℝ) else 0) =
      fun x =>
        ({x : Fin n → putnam_2023_b3_I01 |
            putnam_2023_b3_localMinAt x i}).indicator
          (fun _ => (1 : ℝ)) x := by
  funext x
  rw [Set.indicator_apply]
  by_cases h : putnam_2023_b3_localMinAt x i <;> simp [h]

private lemma putnam_2023_b3_localExtremaContribution_integrable
    {n : ℕ} (i : Fin (n - 2)) :
    Integrable
      (fun x : Fin n → putnam_2023_b3_I01 =>
        putnam_2023_b3_localExtremaContribution x i) := by
  classical
  change Integrable
    (fun x : Fin n → putnam_2023_b3_I01 =>
      (if putnam_2023_b3_localMaxAt x i then (1 : ℝ) else 0) +
        (if putnam_2023_b3_localMinAt x i then (1 : ℝ) else 0))
  change Integrable
    ((fun x : Fin n → putnam_2023_b3_I01 =>
        if putnam_2023_b3_localMaxAt x i then (1 : ℝ) else 0) +
      fun x =>
        if putnam_2023_b3_localMinAt x i then (1 : ℝ) else 0)
  rw [putnam_2023_b3_localMaxAt_indicator_eq i,
    putnam_2023_b3_localMinAt_indicator_eq i]
  exact ((integrable_const (1 : ℝ)).indicator
      (putnam_2023_b3_measurableSet_localMaxAt i)).add
    ((integrable_const (1 : ℝ)).indicator
      (putnam_2023_b3_measurableSet_localMinAt i))

private lemma putnam_2023_b3_localExtremaContribution_integral
    {n : ℕ} (i : Fin (n - 2)) :
    ∫ x : Fin n → putnam_2023_b3_I01,
      putnam_2023_b3_localExtremaContribution x i = (2 / 3 : ℝ) := by
  classical
  change
    ∫ x : Fin n → putnam_2023_b3_I01,
      (if putnam_2023_b3_localMaxAt x i then (1 : ℝ) else 0) +
        (if putnam_2023_b3_localMinAt x i then (1 : ℝ) else 0) =
      (2 / 3 : ℝ)
  rw [integral_add]
  · rw [putnam_2023_b3_localMaxAt_indicator_eq i,
      putnam_2023_b3_localMinAt_indicator_eq i]
    rw [putnam_2023_b3_localMaxAt_integral i,
      putnam_2023_b3_localMinAt_integral i]
    norm_num
  · rw [putnam_2023_b3_localMaxAt_indicator_eq i]
    exact (integrable_const (1 : ℝ)).indicator
      (putnam_2023_b3_measurableSet_localMaxAt i)
  · rw [putnam_2023_b3_localMinAt_indicator_eq i]
    exact (integrable_const (1 : ℝ)).indicator
      (putnam_2023_b3_measurableSet_localMinAt i)

private lemma putnam_2023_b3_canonicalLength_integral
    {n : ℕ} (hn : 2 ≤ n) :
    ∫ x : Fin n → putnam_2023_b3_I01,
      (putnam_2023_b3_canonicalLength n x : ℝ) =
        (2 * (n : ℝ) + 2) / 3 := by
  classical
  rw [integral_congr_ae
    (putnam_2023_b3_canonicalLength_ae_eq_localExtrema_sum hn)]
  have hsum_int :
      Integrable
        (fun x : Fin n → putnam_2023_b3_I01 =>
          ∑ i : Fin (n - 2), putnam_2023_b3_localExtremaContribution x i) :=
    integrable_finsetSum Finset.univ fun i _hi =>
      putnam_2023_b3_localExtremaContribution_integrable i
  rw [integral_add (integrable_const (2 : ℝ)) hsum_int]
  have hconst :
      ∫ _x : Fin n → putnam_2023_b3_I01, (2 : ℝ) = 2 := by
    simp
  rw [hconst]
  rw [integral_finsetSum Finset.univ]
  · simp_rw [putnam_2023_b3_localExtremaContribution_integral]
    simp [Finset.sum_const, Fintype.card_fin]
    have hnat : n = n - 2 + 2 := by omega
    have hreal : (n : ℝ) = ((n - 2 : ℕ) : ℝ) + 2 := by
      exact_mod_cast hnat
    rw [hreal]
    ring
  · intro i _hi
    exact putnam_2023_b3_localExtremaContribution_integrable i

noncomputable abbrev putnam_2023_b3_solution : ℕ → ℝ :=
  fun n : ℕ ↦ (2 * (n : ℝ) + 2) / 3
/--
A sequence $y_1, y_2, \ldots, y_k$ of real numbers is called zigzag if $k = 1$, or if $y_2 - y_1, y_3 - y_2, \ldots, y_k - y_{k-1}$ are nonzero and alternate in sign. Let $X_1, X_2,\ldots, X_n$ be chosen independently from the uniform distribution on $[0,1]$. Let $a(X_1, X_2, \ldots, X_n)$ be the largest value of $k$ for which there exists an increasing sequence of integers $i_1, i_2, \ldots, i_k$ such that $X_{i_1}, X_{i_2}, \ldots, X_{i_k}$ is zigzag. Find the expected value of $a(X_1, X_2, \ldots, X_n)$ for $n \ge 2$.
-/
theorem putnam_2023_b3
    (IsZigZag : {k : ℕ} → (Fin k → ℝ) → Prop)
    (IsZigZag_def : ∀ (k : ℕ) [NeZero k] (y : Fin k → ℝ),
      IsZigZag y ↔ k = 1 ∨ ((∀ i : Fin k, i + 1 < k → y (i + 1) ≠ y i)) ∧
        (∀ i : Fin k, i + 2 < k → (y (i + 2) < y (i + 1) ↔ y i < y (i + 1))))
    (n : ℕ)
    (hn : 2 ≤ n)
    (a : (Fin n → Icc (0 : ℝ) 1) → ℕ)
    (ha : ∀ x, IsGreatest {k | ∃ i : Fin k ↪o Fin n, IsZigZag ((↑) ∘ x ∘ i)} (a x)) :
    𝔼[(↑) ∘ a] = putnam_2023_b3_solution n :=
by
  classical
  have _ : 2 ≤ n := hn
  have hpoint :
      ∀ x : Fin n → Icc (0 : ℝ) 1,
        a x = putnam_2023_b3_canonicalLength n x := by
    intro x
    let P : ℕ → Prop := fun k ↦ putnam_2023_b3_canonicalGood n k x
    have ha_le_n : a x ≤ n := by
      rcases (ha x).1 with ⟨i, _hi⟩
      exact Fin.le_of_embedding i.toEmbedding
    have hmem_if_ne : a x ≠ 0 → P (a x) := by
      intro hne
      rcases (ha x).1 with ⟨i, hi⟩
      haveI : NeZero (a x) := ⟨hne⟩
      refine ⟨inferInstance, i, ?_⟩
      exact (IsZigZag_def (a x) (((↑) ∘ x ∘ i))).mp hi
    have hnot_above : ∀ ⦃m : ℕ⦄, a x < m → m ≤ n → ¬ P m := by
      intro m ham _hmn hm
      rcases hm with ⟨hm_nezero, e, hi⟩
      have hm_ne : m ≠ 0 := by omega
      haveI : NeZero m := hm_nezero
      let y : Fin m → ℝ := (↑) ∘ x ∘ e
      have hi_def :
          m = 1 ∨
            ((∀ j : Fin m, j + 1 < m → y (j + 1) ≠ y j)) ∧
              (∀ j : Fin m, j + 2 < m →
                (y (j + 2) < y (j + 1) ↔ y j < y (j + 1))) := by
        simpa [putnam_2023_b3_canonicalZigZag, y] using hi
      have hi_orig : IsZigZag y :=
        (IsZigZag_def m y).mpr hi_def
      have hm_le_a : m ≤ a x := (ha x).2 ⟨e, hi_orig⟩
      omega
    have hfg : Nat.findGreatest P n = a x := by
      rw [Nat.findGreatest_eq_iff]
      exact ⟨ha_le_n, hmem_if_ne, hnot_above⟩
    simpa [putnam_2023_b3_canonicalLength, P] using hfg.symm
  calc
    𝔼[(↑) ∘ a]
        = ∫ x : Fin n → Icc (0 : ℝ) 1,
            (putnam_2023_b3_canonicalLength n x : ℝ) := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall fun x ↦ by
            simpa [Function.comp_def] using
              congrArg (fun k : ℕ ↦ (k : ℝ)) (hpoint x)
    _ = (2 * (n : ℝ) + 2) / 3 :=
          putnam_2023_b3_canonicalLength_integral hn
    _ = putnam_2023_b3_solution n := by
          rw [putnam_2023_b3_solution]
