import Mathlib

open Nat

-- Note: uses (ℕ → ℕ → Bool) instead of (Fin m → Fin n → Bool)
private def putnam_2023_b1_init (m n : ℕ) : ℕ → ℕ → Bool :=
  fun i j => (i ≤ m - 2 ∧ j ≤ n - 2 : Bool)

private def putnam_2023_b1_move (m n : ℕ)
    (coins1 coins2 : ℕ → ℕ → Bool) : Prop :=
  ∃ i j, i < m - 1 ∧ j < n - 1 ∧
    coins1 i j ∧ !coins1 (i + 1) j ∧ !coins1 i (j + 1) ∧ !coins1 (i + 1) (j + 1) ∧
    !coins2 i j ∧ !coins2 (i + 1) j ∧ !coins2 i (j + 1) ∧ coins2 (i + 1) (j + 1) ∧
    (∀ i' j', ((i', j') ≠ (i, j) ∧ (i', j') ≠ (i + 1, j) ∧ (i', j') ≠ (i, j + 1) ∧ (i', j') ≠ (i + 1, j + 1))
      → coins1 i' j' = coins2 i' j')

private def putnam_2023_b1_seq (m n : ℕ) (seq : List (ℕ → ℕ → Bool)) : Prop :=
  seq.length ≥ 1 ∧ seq[0]! = putnam_2023_b1_init m n ∧
    (∀ i < seq.length - 1, putnam_2023_b1_move m n seq[i]! seq[i + 1]!)

private def putnam_2023_b1_reachable (m n : ℕ) : Set (ℕ → ℕ → Bool) :=
  {config | ∃ seq : List (ℕ → ℕ → Bool),
    putnam_2023_b1_seq m n seq ∧ config = seq.getLast!}

private def putnam_2023_b1_origins (m n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (m - 1)).product (Finset.range (n - 1))

private def putnam_2023_b1_upper (m n : ℕ) (moves : Finset (ℕ × ℕ)) : Prop :=
  moves ⊆ putnam_2023_b1_origins m n ∧
    ∀ ⦃a b : ℕ × ℕ⦄, a ∈ moves → b ∈ putnam_2023_b1_origins m n →
      a.1 ≤ b.1 → a.2 ≤ b.2 → b ∈ moves

private def putnam_2023_b1_configOf (m n : ℕ) (moves : Finset (ℕ × ℕ)) :
    ℕ → ℕ → Bool :=
  fun i j =>
    decide (((i < m - 1 ∧ j < n - 1 ∧ (i, j) ∉ moves) ∨
      (0 < i ∧ 0 < j ∧ (i - 1, j - 1) ∈ moves)))

private def putnam_2023_b1_upper_configs (m n : ℕ) : Set (ℕ → ℕ → Bool) :=
  {config | ∃ moves : Finset (ℕ × ℕ),
    putnam_2023_b1_upper m n moves ∧
      config = putnam_2023_b1_configOf m n moves}

private lemma putnam_2023_b1_mem_origins {m n : ℕ} {p : ℕ × ℕ} :
    p ∈ putnam_2023_b1_origins m n ↔ p.1 < m - 1 ∧ p.2 < n - 1 := by
  cases p
  simp [putnam_2023_b1_origins]

private lemma putnam_2023_b1_empty_upper (m n : ℕ) :
    putnam_2023_b1_upper m n ∅ := by
  simp [putnam_2023_b1_upper]

private lemma putnam_2023_b1_configOf_empty_eq_init {m n : ℕ}
    (hm : 1 < m) (hn : 1 < n) :
    putnam_2023_b1_configOf m n ∅ = putnam_2023_b1_init m n := by
  funext i j
  by_cases hrect : i < m - 1 ∧ j < n - 1
  · have hrect' : i ≤ m - 2 ∧ j ≤ n - 2 := by omega
    simp [putnam_2023_b1_configOf, putnam_2023_b1_init, hrect, hrect']
  · have hrect' : ¬(i ≤ m - 2 ∧ j ≤ n - 2) := by omega
    simp [putnam_2023_b1_configOf, putnam_2023_b1_init, hrect, hrect']

private lemma putnam_2023_b1_upper_ge {m n : ℕ} {moves : Finset (ℕ × ℕ)}
    (hupper : putnam_2023_b1_upper m n moves)
    {a b : ℕ × ℕ} (ha : a ∈ moves)
    (hb : b ∈ putnam_2023_b1_origins m n)
    (hrow : a.1 ≤ b.1) (hcol : a.2 ≤ b.2) :
    b ∈ moves :=
  hupper.2 ha hb hrow hcol

private lemma putnam_2023_b1_no_nw_mem {m n : ℕ} {moves : Finset (ℕ × ℕ)}
    (hupper : putnam_2023_b1_upper m n moves)
    {i j : ℕ} (hij : (i, j) ∈ putnam_2023_b1_origins m n)
    (hnot : (i, j) ∉ moves) (hi0 : 0 < i) (hj0 : 0 < j) :
    (i - 1, j - 1) ∉ moves := by
  intro hprev
  exact hnot (putnam_2023_b1_upper_ge hupper hprev hij (by omega) (by omega))

private lemma putnam_2023_b1_insert_upper {m n : ℕ} {moves : Finset (ℕ × ℕ)}
    (hupper : putnam_2023_b1_upper m n moves)
    {i j : ℕ} (hi : i < m - 1) (hj : j < n - 1)
    (heast : i + 1 < m - 1 → (i + 1, j) ∈ moves)
    (hsouth : j + 1 < n - 1 → (i, j + 1) ∈ moves) :
    putnam_2023_b1_upper m n (insert (i, j) moves) := by
  constructor
  · intro p hp
    rw [Finset.mem_insert] at hp
    rcases hp with rfl | hp
    · rw [putnam_2023_b1_mem_origins]
      exact ⟨hi, hj⟩
    · exact hupper.1 hp
  · intro a b ha hb hrow hcol
    rw [Finset.mem_insert] at ha ⊢
    rcases ha with rfl | ha
    · by_cases hb_eq : b = (i, j)
      · exact Or.inl hb_eq
      · right
        rw [putnam_2023_b1_mem_origins] at hb
        have hgt : i < b.1 ∨ j < b.2 := by
          by_contra h
          push_neg at h
          apply hb_eq
          ext <;> omega
        rcases hgt with hgt | hgt
        · have he : (i + 1, j) ∈ moves := heast (by omega)
          exact putnam_2023_b1_upper_ge hupper he
            (by rw [putnam_2023_b1_mem_origins]; exact hb) (by omega) (by omega)
        · have hs : (i, j + 1) ∈ moves := hsouth (by omega)
          exact putnam_2023_b1_upper_ge hupper hs
            (by rw [putnam_2023_b1_mem_origins]; exact hb) (by omega) (by omega)
    · right
      exact putnam_2023_b1_upper_ge hupper ha hb hrow hcol

private lemma putnam_2023_b1_configOf_true_iff {m n : ℕ}
    {moves : Finset (ℕ × ℕ)} {i j : ℕ} :
    putnam_2023_b1_configOf m n moves i j = true ↔
      ((i < m - 1 ∧ j < n - 1 ∧ (i, j) ∉ moves) ∨
        (0 < i ∧ 0 < j ∧ (i - 1, j - 1) ∈ moves)) := by
  simp [putnam_2023_b1_configOf]

private lemma putnam_2023_b1_configOf_false_iff {m n : ℕ}
    {moves : Finset (ℕ × ℕ)} {i j : ℕ} :
    putnam_2023_b1_configOf m n moves i j = false ↔
      ¬(((i < m - 1 ∧ j < n - 1 ∧ (i, j) ∉ moves) ∨
        (0 < i ∧ 0 < j ∧ (i - 1, j - 1) ∈ moves))) := by
  rw [← Bool.not_eq_true, putnam_2023_b1_configOf_true_iff]

private abbrev putnam_2023_b1_cutoff (m n : ℕ) :=
  {t : Fin (m - 1) → Fin n // Antitone t}

private noncomputable def putnam_2023_b1_cutoffToSym {m n : ℕ}
    (t : putnam_2023_b1_cutoff m n) : Sym (Fin n) (m - 1) :=
  ⟨(List.ofFn t.1 : Multiset (Fin n)), by simp⟩

private noncomputable def putnam_2023_b1_symToCutoff {m n : ℕ}
    (s : Sym (Fin n) (m - 1)) : putnam_2023_b1_cutoff m n := by
  let l : List (Fin n) := Multiset.sort s.1 (fun a b : Fin n => a ≥ b)
  have hlen : l.length = m - 1 := by
    dsimp [l]
    rw [Multiset.length_sort]
    exact s.2
  refine ⟨(fun i : Fin (m - 1) => l[i.1]'(by rw [hlen]; exact i.2)), ?_⟩
  intro i j hij
  dsimp
  apply List.SortedGE.getElem_ge_getElem_of_le
  · dsimp [l]
    exact (Multiset.pairwise_sort s.1 (fun a b : Fin n => a ≥ b)).sortedGE
  · exact hij

private noncomputable def putnam_2023_b1_cutoffSymEquiv (m n : ℕ) :
    putnam_2023_b1_cutoff m n ≃ Sym (Fin n) (m - 1) where
  toFun := putnam_2023_b1_cutoffToSym
  invFun := putnam_2023_b1_symToCutoff
  left_inv := by
    intro t
    apply Subtype.ext
    funext i
    dsimp [putnam_2023_b1_symToCutoff, putnam_2023_b1_cutoffToSym]
    have hsort :
        Multiset.sort (List.ofFn t.1 : Multiset (Fin n)) (fun a b : Fin n => a ≥ b) =
          List.ofFn t.1 := by
      apply List.Perm.eq_of_sortedGE
      · exact (Multiset.pairwise_sort (List.ofFn t.1 : Multiset (Fin n))
          (fun a b : Fin n => a ≥ b)).sortedGE
      · exact t.2.sortedGE_ofFn
      · exact Multiset.coe_eq_coe.mp
          (Multiset.sort_eq (List.ofFn t.1 : Multiset (Fin n))
            (fun a b : Fin n => a ≥ b))
    have hidx :
        i.1 <
          (Multiset.sort (List.ofFn t.1 : Multiset (Fin n))
            (fun a b : Fin n => a ≥ b)).length := by
      rw [hsort]
      simp
    calc
      (Multiset.sort (List.ofFn t.1 : Multiset (Fin n))
          (fun a b : Fin n => a ≥ b))[i.1]'hidx =
          (List.ofFn t.1)[i.1]'(by simp) := List.getElem_of_eq hsort hidx
      _ = t.1 i := by
          rw [List.getElem_ofFn]
  right_inv := by
    intro s
    apply Subtype.ext
    change (List.ofFn (putnam_2023_b1_symToCutoff s).1 : Multiset (Fin n)) = s.1
    have hsort :
        List.ofFn (putnam_2023_b1_symToCutoff s).1 =
          Multiset.sort s.1 (fun a b : Fin n => a ≥ b) := by
      apply List.ext_getElem
      · simp [putnam_2023_b1_symToCutoff]
      · intro i hi1 hi2
        simp [putnam_2023_b1_symToCutoff]
    rw [hsort]
    exact Multiset.sort_eq s.1 (fun a b : Fin n => a ≥ b)

private noncomputable def putnam_2023_b1_movesToCutoff {m n : ℕ}
    (hn : 1 < n) {moves : Finset (ℕ × ℕ)}
    (_hupper : putnam_2023_b1_upper m n moves) :
    Fin (m - 1) → Fin n :=
  fun i =>
    if hrow : ∃ j, j < n - 1 ∧ (i.1, j) ∈ moves then
      ⟨Nat.find hrow, by
        have hspec := Nat.find_spec hrow
        omega⟩
    else
      ⟨n - 1, by omega⟩

private lemma putnam_2023_b1_mem_iff_movesToCutoff_le {m n : ℕ}
    (hn : 1 < n) {moves : Finset (ℕ × ℕ)}
    (hupper : putnam_2023_b1_upper m n moves)
    {i j : ℕ} (hi : i < m - 1) (hj : j < n - 1) :
    (i, j) ∈ moves ↔
      (putnam_2023_b1_movesToCutoff hn hupper ⟨i, hi⟩).1 ≤ j := by
  classical
  unfold putnam_2023_b1_movesToCutoff
  by_cases hrow : ∃ j, j < n - 1 ∧ (i, j) ∈ moves
  · rw [dif_pos hrow]
    change (i, j) ∈ moves ↔ Nat.find hrow ≤ j
    constructor
    · intro hmem
      exact Nat.find_le (h := hrow) ⟨hj, hmem⟩
    · intro hle
      have hspec := Nat.find_spec hrow
      exact putnam_2023_b1_upper_ge hupper hspec.2
        (by rw [putnam_2023_b1_mem_origins]; exact ⟨hi, hj⟩)
        le_rfl hle
  · rw [dif_neg hrow]
    change (i, j) ∈ moves ↔ n - 1 ≤ j
    constructor
    · intro hmem
      exact (hrow ⟨j, hj, hmem⟩).elim
    · intro hle
      omega

private lemma putnam_2023_b1_movesToCutoff_antitone {m n : ℕ}
    (hn : 1 < n) {moves : Finset (ℕ × ℕ)}
    (hupper : putnam_2023_b1_upper m n moves) :
    Antitone (putnam_2023_b1_movesToCutoff hn hupper) := by
  classical
  intro i i' hii
  unfold putnam_2023_b1_movesToCutoff
  by_cases hrow : ∃ j, j < n - 1 ∧ (i.1, j) ∈ moves
  · have hspec := Nat.find_spec hrow
    have hrow' : ∃ j, j < n - 1 ∧ (i'.1, j) ∈ moves := by
      refine ⟨Nat.find hrow, hspec.1, ?_⟩
      exact putnam_2023_b1_upper_ge hupper hspec.2
        (by rw [putnam_2023_b1_mem_origins]; exact ⟨i'.2, hspec.1⟩)
        hii le_rfl
    rw [dif_pos hrow, dif_pos hrow']
    change Nat.find hrow' ≤ Nat.find hrow
    exact Nat.find_le (h := hrow') ⟨hspec.1,
      putnam_2023_b1_upper_ge hupper hspec.2
        (by rw [putnam_2023_b1_mem_origins]; exact ⟨i'.2, hspec.1⟩)
        hii le_rfl⟩
  · by_cases hrow' : ∃ j, j < n - 1 ∧ (i'.1, j) ∈ moves
    · rw [dif_neg hrow, dif_pos hrow']
      change Nat.find hrow' ≤ n - 1
      have hspec := Nat.find_spec hrow'
      omega
    · rw [dif_neg hrow, dif_neg hrow']

private noncomputable def putnam_2023_b1_cutoffToMoves {m n : ℕ}
    (t : Fin (m - 1) → Fin n) : Finset (ℕ × ℕ) :=
  (putnam_2023_b1_origins m n).filter fun p =>
    if hi : p.1 < m - 1 then t ⟨p.1, hi⟩ ≤ p.2 else False

private lemma putnam_2023_b1_mem_cutoffToMoves {m n : ℕ}
    {t : Fin (m - 1) → Fin n} {i j : ℕ}
    (hi : i < m - 1) (hj : j < n - 1) :
    (i, j) ∈ putnam_2023_b1_cutoffToMoves t ↔ t ⟨i, hi⟩ ≤ j := by
  classical
  simp [putnam_2023_b1_cutoffToMoves, putnam_2023_b1_mem_origins, hi, hj]

private lemma putnam_2023_b1_cutoffToMoves_upper {m n : ℕ}
    {t : Fin (m - 1) → Fin n} (ht : Antitone t) :
    putnam_2023_b1_upper m n (putnam_2023_b1_cutoffToMoves t) := by
  classical
  constructor
  · intro p hp
    exact (Finset.mem_filter.mp hp).1
  · intro a b ha hb hrow hcol
    rw [putnam_2023_b1_mem_origins] at hb
    have ha_origin : a ∈ putnam_2023_b1_origins m n := (Finset.mem_filter.mp ha).1
    rw [putnam_2023_b1_mem_origins] at ha_origin
    rw [putnam_2023_b1_mem_cutoffToMoves hb.1 hb.2]
    have hta :
        t ⟨a.1, ha_origin.1⟩ ≤ a.2 := by
      simpa [putnam_2023_b1_cutoffToMoves, putnam_2023_b1_mem_origins,
        ha_origin.1, ha_origin.2] using (Finset.mem_filter.mp ha).2
    exact le_trans (ht hrow) (le_trans hta hcol)

private lemma putnam_2023_b1_movesToCutoff_cutoffToMoves {m n : ℕ}
    (hn : 1 < n) {t : Fin (m - 1) → Fin n} (ht : Antitone t) :
    putnam_2023_b1_movesToCutoff hn (putnam_2023_b1_cutoffToMoves_upper ht) = t := by
  classical
  funext i
  apply Fin.ext
  by_cases hlt : (t i).1 < n - 1
  · have hrow :
        ∃ j, j < n - 1 ∧
          (i.1, j) ∈ putnam_2023_b1_cutoffToMoves t := by
      refine ⟨(t i).1, hlt, ?_⟩
      rw [putnam_2023_b1_mem_cutoffToMoves i.2 hlt]
    have hfind :
        Nat.find hrow = (t i).1 := by
      rw [Nat.find_eq_iff hrow]
      constructor
      · exact ⟨hlt, by rw [putnam_2023_b1_mem_cutoffToMoves i.2 hlt]⟩
      · intro j hj
        rw [not_and_or]
        by_cases hjn : j < n - 1
        · right
          intro hmem
          have hle := (putnam_2023_b1_mem_cutoffToMoves (m := m) (n := n)
            (t := t) i.2 hjn).mp hmem
          have hle' : (t i).1 ≤ j := by
            simpa using hle
          omega
        · exact Or.inl hjn
    simp [putnam_2023_b1_movesToCutoff, hrow, hfind]
  · have heq : (t i).1 = n - 1 := by
      have hle : (t i).1 ≤ n - 1 := by omega
      omega
    have hrow :
        ¬ ∃ j, j < n - 1 ∧
          (i.1, j) ∈ putnam_2023_b1_cutoffToMoves t := by
      rintro ⟨j, hj, hmem⟩
      have hle := (putnam_2023_b1_mem_cutoffToMoves (m := m) (n := n)
        (t := t) i.2 hj).mp hmem
      have hle' : (t i).1 ≤ j := by
        simpa using hle
      omega
    simp [putnam_2023_b1_movesToCutoff, hrow, heq]

private lemma putnam_2023_b1_cutoffToMoves_movesToCutoff {m n : ℕ}
    (hn : 1 < n) {moves : Finset (ℕ × ℕ)}
    (hupper : putnam_2023_b1_upper m n moves) :
    putnam_2023_b1_cutoffToMoves (putnam_2023_b1_movesToCutoff hn hupper) = moves := by
  classical
  ext p
  by_cases hp : p ∈ putnam_2023_b1_origins m n
  · rcases p with ⟨i, j⟩
    rw [putnam_2023_b1_mem_origins] at hp
    rw [putnam_2023_b1_mem_cutoffToMoves hp.1 hp.2]
    exact (putnam_2023_b1_mem_iff_movesToCutoff_le hn hupper hp.1 hp.2).symm
  · constructor
    · intro hmem
      exact (hp (Finset.mem_filter.mp hmem).1).elim
    · intro hmem
      exact (hp (hupper.1 hmem)).elim

private noncomputable def putnam_2023_b1_upperMovesEquivCutoff {m n : ℕ}
    (hn : 1 < n) :
    {moves : Finset (ℕ × ℕ) // putnam_2023_b1_upper m n moves} ≃
      putnam_2023_b1_cutoff m n where
  toFun moves :=
    ⟨putnam_2023_b1_movesToCutoff hn moves.2,
      putnam_2023_b1_movesToCutoff_antitone hn moves.2⟩
  invFun t :=
    ⟨putnam_2023_b1_cutoffToMoves t.1,
      putnam_2023_b1_cutoffToMoves_upper t.2⟩
  left_inv := by
    intro moves
    apply Subtype.ext
    exact putnam_2023_b1_cutoffToMoves_movesToCutoff hn moves.2
  right_inv := by
    intro t
    apply Subtype.ext
    exact putnam_2023_b1_movesToCutoff_cutoffToMoves hn t.2

private lemma putnam_2023_b1_configOf_true_of_lt_cutoff {m n : ℕ}
    (hn : 1 < n) {moves : Finset (ℕ × ℕ)}
    (hupper : putnam_2023_b1_upper m n moves)
    {i j : ℕ} (hi : i < m - 1)
    (hj : j < (putnam_2023_b1_movesToCutoff hn hupper ⟨i, hi⟩).1) :
    putnam_2023_b1_configOf m n moves i j = true := by
  rw [putnam_2023_b1_configOf_true_iff]
  refine Or.inl ⟨hi, ?_, ?_⟩
  · have hlt : (putnam_2023_b1_movesToCutoff hn hupper ⟨i, hi⟩).1 < n := by
      exact (putnam_2023_b1_movesToCutoff hn hupper ⟨i, hi⟩).2
    omega
  · intro hmem
    have hjn : j < n - 1 := by
      have hlt : (putnam_2023_b1_movesToCutoff hn hupper ⟨i, hi⟩).1 < n := by
        exact (putnam_2023_b1_movesToCutoff hn hupper ⟨i, hi⟩).2
      omega
    have hle :=
      (putnam_2023_b1_mem_iff_movesToCutoff_le hn hupper hi hjn).mp hmem
    omega

private lemma putnam_2023_b1_configOf_false_at_cutoff {m n : ℕ}
    (hn : 1 < n) {moves : Finset (ℕ × ℕ)}
    (hupper : putnam_2023_b1_upper m n moves)
    {i : ℕ} (hi : i < m - 1)
    (hcut : (putnam_2023_b1_movesToCutoff hn hupper ⟨i, hi⟩).1 < n - 1) :
    putnam_2023_b1_configOf m n moves i
      (putnam_2023_b1_movesToCutoff hn hupper ⟨i, hi⟩).1 = false := by
  rw [putnam_2023_b1_configOf_false_iff]
  intro h
  rcases h with ⟨_, _, hnot⟩ | ⟨hi0, hj0, hprev⟩
  · exact hnot
      ((putnam_2023_b1_mem_iff_movesToCutoff_le hn hupper hi hcut).mpr le_rfl)
  · have hprevi : i - 1 < m - 1 := by omega
    have hprevj :
        (putnam_2023_b1_movesToCutoff hn hupper ⟨i, hi⟩).1 - 1 < n - 1 := by
      omega
    have hle_prev :=
      (putnam_2023_b1_mem_iff_movesToCutoff_le hn hupper hprevi hprevj).mp hprev
    have hanti := putnam_2023_b1_movesToCutoff_antitone hn hupper
      (show (⟨i - 1, hprevi⟩ : Fin (m - 1)) ≤ ⟨i, hi⟩ from Nat.sub_le i 1)
    have hanti' :
        (putnam_2023_b1_movesToCutoff hn hupper ⟨i, hi⟩).1 ≤
          (putnam_2023_b1_movesToCutoff hn hupper ⟨i - 1, hprevi⟩).1 := by
      exact hanti
    omega

private lemma putnam_2023_b1_configOf_injOn_upper {m n : ℕ} (hn : 1 < n) :
    Set.InjOn (putnam_2023_b1_configOf m n)
      {moves : Finset (ℕ × ℕ) | putnam_2023_b1_upper m n moves} := by
  classical
  intro moves₁ hmoves₁ moves₂ hmoves₂ hcfg
  have hcut :
      putnam_2023_b1_movesToCutoff hn hmoves₁ =
        putnam_2023_b1_movesToCutoff hn hmoves₂ := by
    funext i
    apply Fin.ext
    by_contra hne
    have hlt_or :
        (putnam_2023_b1_movesToCutoff hn hmoves₁ i).1 <
            (putnam_2023_b1_movesToCutoff hn hmoves₂ i).1 ∨
          (putnam_2023_b1_movesToCutoff hn hmoves₂ i).1 <
            (putnam_2023_b1_movesToCutoff hn hmoves₁ i).1 := by
      omega
    rcases hlt_or with hlt | hlt
    · have hcutlt :
          (putnam_2023_b1_movesToCutoff hn hmoves₁ i).1 < n - 1 := by
        have hle : (putnam_2023_b1_movesToCutoff hn hmoves₂ i).1 ≤ n - 1 := by
          omega
        omega
      have hfalse :=
        putnam_2023_b1_configOf_false_at_cutoff hn hmoves₁ i.2 hcutlt
      have htrue :=
        putnam_2023_b1_configOf_true_of_lt_cutoff hn hmoves₂ i.2 hlt
      have heq := congrFun (congrFun hcfg i.1)
        (putnam_2023_b1_movesToCutoff hn hmoves₁ i).1
      rw [hfalse, htrue] at heq
      contradiction
    · have hcutlt :
          (putnam_2023_b1_movesToCutoff hn hmoves₂ i).1 < n - 1 := by
        have hle : (putnam_2023_b1_movesToCutoff hn hmoves₁ i).1 ≤ n - 1 := by
          omega
        omega
      have hfalse :=
        putnam_2023_b1_configOf_false_at_cutoff hn hmoves₂ i.2 hcutlt
      have htrue :=
        putnam_2023_b1_configOf_true_of_lt_cutoff hn hmoves₁ i.2 hlt
      have heq := congrFun (congrFun hcfg i.1)
        (putnam_2023_b1_movesToCutoff hn hmoves₂ i).1
      rw [hfalse, htrue] at heq
      contradiction
  ext p
  by_cases hp : p ∈ putnam_2023_b1_origins m n
  · rcases p with ⟨i, j⟩
    rw [putnam_2023_b1_mem_origins] at hp
    rw [putnam_2023_b1_mem_iff_movesToCutoff_le hn hmoves₁ hp.1 hp.2,
      putnam_2023_b1_mem_iff_movesToCutoff_le hn hmoves₂ hp.1 hp.2, hcut]
  · constructor
    · intro hmem
      exact (hp (hmoves₁.1 hmem)).elim
    · intro hmem
      exact (hp (hmoves₂.1 hmem)).elim

private lemma putnam_2023_b1_upper_configs_image (m n : ℕ) :
    putnam_2023_b1_upper_configs m n =
      putnam_2023_b1_configOf m n ''
        {moves : Finset (ℕ × ℕ) | putnam_2023_b1_upper m n moves} := by
  ext config
  constructor
  · rintro ⟨moves, hupper, rfl⟩
    exact ⟨moves, hupper, rfl⟩
  · rintro ⟨moves, hupper, rfl⟩
    exact ⟨moves, hupper, rfl⟩

private lemma putnam_2023_b1_upper_moves_ncard_eq_choose {m n : ℕ}
    (hm : 1 < m) (hn : 1 < n) :
    ({moves : Finset (ℕ × ℕ) | putnam_2023_b1_upper m n moves}).ncard =
      Nat.choose (m + n - 2) (m - 1) := by
  classical
  calc
    ({moves : Finset (ℕ × ℕ) | putnam_2023_b1_upper m n moves}).ncard =
        (Set.univ : Set (putnam_2023_b1_cutoff m n)).ncard := by
      exact Set.ncard_congr'
        ((putnam_2023_b1_upperMovesEquivCutoff (m := m) (n := n) hn).trans
          (Equiv.Set.univ _).symm)
    _ = Nat.card (putnam_2023_b1_cutoff m n) := by
      rw [Set.ncard_univ]
    _ = Fintype.card (putnam_2023_b1_cutoff m n) := by
      rw [Nat.card_eq_fintype_card]
    _ = Fintype.card (Sym (Fin n) (m - 1)) := by
      exact Fintype.card_congr (putnam_2023_b1_cutoffSymEquiv m n)
    _ = Nat.choose (m + n - 2) (m - 1) := by
      rw [Sym.card_sym_eq_choose, Fintype.card_fin]
      congr 1
      omega

private lemma putnam_2023_b1_upper_configs_ncard_eq_choose {m n : ℕ}
    (hm : 1 < m) (hn : 1 < n) :
    (putnam_2023_b1_upper_configs m n).ncard =
      Nat.choose (m + n - 2) (m - 1) := by
  rw [putnam_2023_b1_upper_configs_image]
  rw [Set.ncard_image_of_injOn (putnam_2023_b1_configOf_injOn_upper hn)]
  exact putnam_2023_b1_upper_moves_ncard_eq_choose hm hn

private lemma putnam_2023_b1_configOf_origin_false_after_insert {m n : ℕ}
    {moves : Finset (ℕ × ℕ)}
    (hupper : putnam_2023_b1_upper m n moves)
    {i j : ℕ} (hi : i < m - 1) (hj : j < n - 1)
    (hnot : (i, j) ∉ moves) :
    putnam_2023_b1_configOf m n (insert (i, j) moves) i j = false := by
  rw [putnam_2023_b1_configOf_false_iff]
  intro h
  rcases h with ⟨_, _, hmem⟩ | ⟨hi0, hj0, hnw⟩
  · exact hmem (by simp)
  · rw [Finset.mem_insert] at hnw
    rcases hnw with hnw | hnw
    · injection hnw with hrow hcol
      omega
    · exact putnam_2023_b1_no_nw_mem hupper
        (by rw [putnam_2023_b1_mem_origins]; exact ⟨hi, hj⟩) hnot hi0 hj0 hnw

private lemma putnam_2023_b1_configOf_east_false {m n : ℕ}
    {moves : Finset (ℕ × ℕ)}
    (hupper : putnam_2023_b1_upper m n moves)
    {i j : ℕ} (hi : i < m - 1) (hj : j < n - 1)
    (hnot : (i, j) ∉ moves)
    (heast : i + 1 < m - 1 → (i + 1, j) ∈ moves) :
    putnam_2023_b1_configOf m n moves (i + 1) j = false := by
  rw [putnam_2023_b1_configOf_false_iff]
  intro h
  rcases h with ⟨hi1, _hj, hnot_east⟩ | ⟨_hi0, hj0, hnw⟩
  · exact hnot_east (heast hi1)
  · have hnw' : (i, j - 1) ∈ moves := by
      simpa using hnw
    exact hnot (putnam_2023_b1_upper_ge hupper hnw'
      (by rw [putnam_2023_b1_mem_origins]; exact ⟨hi, hj⟩) (by omega) (by omega))

private lemma putnam_2023_b1_configOf_south_false {m n : ℕ}
    {moves : Finset (ℕ × ℕ)}
    (hupper : putnam_2023_b1_upper m n moves)
    {i j : ℕ} (hi : i < m - 1) (hj : j < n - 1)
    (hnot : (i, j) ∉ moves)
    (hsouth : j + 1 < n - 1 → (i, j + 1) ∈ moves) :
    putnam_2023_b1_configOf m n moves i (j + 1) = false := by
  rw [putnam_2023_b1_configOf_false_iff]
  intro h
  rcases h with ⟨_hi, hj1, hnot_south⟩ | ⟨hi0, _hj0, hnw⟩
  · exact hnot_south (hsouth hj1)
  · have hnw' : (i - 1, j) ∈ moves := by
      simpa using hnw
    exact hnot (putnam_2023_b1_upper_ge hupper hnw'
      (by rw [putnam_2023_b1_mem_origins]; exact ⟨hi, hj⟩) (by omega) (by omega))

private lemma putnam_2023_b1_configOf_southeast_false {m n : ℕ}
    {moves : Finset (ℕ × ℕ)}
    (hupper : putnam_2023_b1_upper m n moves)
    {i j : ℕ}
    (hnot : (i, j) ∉ moves)
    (heast : i + 1 < m - 1 → (i + 1, j) ∈ moves) :
    putnam_2023_b1_configOf m n moves (i + 1) (j + 1) = false := by
  rw [putnam_2023_b1_configOf_false_iff]
  intro h
  rcases h with ⟨hi1, hj1, hnot_se⟩ | ⟨_hi0, _hj0, hnw⟩
  · have he : (i + 1, j) ∈ moves := heast hi1
    exact hnot_se (putnam_2023_b1_upper_ge hupper he
      (by rw [putnam_2023_b1_mem_origins]; exact ⟨hi1, hj1⟩) (by omega) (by omega))
  · exact hnot (by simpa using hnw)

private lemma putnam_2023_b1_configOf_southeast_true_after_insert {m n : ℕ}
    {moves : Finset (ℕ × ℕ)} {i j : ℕ} :
    putnam_2023_b1_configOf m n (insert (i, j) moves) (i + 1) (j + 1) = true := by
  rw [putnam_2023_b1_configOf_true_iff]
  exact Or.inr ⟨by omega, by omega, by simp⟩

private lemma putnam_2023_b1_configOf_insert_eq_of_ne {m n : ℕ}
    {moves : Finset (ℕ × ℕ)} {i j r s : ℕ}
    (hne : (r, s) ≠ (i, j)) (hne_se : (r, s) ≠ (i + 1, j + 1)) :
    putnam_2023_b1_configOf m n (insert (i, j) moves) r s =
      putnam_2023_b1_configOf m n moves r s := by
  have hself : ((r, s) ∈ insert (i, j) moves) ↔ (r, s) ∈ moves := by
    simp [Finset.mem_insert, hne]
  have hnw :
      (0 < r ∧ 0 < s ∧ (r - 1, s - 1) ∈ insert (i, j) moves) ↔
        (0 < r ∧ 0 < s ∧ (r - 1, s - 1) ∈ moves) := by
    constructor
    · rintro ⟨hr0, hs0, hmem⟩
      rw [Finset.mem_insert] at hmem
      rcases hmem with heq | hmem
      · exfalso
        apply hne_se
        injection heq with hr hs
        ext <;> omega
      · exact ⟨hr0, hs0, hmem⟩
    · rintro ⟨hr0, hs0, hmem⟩
      exact ⟨hr0, hs0, by simp [hmem]⟩
  simp only [putnam_2023_b1_configOf]
  congr 1
  apply propext
  constructor
  · rintro (⟨hr, hs, hnot⟩ | hprev)
    · exact Or.inl ⟨hr, hs, fun hmem => hnot (hself.mpr hmem)⟩
    · exact Or.inr (hnw.mp hprev)
  · rintro (⟨hr, hs, hnot⟩ | hprev)
    · exact Or.inl ⟨hr, hs, fun hmem => hnot (hself.mp hmem)⟩
    · exact Or.inr (hnw.mpr hprev)

private lemma putnam_2023_b1_configOf_insert_move {m n : ℕ}
    {moves : Finset (ℕ × ℕ)}
    (hupper : putnam_2023_b1_upper m n moves)
    {i j : ℕ} (hi : i < m - 1) (hj : j < n - 1)
    (hnot : (i, j) ∉ moves)
    (heast : i + 1 < m - 1 → (i + 1, j) ∈ moves)
    (hsouth : j + 1 < n - 1 → (i, j + 1) ∈ moves) :
    putnam_2023_b1_move m n
      (putnam_2023_b1_configOf m n moves)
      (putnam_2023_b1_configOf m n (insert (i, j) moves)) := by
  have hcoin :
      putnam_2023_b1_configOf m n moves i j = true :=
    putnam_2023_b1_configOf_true_iff.mpr (Or.inl ⟨hi, hj, hnot⟩)
  have heast_false :=
    putnam_2023_b1_configOf_east_false hupper hi hj hnot heast
  have hsouth_false :=
    putnam_2023_b1_configOf_south_false hupper hi hj hnot hsouth
  have hse_false :=
    putnam_2023_b1_configOf_southeast_false hupper hnot heast
  have hnew_origin :=
    putnam_2023_b1_configOf_origin_false_after_insert hupper hi hj hnot
  have hnew_east :
      putnam_2023_b1_configOf m n (insert (i, j) moves) (i + 1) j = false := by
    rw [putnam_2023_b1_configOf_insert_eq_of_ne]
    · exact heast_false
    · intro h
      injection h with hrow hcol
      omega
    · intro h
      injection h with hrow hcol
      omega
  have hnew_south :
      putnam_2023_b1_configOf m n (insert (i, j) moves) i (j + 1) = false := by
    rw [putnam_2023_b1_configOf_insert_eq_of_ne]
    · exact hsouth_false
    · intro h
      injection h with hrow hcol
      omega
    · intro h
      injection h with hrow hcol
      omega
  have hnew_se :=
    putnam_2023_b1_configOf_southeast_true_after_insert (m := m) (n := n)
      (moves := moves) (i := i) (j := j)
  refine ⟨i, j, hi, hj, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hcoin
  · simp [heast_false]
  · simp [hsouth_false]
  · simp [hse_false]
  · simp [hnew_origin]
  · simp [hnew_east]
  · simp [hnew_south]
  · exact hnew_se
  · intro r s hne
    exact (putnam_2023_b1_configOf_insert_eq_of_ne
      (m := m) (n := n) (moves := moves) (i := i) (j := j)
      (r := r) (s := s) hne.1 hne.2.2.2).symm

noncomputable abbrev putnam_2023_b1_solution : ℕ → ℕ → ℕ :=
  fun m n : ℕ => Nat.choose (m + n - 2) (m - 1)

private def putnam_2023_b1_bounded (m n : ℕ) (coins : ℕ → ℕ → Bool) : Prop :=
  ∀ i j, (m ≤ i ∨ n ≤ j) → coins i j = false

private def putnam_2023_b1_extend (m n : ℕ) (f : Fin m → Fin n → Bool) :
    ℕ → ℕ → Bool :=
  fun i j =>
    if hi : i < m then
      if hj : j < n then f ⟨i, hi⟩ ⟨j, hj⟩ else false
    else false

private lemma putnam_2023_b1_getLast!_eq_getElem!
    {α : Type*} [Inhabited α] (l : List α) (hl : 0 < l.length) :
    l.getLast! = l[l.length - 1]! := by
  have hne : l ≠ [] := by
    intro h
    simp [h] at hl
  have hidx : l.length - 1 < l.length := by omega
  rw [show l.getLast! = l.getLast hne by
    cases l with
    | nil => contradiction
    | cons a as => simp [List.getLast!]]
  rw [List.getLast_eq_getElem hne]
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
  simp

private lemma putnam_2023_b1_init_bounded {m n : ℕ} (hm : 1 < m) (hn : 1 < n) :
    putnam_2023_b1_bounded m n (putnam_2023_b1_init m n) := by
  intro i j hout
  unfold putnam_2023_b1_init
  apply Bool.eq_false_iff.mpr
  intro htrue
  rw [decide_eq_true_eq] at htrue
  omega

private lemma putnam_2023_b1_move_preserves_bounded {m n : ℕ}
    {coins1 coins2 : ℕ → ℕ → Bool}
    (hbounded : putnam_2023_b1_bounded m n coins1)
    (hmove : putnam_2023_b1_move m n coins1 coins2) :
    putnam_2023_b1_bounded m n coins2 := by
  rcases hmove with
    ⟨i, j, hi, hj, _hcoin, _he, _hs, _hse, _h2nw, _h2e, _h2s, _h2se, hsame⟩
  intro i' j' hout
  have hchanged_false :
      (i', j') = (i, j) ∨ (i', j') = (i + 1, j) ∨
        (i', j') = (i, j + 1) ∨ (i', j') = (i + 1, j + 1) → False := by
    intro hchg
    rcases hchg with hchg | hchg | hchg | hchg
    · injection hchg with hi' hj'
      omega
    · injection hchg with hi' hj'
      omega
    · injection hchg with hi' hj'
      omega
    · injection hchg with hi' hj'
      omega
  by_cases hchg :
      (i', j') = (i, j) ∨ (i', j') = (i + 1, j) ∨
        (i', j') = (i, j + 1) ∨ (i', j') = (i + 1, j + 1)
  · exact (hchanged_false hchg).elim
  · have hneqs :
        (i', j') ≠ (i, j) ∧ (i', j') ≠ (i + 1, j) ∧
          (i', j') ≠ (i, j + 1) ∧ (i', j') ≠ (i + 1, j + 1) := by
      constructor
      · intro h
        exact hchg (Or.inl h)
      constructor
      · intro h
        exact hchg (Or.inr (Or.inl h))
      constructor
      · intro h
        exact hchg (Or.inr (Or.inr (Or.inl h)))
      · intro h
        exact hchg (Or.inr (Or.inr (Or.inr h)))
    have heq := hsame i' j' hneqs
    rw [← heq]
    exact hbounded i' j' hout

private lemma putnam_2023_b1_seq_get_bounded {m n : ℕ}
    {seq : List (ℕ → ℕ → Bool)} (hm : 1 < m) (hn : 1 < n)
    (hseq : putnam_2023_b1_seq m n seq) :
    ∀ k < seq.length, putnam_2023_b1_bounded m n seq[k]! := by
  rcases hseq with ⟨hlen, hfirst, hmoves⟩
  intro k
  induction k with
  | zero =>
      intro hk
      have hinit := putnam_2023_b1_init_bounded (m := m) (n := n) hm hn
      simpa [hfirst] using hinit
  | succ k ih =>
      intro hk
      have hkprev : k < seq.length := by omega
      have hmove : putnam_2023_b1_move m n seq[k]! seq[k + 1]! :=
        hmoves k (by omega)
      exact putnam_2023_b1_move_preserves_bounded (ih hkprev) hmove

private lemma putnam_2023_b1_seq_last_bounded {m n : ℕ}
    {seq : List (ℕ → ℕ → Bool)} (hm : 1 < m) (hn : 1 < n)
    (hseq : putnam_2023_b1_seq m n seq) :
    putnam_2023_b1_bounded m n seq.getLast! := by
  have hlen : seq.length ≥ 1 := hseq.1
  have hpos : 0 < seq.length := by omega
  have hbounded := putnam_2023_b1_seq_get_bounded (m := m) (n := n) hm hn
    hseq (seq.length - 1) (by omega)
  rwa [putnam_2023_b1_getLast!_eq_getElem! seq hpos]

private lemma putnam_2023_b1_seq_snoc {m n : ℕ}
    {seq : List (ℕ → ℕ → Bool)} {coins : ℕ → ℕ → Bool}
    (hseq : putnam_2023_b1_seq m n seq)
    (hmove : putnam_2023_b1_move m n seq.getLast! coins) :
    putnam_2023_b1_seq m n (seq ++ [coins]) := by
  rcases hseq with ⟨hlen, hfirst, hmoves⟩
  have hpos : 0 < seq.length := by omega
  refine ⟨by simp, ?_, ?_⟩
  · have hfirst? : (seq ++ [coins])[0]? = seq[0]? :=
      List.getElem?_append_left hpos
    rw [List.getElem!_eq_getElem?_getD] at hfirst
    rwa [List.getElem!_eq_getElem?_getD, hfirst?]
  · intro i hi
    have hilen : i < seq.length := by
      simpa [List.length_append] using hi
    by_cases hlast : i = seq.length - 1
    · subst i
      have hidx : seq.length - 1 < seq.length := by omega
      have hget :
          (seq ++ [coins])[seq.length - 1]! = seq.getLast! := by
        rw [putnam_2023_b1_getLast!_eq_getElem! seq hpos]
        rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD,
          List.getElem?_append_left hidx]
      have hnext : (seq ++ [coins])[seq.length - 1 + 1]! = coins := by
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_right (by omega)]
        have hsub : seq.length - 1 + 1 - seq.length = 0 := by omega
        simp [hsub]
      rw [hget, hnext]
      exact hmove
    · have hi_old : i < seq.length - 1 := by omega
      have hi_succ : i + 1 < seq.length := by omega
      have hget :
          (seq ++ [coins])[i]! = seq[i]! := by
        rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD,
          List.getElem?_append_left hilen]
      have hnext :
          (seq ++ [coins])[i + 1]! = seq[i + 1]! := by
        rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD,
          List.getElem?_append_left hi_succ]
      simpa [hget, hnext] using hmoves i hi_old

private lemma putnam_2023_b1_getLast!_concat {α : Type*} [Inhabited α]
    (l : List α) (a : α) :
    (l ++ [a]).getLast! = a := by
  cases l <;> simp [List.getLast!]

private lemma putnam_2023_b1_init_reachable {m n : ℕ} :
    putnam_2023_b1_init m n ∈ putnam_2023_b1_reachable m n := by
  refine ⟨[putnam_2023_b1_init m n], ?_, by simp [List.getLast!]⟩
  simp [putnam_2023_b1_seq]

private lemma putnam_2023_b1_upper_config_reachable {m n : ℕ} (hm : 1 < m) (hn : 1 < n)
    {moves : Finset (ℕ × ℕ)}
    (hupper : putnam_2023_b1_upper m n moves) :
    putnam_2023_b1_configOf m n moves ∈ putnam_2023_b1_reachable m n := by
  classical
  let P : ℕ → Prop := fun k =>
    ∀ moves : Finset (ℕ × ℕ), moves.card = k →
      putnam_2023_b1_upper m n moves →
        putnam_2023_b1_configOf m n moves ∈ putnam_2023_b1_reachable m n
  have hP : P moves.card := by
    refine Nat.strong_induction_on moves.card ?_
    intro k ih moves hcard hupper
    by_cases hempty : moves = ∅
    · subst moves
      rw [putnam_2023_b1_configOf_empty_eq_init hm hn]
      exact putnam_2023_b1_init_reachable
    · have hne : moves.Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
      obtain ⟨x, hx, hmin⟩ := moves.exists_minimal hne
      rcases x with ⟨i, j⟩
      have hx_origin : (i, j) ∈ putnam_2023_b1_origins m n := hupper.1 hx
      have hi : i < m - 1 := (putnam_2023_b1_mem_origins.mp hx_origin).1
      have hj : j < n - 1 := (putnam_2023_b1_mem_origins.mp hx_origin).2
      let rest : Finset (ℕ × ℕ) := moves.erase (i, j)
      have hrest_upper : putnam_2023_b1_upper m n rest := by
        constructor
        · intro p hp
          exact hupper.1 (Finset.mem_of_mem_erase hp)
        · intro a b ha hb hrow hcol
          have ha_moves : a ∈ moves := Finset.mem_of_mem_erase ha
          have hb_moves : b ∈ moves :=
            putnam_2023_b1_upper_ge hupper ha_moves hb hrow hcol
          rw [Finset.mem_erase] at ha ⊢
          refine ⟨?_, hb_moves⟩
          intro hb_eq
          subst b
          have hle : a ≤ (i, j) := by
            exact ⟨hrow, hcol⟩
          have hge := hmin ha_moves hle
          have hEq : a = (i, j) := le_antisymm hle hge
          exact ha.1 hEq
      have hnot : (i, j) ∉ rest := by simp [rest]
      have heast : i + 1 < m - 1 → (i + 1, j) ∈ rest := by
        intro hi1
        have hmem : (i + 1, j) ∈ moves :=
          putnam_2023_b1_upper_ge hupper hx
            (by rw [putnam_2023_b1_mem_origins]; exact ⟨hi1, hj⟩) (by omega) (by omega)
        rw [Finset.mem_erase]
        exact ⟨by intro h; injection h with hrow hcol; omega, hmem⟩
      have hsouth : j + 1 < n - 1 → (i, j + 1) ∈ rest := by
        intro hj1
        have hmem : (i, j + 1) ∈ moves :=
          putnam_2023_b1_upper_ge hupper hx
            (by rw [putnam_2023_b1_mem_origins]; exact ⟨hi, hj1⟩) (by omega) (by omega)
        rw [Finset.mem_erase]
        exact ⟨by intro h; injection h with hrow hcol; omega, hmem⟩
      have hrest_card_lt_k : rest.card < k := by
        rw [← hcard]
        exact Finset.card_erase_lt_of_mem hx
      have hrec := ih rest.card hrest_card_lt_k rest rfl hrest_upper
      rcases hrec with ⟨seq, hseq, hlast⟩
      have hmove : putnam_2023_b1_move m n seq.getLast!
          (putnam_2023_b1_configOf m n (insert (i, j) rest)) := by
        have hmove' :=
          putnam_2023_b1_configOf_insert_move hrest_upper hi hj hnot heast hsouth
        rwa [hlast] at hmove'
      refine ⟨seq ++ [putnam_2023_b1_configOf m n (insert (i, j) rest)],
        putnam_2023_b1_seq_snoc hseq hmove, ?_⟩
      rw [putnam_2023_b1_getLast!_concat]
      congr 1
      exact (Finset.insert_erase hx).symm
  exact hP moves rfl hupper

private lemma putnam_2023_b1_move_from_configOf {m n : ℕ}
    {moves : Finset (ℕ × ℕ)} {coins2 : ℕ → ℕ → Bool}
    (hupper : putnam_2023_b1_upper m n moves)
    (hmove : putnam_2023_b1_move m n (putnam_2023_b1_configOf m n moves) coins2) :
    ∃ moves' : Finset (ℕ × ℕ),
      putnam_2023_b1_upper m n moves' ∧
        coins2 = putnam_2023_b1_configOf m n moves' := by
  rcases hmove with
    ⟨i, j, hi, hj, _hcoin, heast_empty, hsouth_empty, hse_empty,
      h2origin, h2east, h2south, h2se, hsame⟩
  have heast_false :
      putnam_2023_b1_configOf m n moves (i + 1) j = false := by
    simpa using heast_empty
  have hsouth_false :
      putnam_2023_b1_configOf m n moves i (j + 1) = false := by
    simpa using hsouth_empty
  have hse_false :
      putnam_2023_b1_configOf m n moves (i + 1) (j + 1) = false := by
    simpa using hse_empty
  have hnot : (i, j) ∉ moves := by
    intro hmem
    have htrue :
        putnam_2023_b1_configOf m n moves (i + 1) (j + 1) = true :=
      putnam_2023_b1_configOf_true_iff.mpr
        (Or.inr ⟨by omega, by omega, by simpa using hmem⟩)
    rw [hse_false] at htrue
    contradiction
  have heast : i + 1 < m - 1 → (i + 1, j) ∈ moves := by
    intro hi1
    by_contra hmem
    have htrue :
        putnam_2023_b1_configOf m n moves (i + 1) j = true :=
      putnam_2023_b1_configOf_true_iff.mpr (Or.inl ⟨hi1, hj, hmem⟩)
    rw [heast_false] at htrue
    contradiction
  have hsouth : j + 1 < n - 1 → (i, j + 1) ∈ moves := by
    intro hj1
    by_contra hmem
    have htrue :
        putnam_2023_b1_configOf m n moves i (j + 1) = true :=
      putnam_2023_b1_configOf_true_iff.mpr (Or.inl ⟨hi, hj1, hmem⟩)
    rw [hsouth_false] at htrue
    contradiction
  refine ⟨insert (i, j) moves,
    putnam_2023_b1_insert_upper hupper hi hj heast hsouth, ?_⟩
  funext r s
  have h2origin_false : coins2 i j = false := by simpa using h2origin
  have h2east_false : coins2 (i + 1) j = false := by simpa using h2east
  have h2south_false : coins2 i (j + 1) = false := by simpa using h2south
  have hnew_origin :=
    putnam_2023_b1_configOf_origin_false_after_insert hupper hi hj hnot
  have hnew_east :
      putnam_2023_b1_configOf m n (insert (i, j) moves) (i + 1) j = false := by
    rw [putnam_2023_b1_configOf_insert_eq_of_ne]
    · exact heast_false
    · intro h
      injection h with hrow hcol
      omega
    · intro h
      injection h with hrow hcol
      omega
  have hnew_south :
      putnam_2023_b1_configOf m n (insert (i, j) moves) i (j + 1) = false := by
    rw [putnam_2023_b1_configOf_insert_eq_of_ne]
    · exact hsouth_false
    · intro h
      injection h with hrow hcol
      omega
    · intro h
      injection h with hrow hcol
      omega
  by_cases h_origin : (r, s) = (i, j)
  · injection h_origin with hr hs
    subst r
    subst s
    rw [h2origin_false, hnew_origin]
  by_cases h_east : (r, s) = (i + 1, j)
  · injection h_east with hr hs
    subst r
    subst s
    rw [h2east_false, hnew_east]
  by_cases h_south : (r, s) = (i, j + 1)
  · injection h_south with hr hs
    subst r
    subst s
    rw [h2south_false, hnew_south]
  by_cases h_se : (r, s) = (i + 1, j + 1)
  · injection h_se with hr hs
    subst r
    subst s
    rw [h2se, putnam_2023_b1_configOf_southeast_true_after_insert]
  · have hsame_eq := hsame r s ⟨h_origin, h_east, h_south, h_se⟩
    rw [← hsame_eq]
    exact (putnam_2023_b1_configOf_insert_eq_of_ne
      (m := m) (n := n) (moves := moves) (i := i) (j := j)
      (r := r) (s := s) h_origin h_se).symm

private lemma putnam_2023_b1_seq_get_upper {m n : ℕ} (hm : 1 < m) (hn : 1 < n)
    {seq : List (ℕ → ℕ → Bool)}
    (hseq : putnam_2023_b1_seq m n seq) :
    ∀ k < seq.length, ∃ moves : Finset (ℕ × ℕ),
      putnam_2023_b1_upper m n moves ∧
        seq[k]! = putnam_2023_b1_configOf m n moves := by
  rcases hseq with ⟨hlen, hfirst, hmoves⟩
  intro k
  induction k with
  | zero =>
      intro hk
      refine ⟨∅, putnam_2023_b1_empty_upper m n, ?_⟩
      rw [hfirst, putnam_2023_b1_configOf_empty_eq_init hm hn]
  | succ k ih =>
      intro hk
      have hkprev : k < seq.length := by omega
      rcases ih hkprev with ⟨moves, hupper, hcfg⟩
      have hmove : putnam_2023_b1_move m n seq[k]! seq[k + 1]! :=
        hmoves k (by omega)
      have hmove_cfg :
          putnam_2023_b1_move m n (putnam_2023_b1_configOf m n moves) seq[k + 1]! := by
        rwa [hcfg] at hmove
      rcases putnam_2023_b1_move_from_configOf hupper hmove_cfg with
        ⟨moves', hupper', hcfg'⟩
      exact ⟨moves', hupper', hcfg'⟩

private lemma putnam_2023_b1_reachable_subset_upper_configs {m n : ℕ}
    (hm : 1 < m) (hn : 1 < n) :
    putnam_2023_b1_reachable m n ⊆ putnam_2023_b1_upper_configs m n := by
  intro config hconfig
  rcases hconfig with ⟨seq, hseq, rfl⟩
  rcases hseq with ⟨hlen, hfirst, hmoves⟩
  have hpos : 0 < seq.length := by omega
  have hseq' : putnam_2023_b1_seq m n seq := ⟨hlen, hfirst, hmoves⟩
  rcases putnam_2023_b1_seq_get_upper hm hn hseq' (seq.length - 1) (by omega) with
    ⟨moves, hupper, hcfg⟩
  refine ⟨moves, hupper, ?_⟩
  rw [putnam_2023_b1_getLast!_eq_getElem! seq hpos, hcfg]

private lemma putnam_2023_b1_upper_configs_subset_reachable {m n : ℕ}
    (hm : 1 < m) (hn : 1 < n) :
    putnam_2023_b1_upper_configs m n ⊆ putnam_2023_b1_reachable m n := by
  intro config hconfig
  rcases hconfig with ⟨moves, hupper, rfl⟩
  exact putnam_2023_b1_upper_config_reachable hm hn hupper

private lemma putnam_2023_b1_reachable_eq_upper_configs {m n : ℕ}
    (hm : 1 < m) (hn : 1 < n) :
    putnam_2023_b1_reachable m n = putnam_2023_b1_upper_configs m n :=
  Set.Subset.antisymm
    (putnam_2023_b1_reachable_subset_upper_configs hm hn)
    (putnam_2023_b1_upper_configs_subset_reachable hm hn)

private lemma putnam_2023_b1_bounded_finite (m n : ℕ) :
    {coins : ℕ → ℕ → Bool | putnam_2023_b1_bounded m n coins}.Finite := by
  classical
  let board : Finset (ℕ → ℕ → Bool) :=
    Finset.univ.image (putnam_2023_b1_extend m n)
  refine (Finset.finite_toSet (s := board)).subset ?_
  intro coins hbounded
  rw [Finset.mem_coe, Finset.mem_image]
  refine ⟨(fun i : Fin m => fun j : Fin n => coins i j), by simp, ?_⟩
  funext i j
  unfold putnam_2023_b1_extend
  by_cases hi : i < m
  · by_cases hj : j < n
    · simp [hi, hj]
    · have hb := hbounded i j (Or.inr (le_of_not_gt hj))
      simp [hi, hj, hb]
  · have hb := hbounded i j (Or.inl (le_of_not_gt hi))
    simp [hi, hb]

private lemma putnam_2023_b1_reachable_finite {m n : ℕ} (hm : 1 < m) (hn : 1 < n) :
    (putnam_2023_b1_reachable m n).Finite := by
  refine (putnam_2023_b1_bounded_finite m n).subset ?_
  intro config hconfig
  rcases hconfig with ⟨seq, hseq, rfl⟩
  exact putnam_2023_b1_seq_last_bounded hm hn hseq
/--
Consider an $m$-by-$n$ grid of unit squares, indexed by $(i,j)$ with $1 \leq i \leq m$ and $1 \leq j \leq n$. There are $(m-1)(n-1)$ coins, which are initially placed in the squares $(i,j)$ with $1 \leq i \leq m-1$ and $1 \leq j \leq n-1$. If a coin occupies the square $(i,j)$ with $i \leq m-1$ and $j \leq n-1$ and the squares $(i+1,j)$, $(i,j+1)$, and $(i+1,j+1)$ are unoccupied, then a legal move is to slide the coin from $(i,j)$ to $(i+1,j+1)$. How many distinct configurations of coins can be reached starting from the initial configuration by a (possibly empty) sequence of legal moves?
-/
theorem putnam_2023_b1
(m n : ℕ)
(initcoins : ℕ → ℕ → Bool)
(hinitcoins : initcoins = (fun i j : ℕ => (i ≤ m - 2 ∧ j ≤ n - 2 : Bool)))
(IsLegalMove : (ℕ → ℕ → Bool) → (ℕ → ℕ → Bool) → Prop)
(IsLegalMove_def : ∀ coins1 coins2,
  IsLegalMove coins1 coins2 ↔
    ∃ i j, i < m - 1 ∧ j < n - 1 ∧
      coins1 i j ∧ !coins1 (i + 1) j ∧ !coins1 i (j + 1) ∧ !coins1 (i + 1) (j + 1) ∧
      !coins2 i j ∧ !coins2 (i + 1) j ∧ !coins2 i (j + 1) ∧ coins2 (i + 1) (j + 1) ∧
      (∀ i' j', ((i', j') ≠ (i, j) ∧ (i', j') ≠ (i + 1, j) ∧ (i', j') ≠ (i, j + 1) ∧ (i', j') ≠ (i + 1, j + 1))
        → coins1 i' j' = coins2 i' j'))
(IsLegalSeq : List (ℕ → ℕ → Bool) → Prop)
(IsLegalSeq_def : ∀ seq, IsLegalSeq seq ↔ seq.length ≥ 1 ∧ seq[0]! = initcoins ∧ (∀ i < seq.length - 1, IsLegalMove seq[i]! seq[i + 1]!))
(mnpos : 1 < m ∧ 1 < n)
: {config : ℕ → ℕ → Bool | ∃ seq : List (ℕ → ℕ → Bool), IsLegalSeq seq ∧ config = seq.getLast!}.encard = putnam_2023_b1_solution m n :=
by
  classical
  have hseq_iff : ∀ seq, IsLegalSeq seq ↔ putnam_2023_b1_seq m n seq := by
    intro seq
    rw [IsLegalSeq_def]
    unfold putnam_2023_b1_seq putnam_2023_b1_init putnam_2023_b1_move
    constructor
    · intro h
      rcases h with ⟨hlen, hfirst, hmoves⟩
      refine ⟨hlen, ?_, ?_⟩
      · simpa [hinitcoins] using hfirst
      · intro i hi
        exact (IsLegalMove_def seq[i]! seq[i + 1]!).mp (hmoves i hi)
    · intro h
      rcases h with ⟨hlen, hfirst, hmoves⟩
      refine ⟨hlen, ?_, ?_⟩
      · simpa [hinitcoins] using hfirst
      · intro i hi
        exact (IsLegalMove_def seq[i]! seq[i + 1]!).mpr (hmoves i hi)
  have hset :
      {config : ℕ → ℕ → Bool |
        ∃ seq : List (ℕ → ℕ → Bool), IsLegalSeq seq ∧ config = seq.getLast!} =
        putnam_2023_b1_reachable m n := by
    ext config
    simp [putnam_2023_b1_reachable, hseq_iff]
  rw [hset, putnam_2023_b1_solution]
  have hreachable_upper :
      putnam_2023_b1_reachable m n = putnam_2023_b1_upper_configs m n :=
    putnam_2023_b1_reachable_eq_upper_configs mnpos.1 mnpos.2
  have hfinite_reachable := putnam_2023_b1_reachable_finite mnpos.1 mnpos.2
  rw [hreachable_upper]
  have hfinite_upper : (putnam_2023_b1_upper_configs m n).Finite := by
    simpa [hreachable_upper] using hfinite_reachable
  rw [Set.Finite.encard_eq_coe_toFinset_card hfinite_upper]
  rw [← Set.ncard_eq_toFinset_card (putnam_2023_b1_upper_configs m n) hfinite_upper]
  rw [putnam_2023_b1_upper_configs_ncard_eq_choose mnpos.1 mnpos.2]
