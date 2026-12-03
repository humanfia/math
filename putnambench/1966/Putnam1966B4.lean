import Mathlib

open Topology Filter

private theorem putnam_1966_b4_general
    (m : ℕ) :
    ∀ n (S : Finset ℕ),
      (∀ i ∈ S, i > 0) →
      m * n + 1 ≤ S.card →
      ∃ T ⊆ S,
        (T.card = m + 1 ∧ ∀ j ∈ T, ∀ i ∈ T, i ≠ j → ¬(j ∣ i)) ∨
          (T.card = n + 1 ∧ ∀ i ∈ T, ∀ j ∈ T, j < i → j ∣ i) := by
  intro n
  induction n with
  | zero =>
      intro S hpos hcard
      have hcardpos : 0 < S.card := by omega
      obtain ⟨x, hxS⟩ := Finset.card_pos.mp hcardpos
      refine ⟨{x}, by simpa using hxS, Or.inr ?_⟩
      constructor
      · simp
      · intro i hi j hj hji
        simp only [Finset.mem_singleton] at hi hj
        subst i
        subst j
        exact (Nat.lt_irrefl x hji).elim
  | succ n ih =>
      intro S hpos hcard
      classical
      let M : Finset ℕ := S.filter fun x => ∀ y ∈ S, x ∣ y → y = x
      have hMsubset : M ⊆ S := by
        intro x hx
        exact (Finset.mem_filter.mp hx).1
      have exists_maximal_above : ∀ {x}, x ∈ S → ∃ z ∈ M, x ∣ z := by
        intro x hxS
        let U : Finset ℕ := S.filter fun y => x ∣ y
        have hUne : U.Nonempty := by
          refine ⟨x, ?_⟩
          simp [U, hxS]
        let z := U.max' hUne
        have hzU : z ∈ U := Finset.max'_mem U hUne
        have hzS : z ∈ S := (Finset.mem_filter.mp hzU).1
        have hxz : x ∣ z := (Finset.mem_filter.mp hzU).2
        have hzM : z ∈ M := by
          simp [M, hzS]
          intro y hyS hzy
          have hyU : y ∈ U := by
            simp [U, hyS, Nat.dvd_trans hxz hzy]
          have hy_le_z : y ≤ z := U.le_max' y hyU
          have hz_le_y : z ≤ y := Nat.le_of_dvd (hpos y hyS) hzy
          exact le_antisymm hy_le_z hz_le_y
        exact ⟨z, hzM, hxz⟩
      by_cases hbig : m + 1 ≤ M.card
      · obtain ⟨T, hTM, hTcard⟩ := Finset.exists_subset_card_eq hbig
        refine ⟨T, hTM.trans hMsubset, Or.inl ⟨hTcard, ?_⟩⟩
        intro j hjT i hiT hne hji
        have hjM : j ∈ M := hTM hjT
        have hiS : i ∈ S := hMsubset (hTM hiT)
        have hij : i = j := (Finset.mem_filter.mp hjM).2 i hiS hji
        exact hne hij
      · have hMle : M.card ≤ m := by omega
        let R : Finset ℕ := S \ M
        have hRsubset : R ⊆ S := by
          intro x hx
          exact (Finset.mem_sdiff.mp hx).1
        have hRpos : ∀ i ∈ R, i > 0 := by
          intro i hiR
          exact hpos i (hRsubset hiR)
        have hRcard_add : R.card + M.card = S.card := by
          simpa [R] using Finset.card_sdiff_add_card_eq_card hMsubset
        have hRcard : m * n + 1 ≤ R.card := by
          have hcard' : m * n + 1 + m ≤ S.card := by
            simpa [Nat.mul_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hcard
          omega
        obtain ⟨T, hTR, hTcases⟩ := ih R hRpos hRcard
        rcases hTcases with hanti | hchain
        · exact ⟨T, hTR.trans hRsubset, Or.inl hanti⟩
        · rcases hchain with ⟨hTcard, hTchain⟩
          have hTnonempty : T.Nonempty := Finset.card_pos.mp (by omega)
          let x := T.max' hTnonempty
          have hxT : x ∈ T := Finset.max'_mem T hTnonempty
          have hxR : x ∈ R := hTR hxT
          have hxS : x ∈ S := hRsubset hxR
          obtain ⟨z, hzM, hxz⟩ := exists_maximal_above hxS
          have hzS : z ∈ S := hMsubset hzM
          have hznotT : z ∉ T := by
            intro hzT
            have hzR : z ∈ R := hTR hzT
            exact (Finset.mem_sdiff.mp hzR).2 hzM
          have hle_x : ∀ y ∈ T, y ≤ x := by
            intro y hyT
            exact T.le_max' y hyT
          have hdvd_x : ∀ y ∈ T, y ∣ x := by
            intro y hyT
            rcases lt_or_eq_of_le (hle_x y hyT) with hylt | hyeq
            · exact hTchain x hxT y hyT hylt
            · subst y
              exact dvd_rfl
          refine ⟨insert z T, ?_, Or.inr ?_⟩
          · intro y hy
            rw [Finset.mem_insert] at hy
            rcases hy with rfl | hyT
            · exact hzS
            · exact hRsubset (hTR hyT)
          · constructor
            · rw [Finset.card_insert_of_notMem hznotT, hTcard]
            · intro i hi j hj hji
              rw [Finset.mem_insert] at hi hj
              rcases hi with hiz | hiT
              · subst i
                rcases hj with hjz | hjT
                · subst j
                  exact (Nat.lt_irrefl z hji).elim
                · exact Nat.dvd_trans (hdvd_x j hjT) hxz
              · rcases hj with hjz | hjT
                · subst j
                  have hi_le_x : i ≤ x := hle_x i hiT
                  have hx_le_z : x ≤ z := Nat.le_of_dvd (hpos z hzS) hxz
                  omega
                · exact hTchain i hiT j hjT hji

/--
Let $a_1, a_2, ...$ be an increasing sequence of $mn + 1$ positive integers. Prove that there exists either a subset of $m + 1$ $a_i$ such that no element of the subset divides any other, or a subset of $n + 1$ $a_i$ such that each element of the subset (except the greatest) divides the next greatest element.
-/
theorem putnam_1966_b4
(m n : ℕ)
(S : Finset ℕ)
(hS : (∀ i ∈ S, i > 0) ∧ S.card = m * n + 1)
: ∃ T ⊆ S, (T.card = m + 1 ∧ ∀ j ∈ T, ∀ i ∈ T, i ≠ j → ¬(j ∣ i)) ∨ (T.card = n + 1 ∧ ∀ i ∈ T, ∀ j ∈ T, j < i → j ∣ i) :=
putnam_1966_b4_general m n S hS.1 (by omega)
