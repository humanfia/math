import Mathlib

open Filter Topology

abbrev putnam_1994_b1_solution : Set ℤ :=
  {n : ℤ | (315 ≤ n ∧ n ≤ 325) ∨ (332 ≤ n ∧ n ≤ 350)}
-- {n : ℤ | (315 ≤ n ∧ n ≤ 325) ∨ (332 ≤ n ∧ n ≤ 350)}

private lemma putnam_1994_b1_abs_le_iff (n : ℤ) (m : ℕ) :
    |n - (m : ℤ) ^ 2| ≤ 250 ↔
      (m : ℤ) ^ 2 - 250 ≤ n ∧ n ≤ (m : ℤ) ^ 2 + 250 := by
  constructor
  · intro h
    have h1 := abs_le.mp h
    constructor <;> omega
  · intro h
    exact abs_le.mpr (by constructor <;> omega)

private lemma putnam_1994_b1_nat_sq_le_of_le {m c : ℕ} (h : m ≤ c) :
    (m : ℤ) ^ 2 ≤ (c : ℤ) ^ 2 := by
  exact_mod_cast (pow_le_pow_left₀ (Nat.zero_le m) h 2)

private lemma putnam_1994_b1_nat_sq_ge_of_ge {m c : ℕ} (h : c ≤ m) :
    (c : ℤ) ^ 2 ≤ (m : ℤ) ^ 2 :=
  putnam_1994_b1_nat_sq_le_of_le h

private lemma putnam_1994_b1_squares_315_325 (n : ℤ) (hn : 315 ≤ n ∧ n ≤ 325) :
    {m : ℕ | |n - (m : ℤ) ^ 2| ≤ 250} = {m : ℕ | 9 ≤ m ∧ m ≤ 23} := by
  ext m
  simp only [Set.mem_setOf_eq]
  rw [putnam_1994_b1_abs_le_iff]
  constructor
  · intro h
    constructor
    · by_contra hm
      have hm8 : m ≤ 8 := by omega
      have hm2 := putnam_1994_b1_nat_sq_le_of_le (m := m) (c := 8) hm8
      norm_num at hm2
      have : n ≤ 314 := by nlinarith
      omega
    · by_contra hm
      have hm24 : 24 ≤ m := by omega
      have hm2 := putnam_1994_b1_nat_sq_ge_of_ge (m := m) (c := 24) hm24
      norm_num at hm2
      have : 326 ≤ n := by nlinarith
      omega
  · intro hm
    constructor
    · have hm2le : (m : ℤ) ^ 2 ≤ 529 := by
        have hm2 := putnam_1994_b1_nat_sq_le_of_le (m := m) (c := 23) hm.2
        norm_num at hm2 ⊢
        exact hm2
      nlinarith
    · have hm2ge : 81 ≤ (m : ℤ) ^ 2 := by
        have hm2 := putnam_1994_b1_nat_sq_ge_of_ge (m := m) (c := 9) hm.1
        norm_num at hm2 ⊢
        exact hm2
      nlinarith

private lemma putnam_1994_b1_squares_332_350 (n : ℤ) (hn : 332 ≤ n ∧ n ≤ 350) :
    {m : ℕ | |n - (m : ℤ) ^ 2| ≤ 250} = {m : ℕ | 10 ≤ m ∧ m ≤ 24} := by
  ext m
  simp only [Set.mem_setOf_eq]
  rw [putnam_1994_b1_abs_le_iff]
  constructor
  · intro h
    constructor
    · by_contra hm
      have hm9 : m ≤ 9 := by omega
      have hm2 := putnam_1994_b1_nat_sq_le_of_le (m := m) (c := 9) hm9
      norm_num at hm2
      have : n ≤ 331 := by nlinarith
      omega
    · by_contra hm
      have hm25 : 25 ≤ m := by omega
      have hm2 := putnam_1994_b1_nat_sq_ge_of_ge (m := m) (c := 25) hm25
      norm_num at hm2
      have : 375 ≤ n := by nlinarith
      omega
  · intro hm
    constructor
    · have hm2le : (m : ℤ) ^ 2 ≤ 576 := by
        have hm2 := putnam_1994_b1_nat_sq_le_of_le (m := m) (c := 24) hm.2
        norm_num at hm2 ⊢
        exact hm2
      nlinarith
    · have hm2ge : 100 ≤ (m : ℤ) ^ 2 := by
        have hm2 := putnam_1994_b1_nat_sq_ge_of_ge (m := m) (c := 10) hm.1
        norm_num at hm2 ⊢
        exact hm2
      nlinarith

private lemma putnam_1994_b1_card_315_325 (n : ℤ) (hn : 315 ≤ n ∧ n ≤ 325) :
    {m : ℕ | |n - (m : ℤ) ^ 2| ≤ 250}.encard = 15 := by
  rw [putnam_1994_b1_squares_315_325 n hn]
  change (Set.Icc (9 : ℕ) 23).encard = 15
  rw [Set.encard_eq_coe_toFinset_card]
  simp

private lemma putnam_1994_b1_card_332_350 (n : ℤ) (hn : 332 ≤ n ∧ n ≤ 350) :
    {m : ℕ | |n - (m : ℤ) ^ 2| ≤ 250}.encard = 15 := by
  rw [putnam_1994_b1_squares_332_350 n hn]
  change (Set.Icc (10 : ℕ) 24).encard = 15
  rw [Set.encard_eq_coe_toFinset_card]
  simp

private lemma putnam_1994_b1_Icc_subset_squares
    (n : ℤ) (a b : ℕ)
    (hlo : (b : ℤ) ^ 2 - 250 ≤ n)
    (hhi : n ≤ (a : ℤ) ^ 2 + 250) :
    (Finset.Icc a b : Set ℕ) ⊆ {m : ℕ | |n - (m : ℤ) ^ 2| ≤ 250} := by
  intro m hm
  change |n - (m : ℤ) ^ 2| ≤ 250
  rw [putnam_1994_b1_abs_le_iff]
  have hma : a ≤ m := (Finset.mem_Icc.mp hm).1
  have hmb : m ≤ b := (Finset.mem_Icc.mp hm).2
  constructor
  · have hm2le := putnam_1994_b1_nat_sq_le_of_le (m := m) (c := b) hmb
    nlinarith
  · have ha2le := putnam_1994_b1_nat_sq_ge_of_ge (m := m) (c := a) hma
    nlinarith

private lemma putnam_1994_b1_not_card_15_of_encard_ge_16 {S : Set ℕ}
    (hge : (16 : ℕ∞) ≤ S.encard) : S.encard ≠ 15 := by
  intro h
  have : (16 : ℕ∞) ≤ 15 := by simpa [h] using hge
  norm_num at this

private lemma putnam_1994_b1_card_ne_15_of_Icc_16
    (n : ℤ) (a b : ℕ)
    (hcard : (Finset.Icc a b).card = 16)
    (hlo : (b : ℤ) ^ 2 - 250 ≤ n)
    (hhi : n ≤ (a : ℤ) ^ 2 + 250) :
    {m : ℕ | |n - (m : ℤ) ^ 2| ≤ 250}.encard ≠ 15 := by
  have hsub := putnam_1994_b1_Icc_subset_squares n a b hlo hhi
  have hle := Set.encard_mono hsub
  have hIcc_encard : (Set.Icc a b : Set ℕ).encard = 16 := by
    rw [Set.encard_eq_coe_toFinset_card]
    simp [hcard]
  have hge : (16 : ℕ∞) ≤ {m : ℕ | |n - (m : ℤ) ^ 2| ≤ 250}.encard := by
    simpa [hIcc_encard] using hle
  exact putnam_1994_b1_not_card_15_of_encard_ge_16 hge

private lemma putnam_1994_b1_card_ne_15_of_gt_350 (n : ℤ) (hn : 350 < n) :
    {m : ℕ | |n - (m : ℤ) ^ 2| ≤ 250}.encard ≠ 15 := by
  intro hcard
  let S : Set ℕ := {m : ℕ | |n - (m : ℤ) ^ 2| ≤ 250}
  have hSfin : S.Finite := by
    exact Set.finite_of_encard_eq_coe (k := 15) (by simpa [S] using hcard)
  have hcard_finset : hSfin.toFinset.card = 15 := by
    have henc := hSfin.encard_eq_coe_toFinset_card
    rw [hcard] at henc
    exact_mod_cast henc.symm
  have hSne : hSfin.toFinset.Nonempty := by
    exact Finset.card_pos.mp (by omega)
  let k : ℕ := hSfin.toFinset.min' hSne
  have hk_mem_fin : k ∈ hSfin.toFinset := Finset.min'_mem _ _
  have hkS : k ∈ S := (Set.Finite.mem_toFinset hSfin).1 hk_mem_fin
  have hk_ge_11 : 11 ≤ k := by
    by_contra hk
    have hk10 : k ≤ 10 := by omega
    have hk2 := putnam_1994_b1_nat_sq_le_of_le (m := k) (c := 10) hk10
    have hkabs := (putnam_1994_b1_abs_le_iff n k).1 hkS
    norm_num at hk2
    have : n ≤ 350 := by nlinarith
    omega
  have hupper : ∀ m ∈ S, m ≤ k + 13 := by
    intro m hmS
    by_contra hmle
    have hm_ge : k + 14 ≤ m := by omega
    have hmk14z : (k : ℤ) + 14 ≤ (m : ℤ) := by exact_mod_cast hm_ge
    have hnonneg : 0 ≤ (m : ℤ) + ((k : ℤ) + 14) := by omega
    have hsquares_ge : ((k : ℤ) + 14) ^ 2 ≤ (m : ℤ) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hmk14z) hnonneg]
    have hgap : (k : ℤ) ^ 2 + 500 < ((k : ℤ) + 14) ^ 2 := by
      have hk11z : (11 : ℤ) ≤ k := by exact_mod_cast hk_ge_11
      nlinarith
    have hkabs := (putnam_1994_b1_abs_le_iff n k).1 hkS
    have hmabs := (putnam_1994_b1_abs_le_iff n m).1 hmS
    have hm2_le : (m : ℤ) ^ 2 ≤ (k : ℤ) ^ 2 + 500 := by nlinarith
    nlinarith
  have hsubset : hSfin.toFinset ⊆ Finset.Icc k (k + 13) := by
    intro m hm
    have hmS : m ∈ S := (Set.Finite.mem_toFinset hSfin).1 hm
    exact Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ hm, hupper m hmS⟩
  have hcard_le : hSfin.toFinset.card ≤ (Finset.Icc k (k + 13)).card :=
    Finset.card_le_card hsubset
  have hIcc_card : (Finset.Icc k (k + 13)).card = 14 := by
    rw [Nat.card_Icc]
    omega
  omega

/--
Find all positive integers $n$ that are within $250$ of exactly $15$ perfect squares.
-/
theorem putnam_1994_b1
    (n : ℤ) :
    n ∈ putnam_1994_b1_solution ↔
    (0 < n ∧ {m : ℕ | |n - m ^ 2| ≤ 250}.encard = 15) := by
  constructor
  · intro hnsol
    rcases hnsol with hn | hn
    · exact ⟨by omega, by simpa using putnam_1994_b1_card_315_325 n hn⟩
    · exact ⟨by omega, by simpa using putnam_1994_b1_card_332_350 n hn⟩
  · rintro ⟨hnpos, hcard⟩
    by_cases hn325 : n ≤ 325
    · by_cases hn315 : 315 ≤ n
      · left
        exact ⟨hn315, hn325⟩
      · have hn314 : n ≤ 314 := by omega
        by_cases hn250 : n ≤ 250
        · have hne := putnam_1994_b1_card_ne_15_of_Icc_16 n 0 15 (by norm_num)
            (by norm_num; omega) (by norm_num; omega)
          exact (hne (by simpa using hcard)).elim
        · by_cases hn299 : n ≤ 299
          · have hne := putnam_1994_b1_card_ne_15_of_Icc_16 n 7 22 (by norm_num)
              (by norm_num; omega) (by norm_num; omega)
            exact (hne (by simpa using hcard)).elim
          · have hne := putnam_1994_b1_card_ne_15_of_Icc_16 n 8 23 (by norm_num)
              (by norm_num; omega) (by norm_num; omega)
            exact (hne (by simpa using hcard)).elim
    · by_cases hn331 : n ≤ 331
      · have hne := putnam_1994_b1_card_ne_15_of_Icc_16 n 9 24 (by norm_num)
          (by norm_num; omega) (by norm_num; omega)
        exact (hne (by simpa using hcard)).elim
      · by_cases hn350 : n ≤ 350
        · right
          exact ⟨by omega, hn350⟩
        · have hne := putnam_1994_b1_card_ne_15_of_gt_350 n (by omega)
          exact (hne (by simpa using hcard)).elim
