import Mathlib

open Set

set_option maxHeartbeats 1000000

-- 11
/--
Call a set of positive integers 'conspiratorial' if no three of them are pairwise relatively prime. What is the largest number of elements in any conspiratorial subset of the integers 1 through 16?
-/
theorem putnam_1974_a1
    (conspiratorial : Set ℤ → Prop)
    (hconspiratorial : ∀ S, conspiratorial S ↔ ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, (a > 0 ∧ b > 0 ∧ c > 0) ∧ ((a ≠ b ∧ b ≠ c ∧ a ≠ c) → (Int.gcd a b > 1 ∨ Int.gcd b c > 1 ∨ Int.gcd a c > 1))) :
    IsGreatest {k | ∃ S, S ⊆ Icc 1 16 ∧ conspiratorial S ∧ S.encard = k} ((11) : ℕ ) := by
  classical
  let A : Set ℤ := (({2, 3, 4, 6, 8, 9, 10, 12, 14, 15, 16} : Finset ℤ) : Set ℤ)
  have A_subset : A ⊆ Icc (1 : ℤ) 16 := by
    intro n hn
    have hnF : n ∈ ({2, 3, 4, 6, 8, 9, 10, 12, 14, 15, 16} : Finset ℤ) := by
      simpa [A] using hn
    fin_cases hnF <;> norm_num
  have A_pos {n : ℤ} (hn : n ∈ A) : n > 0 := by
    have hn' := A_subset hn
    exact hn'.1
  have A_dvd {n : ℤ} (hn : n ∈ A) : (2 : ℤ) ∣ n ∨ (3 : ℤ) ∣ n := by
    have hnF : n ∈ ({2, 3, 4, 6, 8, 9, 10, 12, 14, 15, 16} : Finset ℤ) := by
      simpa [A] using hn
    fin_cases hnF <;> norm_num
  have A_card : ({2, 3, 4, 6, 8, 9, 10, 12, 14, 15, 16} : Finset ℤ).card = 11 := by
    decide
  have gcd_gt_one_of_two {m n : ℤ} (hm : (2 : ℤ) ∣ m) (hn : (2 : ℤ) ∣ n)
      (hmpos : m > 0) : Int.gcd m n > 1 := by
    have hdivz : (2 : ℤ) ∣ (Int.gcd m n : ℤ) := Int.dvd_coe_gcd hm hn
    have hdivn : (2 : ℕ) ∣ Int.gcd m n := Int.natCast_dvd_natCast.mp hdivz
    have hpos : 0 < Int.gcd m n := Int.gcd_pos_of_ne_zero_left n (by omega)
    have hle : 2 ≤ Int.gcd m n := Nat.le_of_dvd hpos hdivn
    omega
  have gcd_gt_one_of_three {m n : ℤ} (hm : (3 : ℤ) ∣ m) (hn : (3 : ℤ) ∣ n)
      (hmpos : m > 0) : Int.gcd m n > 1 := by
    have hdivz : (3 : ℤ) ∣ (Int.gcd m n : ℤ) := Int.dvd_coe_gcd hm hn
    have hdivn : (3 : ℕ) ∣ Int.gcd m n := Int.natCast_dvd_natCast.mp hdivz
    have hpos : 0 < Int.gcd m n := Int.gcd_pos_of_ne_zero_left n (by omega)
    have hle : 3 ≤ Int.gcd m n := Nat.le_of_dvd hpos hdivn
    omega
  constructor
  · refine ⟨A, A_subset, ?_, ?_⟩
    · rw [hconspiratorial A]
      intro a ha b hb c hc
      refine ⟨⟨A_pos ha, A_pos hb, A_pos hc⟩, ?_⟩
      intro _hdistinct
      rcases A_dvd ha with ha2 | ha3 <;>
        rcases A_dvd hb with hb2 | hb3 <;>
        rcases A_dvd hc with hc2 | hc3
      · exact Or.inl (gcd_gt_one_of_two ha2 hb2 (A_pos ha))
      · exact Or.inl (gcd_gt_one_of_two ha2 hb2 (A_pos ha))
      · exact Or.inr (Or.inr (gcd_gt_one_of_two ha2 hc2 (A_pos ha)))
      · exact Or.inr (Or.inl (gcd_gt_one_of_three hb3 hc3 (A_pos hb)))
      · exact Or.inr (Or.inl (gcd_gt_one_of_two hb2 hc2 (A_pos hb)))
      · exact Or.inr (Or.inr (gcd_gt_one_of_three ha3 hc3 (A_pos ha)))
      · exact Or.inl (gcd_gt_one_of_three ha3 hb3 (A_pos ha))
      · exact Or.inl (gcd_gt_one_of_three ha3 hb3 (A_pos ha))
    · dsimp [A]
      rw [Set.encard_coe_eq_coe_finsetCard, A_card]
      norm_num
  · intro k hk
    rcases hk with ⟨S, hSI, hSconsp, hcard⟩
    have hSfinite : S.Finite := (Set.finite_Icc (1 : ℤ) 16).subset hSI
    have pair_le_one {x p q : ℤ} (hx : x ∈ S)
        (hxp : Int.gcd x p = 1) (hpq : Int.gcd p q = 1) (hxq : Int.gcd x q = 1)
        (hxp_ne : x ≠ p) (hpq_ne : p ≠ q) (hxq_ne : x ≠ q) :
        (((({p, q} : Finset ℤ) : Set ℤ) ∩ S).ncard ≤ 1) := by
      have hnot_both : ¬ (p ∈ S ∧ q ∈ S) := by
        rintro ⟨hpS, hqS⟩
        have hbad :=
          (((hconspiratorial S).mp hSconsp) x hx p hpS q hqS).2
            ⟨hxp_ne, hpq_ne, hxq_ne⟩
        rw [hxp, hpq, hxq] at hbad
        norm_num at hbad
      rw [Set.ncard_le_one_iff]
      intro y z hy hz
      have hyn : y = p ∨ y = q := by
        simpa using hy.1
      have hzn : z = p ∨ z = q := by
        simpa using hz.1
      rcases hyn with rfl | rfl <;> rcases hzn with rfl | rfl
      · rfl
      · exfalso
        exact hnot_both ⟨hy.2, hz.2⟩
      · exfalso
        exact hnot_both ⟨hz.2, hy.2⟩
      · rfl
    have singleton_le_one {a : ℤ} :
        (((({a} : Finset ℤ) : Set ℤ) ∩ S).ncard ≤ 1) := by
      rw [Set.ncard_le_one_iff]
      intro y z hy hz
      have hy' : y = a := by
        simpa using hy.1
      have hz' : z = a := by
        simpa using hz.1
      exact hy'.trans hz'.symm
    have block_bound (x : ℤ) (hx : x ∈ S)
        (blocks : ℕ → Set ℤ) (r : ℕ) (hblocks : ∀ i, blocks i ⊆ S)
        (hcover : S ⊆ ⋃ i ∈ Finset.range r, blocks i)
        (hsum : (∑ i ∈ Finset.range r, (blocks i).ncard) ≤ 11) : S.ncard ≤ 11 := by
      have hUsubS : (⋃ i ∈ Finset.range r, blocks i) ⊆ S := by
        intro y hy
        simp only [mem_iUnion, exists_prop] at hy
        rcases hy with ⟨i, _hi, hyi⟩
        exact hblocks i hyi
      calc
        S.ncard ≤ (⋃ i ∈ Finset.range r, blocks i).ncard :=
          Set.ncard_le_ncard hcover (hSfinite.subset hUsubS)
        _ ≤ ∑ i ∈ Finset.range r, (blocks i).ncard :=
          Finset.set_ncard_biUnion_le (Finset.range r) blocks
        _ ≤ 11 := hsum
    have card_le_of_mem_one (h1 : (1 : ℤ) ∈ S) : S.ncard ≤ 11 := by
      let raw : ℕ → Set ℤ := fun i =>
        match i with
        | 0 => (({1} : Finset ℤ) : Set ℤ)
        | 1 => (({16} : Finset ℤ) : Set ℤ)
        | 2 => (({2, 9} : Finset ℤ) : Set ℤ)
        | 3 => (({3, 10} : Finset ℤ) : Set ℤ)
        | 4 => (({4, 5} : Finset ℤ) : Set ℤ)
        | 5 => (({6, 7} : Finset ℤ) : Set ℤ)
        | 6 => (({8, 11} : Finset ℤ) : Set ℤ)
        | 7 => (({12, 13} : Finset ℤ) : Set ℤ)
        | _ => (({14, 15} : Finset ℤ) : Set ℤ)
      let blocks : ℕ → Set ℤ := fun i => raw i ∩ S
      refine block_bound 1 h1 blocks 9 (by intro i y hy; exact hy.2) ?_ ?_
      · intro y hy
        have hyI := hSI hy
        have hyge : (1 : ℤ) ≤ y := hyI.1
        have hyle : y ≤ 16 := hyI.2
        have hylt : y < 17 := by omega
        simp only [mem_iUnion, Finset.mem_range, exists_prop]
        interval_cases y using hyge, hylt
        · exact ⟨0, by norm_num, by dsimp [blocks, raw]; exact ⟨by norm_num, hy⟩⟩
        · exact ⟨2, by norm_num, by dsimp [blocks, raw]; exact ⟨by norm_num, hy⟩⟩
        · exact ⟨3, by norm_num, by dsimp [blocks, raw]; exact ⟨by norm_num, hy⟩⟩
        · exact ⟨4, by norm_num, by dsimp [blocks, raw]; exact ⟨by norm_num, hy⟩⟩
        · exact ⟨4, by norm_num, by dsimp [blocks, raw]; exact ⟨by norm_num, hy⟩⟩
        · exact ⟨5, by norm_num, by dsimp [blocks, raw]; exact ⟨by norm_num, hy⟩⟩
        · exact ⟨5, by norm_num, by dsimp [blocks, raw]; exact ⟨by norm_num, hy⟩⟩
        · exact ⟨6, by norm_num, by dsimp [blocks, raw]; exact ⟨by norm_num, hy⟩⟩
        · exact ⟨2, by norm_num, by dsimp [blocks, raw]; exact ⟨by norm_num, hy⟩⟩
        · exact ⟨3, by norm_num, by dsimp [blocks, raw]; exact ⟨by norm_num, hy⟩⟩
        · exact ⟨6, by norm_num, by dsimp [blocks, raw]; exact ⟨by norm_num, hy⟩⟩
        · exact ⟨7, by norm_num, by dsimp [blocks, raw]; exact ⟨by norm_num, hy⟩⟩
        · exact ⟨7, by norm_num, by dsimp [blocks, raw]; exact ⟨by norm_num, hy⟩⟩
        · exact ⟨8, by norm_num, by dsimp [blocks, raw]; exact ⟨by norm_num, hy⟩⟩
        · exact ⟨8, by norm_num, by dsimp [blocks, raw]; exact ⟨by norm_num, hy⟩⟩
        · exact ⟨1, by norm_num, by dsimp [blocks, raw]; exact ⟨by norm_num, hy⟩⟩
      · have h0 : (blocks 0).ncard ≤ 1 := by
          simpa [blocks, raw] using (singleton_le_one (a := (1 : ℤ)))
        have h1b : (blocks 1).ncard ≤ 1 := by
          simpa [blocks, raw] using (singleton_le_one (a := (16 : ℤ)))
        have h2 : (blocks 2).ncard ≤ 1 :=
          by simpa [blocks, raw] using
            pair_le_one h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        have h3 : (blocks 3).ncard ≤ 1 :=
          by simpa [blocks, raw] using
            pair_le_one h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        have h4 : (blocks 4).ncard ≤ 1 :=
          by simpa [blocks, raw] using
            pair_le_one h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        have h5 : (blocks 5).ncard ≤ 1 :=
          by simpa [blocks, raw] using
            pair_le_one h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        have h6 : (blocks 6).ncard ≤ 1 :=
          by simpa [blocks, raw] using
            pair_le_one h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        have h7 : (blocks 7).ncard ≤ 1 :=
          by simpa [blocks, raw] using
            pair_le_one h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        have h8 : (blocks 8).ncard ≤ 1 :=
          by simpa [blocks, raw] using
            pair_le_one h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        norm_num [Finset.sum_range_succ]
        omega
    have card_le_of_mem_five (h5S : (5 : ℤ) ∈ S) : S.ncard ≤ 11 := by
      let raw : ℕ → Set ℤ := fun i =>
        match i with
        | 0 => (({5} : Finset ℤ) : Set ℤ)
        | 1 => (({10, 15, 16} : Finset ℤ) : Set ℤ)
        | 2 => (({1, 2} : Finset ℤ) : Set ℤ)
        | 3 => (({3, 4} : Finset ℤ) : Set ℤ)
        | 4 => (({6, 7} : Finset ℤ) : Set ℤ)
        | 5 => (({8, 9} : Finset ℤ) : Set ℤ)
        | 6 => (({11, 12} : Finset ℤ) : Set ℤ)
        | _ => (({13, 14} : Finset ℤ) : Set ℤ)
      let blocks : ℕ → Set ℤ := fun i => raw i ∩ S
      refine block_bound 5 h5S blocks 8 (by intro i y hy; exact hy.2) ?_ ?_
      · intro y hy
        have hyI := hSI hy
        have hyge : (1 : ℤ) ≤ y := hyI.1
        have hyle : y ≤ 16 := hyI.2
        have hylt : y < 17 := by omega
        simp only [mem_iUnion, Finset.mem_range, exists_prop]
        interval_cases y using hyge, hylt
        · exact ⟨2, by norm_num, by dsimp [blocks, raw]; exact ⟨by norm_num, hy⟩⟩
        · exact ⟨2, by norm_num, by dsimp [blocks, raw]; exact ⟨by norm_num, hy⟩⟩
        · exact ⟨3, by norm_num, by dsimp [blocks, raw]; exact ⟨by norm_num, hy⟩⟩
        · exact ⟨3, by norm_num, by dsimp [blocks, raw]; exact ⟨by norm_num, hy⟩⟩
        · exact ⟨0, by norm_num, by dsimp [blocks, raw]; exact ⟨by norm_num, hy⟩⟩
        · exact ⟨4, by norm_num, by dsimp [blocks, raw]; exact ⟨by norm_num, hy⟩⟩
        · exact ⟨4, by norm_num, by dsimp [blocks, raw]; exact ⟨by norm_num, hy⟩⟩
        · exact ⟨5, by norm_num, by dsimp [blocks, raw]; exact ⟨by norm_num, hy⟩⟩
        · exact ⟨5, by norm_num, by dsimp [blocks, raw]; exact ⟨by norm_num, hy⟩⟩
        · exact ⟨1, by norm_num, by dsimp [blocks, raw]; exact ⟨by norm_num, hy⟩⟩
        · exact ⟨6, by norm_num, by dsimp [blocks, raw]; exact ⟨by norm_num, hy⟩⟩
        · exact ⟨6, by norm_num, by dsimp [blocks, raw]; exact ⟨by norm_num, hy⟩⟩
        · exact ⟨7, by norm_num, by dsimp [blocks, raw]; exact ⟨by norm_num, hy⟩⟩
        · exact ⟨7, by norm_num, by dsimp [blocks, raw]; exact ⟨by norm_num, hy⟩⟩
        · exact ⟨1, by norm_num, by dsimp [blocks, raw]; exact ⟨by norm_num, hy⟩⟩
        · exact ⟨1, by norm_num, by dsimp [blocks, raw]; exact ⟨by norm_num, hy⟩⟩
      · have h0 : (blocks 0).ncard ≤ 1 := by
          simpa [blocks, raw] using (singleton_le_one (a := (5 : ℤ)))
        have h1b : (blocks 1).ncard ≤ 3 := by
          change (((({10, 15, 16} : Finset ℤ) : Set ℤ) ∩ S).ncard ≤ 3)
          calc
            (((({10, 15, 16} : Finset ℤ) : Set ℤ) ∩ S).ncard) ≤
                ((({10, 15, 16} : Finset ℤ) : Set ℤ).ncard) :=
              Set.ncard_le_ncard inter_subset_left (Finset.finite_toSet _)
            _ = 3 := by
              rw [Set.ncard_coe_finset]
              decide
        have h2 : (blocks 2).ncard ≤ 1 :=
          by simpa [blocks, raw] using
            pair_le_one h5S (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        have h3 : (blocks 3).ncard ≤ 1 :=
          by simpa [blocks, raw] using
            pair_le_one h5S (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        have h4 : (blocks 4).ncard ≤ 1 :=
          by simpa [blocks, raw] using
            pair_le_one h5S (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        have h5b : (blocks 5).ncard ≤ 1 :=
          by simpa [blocks, raw] using
            pair_le_one h5S (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        have h6 : (blocks 6).ncard ≤ 1 :=
          by simpa [blocks, raw] using
            pair_le_one h5S (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        have h7 : (blocks 7).ncard ≤ 1 :=
          by simpa [blocks, raw] using
            pair_le_one h5S (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        norm_num [Finset.sum_range_succ]
        omega
    have card_le_of_mem_seven (h7S : (7 : ℤ) ∈ S) : S.ncard ≤ 11 := by
      let raw : ℕ → Set ℤ := fun i =>
        match i with
        | 0 => (({7} : Finset ℤ) : Set ℤ)
        | 1 => (({14} : Finset ℤ) : Set ℤ)
        | 2 => (({1, 2} : Finset ℤ) : Set ℤ)
        | 3 => (({3, 4} : Finset ℤ) : Set ℤ)
        | 4 => (({5, 6} : Finset ℤ) : Set ℤ)
        | 5 => (({8, 9} : Finset ℤ) : Set ℤ)
        | 6 => (({10, 11} : Finset ℤ) : Set ℤ)
        | 7 => (({12, 13} : Finset ℤ) : Set ℤ)
        | _ => (({15, 16} : Finset ℤ) : Set ℤ)
      let blocks : ℕ → Set ℤ := fun i => raw i ∩ S
      refine block_bound 7 h7S blocks 9 (by intro i y hy; exact hy.2) ?_ ?_
      · intro y hy
        have hyI := hSI hy
        have hyge : (1 : ℤ) ≤ y := hyI.1
        have hyle : y ≤ 16 := hyI.2
        have hylt : y < 17 := by omega
        simp only [mem_iUnion, Finset.mem_range, exists_prop]
        interval_cases y using hyge, hylt
        · exact ⟨2, by norm_num, by dsimp [blocks, raw]; exact ⟨by norm_num, hy⟩⟩
        · exact ⟨2, by norm_num, by dsimp [blocks, raw]; exact ⟨by norm_num, hy⟩⟩
        · exact ⟨3, by norm_num, by dsimp [blocks, raw]; exact ⟨by norm_num, hy⟩⟩
        · exact ⟨3, by norm_num, by dsimp [blocks, raw]; exact ⟨by norm_num, hy⟩⟩
        · exact ⟨4, by norm_num, by dsimp [blocks, raw]; exact ⟨by norm_num, hy⟩⟩
        · exact ⟨4, by norm_num, by dsimp [blocks, raw]; exact ⟨by norm_num, hy⟩⟩
        · exact ⟨0, by norm_num, by dsimp [blocks, raw]; exact ⟨by norm_num, hy⟩⟩
        · exact ⟨5, by norm_num, by dsimp [blocks, raw]; exact ⟨by norm_num, hy⟩⟩
        · exact ⟨5, by norm_num, by dsimp [blocks, raw]; exact ⟨by norm_num, hy⟩⟩
        · exact ⟨6, by norm_num, by dsimp [blocks, raw]; exact ⟨by norm_num, hy⟩⟩
        · exact ⟨6, by norm_num, by dsimp [blocks, raw]; exact ⟨by norm_num, hy⟩⟩
        · exact ⟨7, by norm_num, by dsimp [blocks, raw]; exact ⟨by norm_num, hy⟩⟩
        · exact ⟨7, by norm_num, by dsimp [blocks, raw]; exact ⟨by norm_num, hy⟩⟩
        · exact ⟨1, by norm_num, by dsimp [blocks, raw]; exact ⟨by norm_num, hy⟩⟩
        · exact ⟨8, by norm_num, by dsimp [blocks, raw]; exact ⟨by norm_num, hy⟩⟩
        · exact ⟨8, by norm_num, by dsimp [blocks, raw]; exact ⟨by norm_num, hy⟩⟩
      · have h0 : (blocks 0).ncard ≤ 1 := by
          simpa [blocks, raw] using (singleton_le_one (a := (7 : ℤ)))
        have h1b : (blocks 1).ncard ≤ 1 := by
          simpa [blocks, raw] using (singleton_le_one (a := (14 : ℤ)))
        have h2 : (blocks 2).ncard ≤ 1 :=
          by simpa [blocks, raw] using
            pair_le_one h7S (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        have h3 : (blocks 3).ncard ≤ 1 :=
          by simpa [blocks, raw] using
            pair_le_one h7S (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        have h4 : (blocks 4).ncard ≤ 1 :=
          by simpa [blocks, raw] using
            pair_le_one h7S (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        have h5 : (blocks 5).ncard ≤ 1 :=
          by simpa [blocks, raw] using
            pair_le_one h7S (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        have h6 : (blocks 6).ncard ≤ 1 :=
          by simpa [blocks, raw] using
            pair_le_one h7S (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        have h7b : (blocks 7).ncard ≤ 1 :=
          by simpa [blocks, raw] using
            pair_le_one h7S (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        have h8 : (blocks 8).ncard ≤ 1 :=
          by simpa [blocks, raw] using
            pair_le_one h7S (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        norm_num [Finset.sum_range_succ]
        omega
    have card_le_of_mem_eleven (h11S : (11 : ℤ) ∈ S) : S.ncard ≤ 11 := by
      let raw : ℕ → Set ℤ := fun i =>
        match i with
        | 0 => (({11} : Finset ℤ) : Set ℤ)
        | 1 => (({16} : Finset ℤ) : Set ℤ)
        | 2 => (({1, 2} : Finset ℤ) : Set ℤ)
        | 3 => (({3, 4} : Finset ℤ) : Set ℤ)
        | 4 => (({5, 6} : Finset ℤ) : Set ℤ)
        | 5 => (({7, 8} : Finset ℤ) : Set ℤ)
        | 6 => (({9, 10} : Finset ℤ) : Set ℤ)
        | 7 => (({12, 13} : Finset ℤ) : Set ℤ)
        | _ => (({14, 15} : Finset ℤ) : Set ℤ)
      let blocks : ℕ → Set ℤ := fun i => raw i ∩ S
      refine block_bound 11 h11S blocks 9 (by intro i y hy; exact hy.2) ?_ ?_
      · intro y hy
        have hyI := hSI hy
        have hyge : (1 : ℤ) ≤ y := hyI.1
        have hyle : y ≤ 16 := hyI.2
        have hylt : y < 17 := by omega
        simp only [mem_iUnion, Finset.mem_range, exists_prop]
        interval_cases y using hyge, hylt
        · exact ⟨2, by norm_num, by dsimp [blocks, raw]; exact ⟨by norm_num, hy⟩⟩
        · exact ⟨2, by norm_num, by dsimp [blocks, raw]; exact ⟨by norm_num, hy⟩⟩
        · exact ⟨3, by norm_num, by dsimp [blocks, raw]; exact ⟨by norm_num, hy⟩⟩
        · exact ⟨3, by norm_num, by dsimp [blocks, raw]; exact ⟨by norm_num, hy⟩⟩
        · exact ⟨4, by norm_num, by dsimp [blocks, raw]; exact ⟨by norm_num, hy⟩⟩
        · exact ⟨4, by norm_num, by dsimp [blocks, raw]; exact ⟨by norm_num, hy⟩⟩
        · exact ⟨5, by norm_num, by dsimp [blocks, raw]; exact ⟨by norm_num, hy⟩⟩
        · exact ⟨5, by norm_num, by dsimp [blocks, raw]; exact ⟨by norm_num, hy⟩⟩
        · exact ⟨6, by norm_num, by dsimp [blocks, raw]; exact ⟨by norm_num, hy⟩⟩
        · exact ⟨6, by norm_num, by dsimp [blocks, raw]; exact ⟨by norm_num, hy⟩⟩
        · exact ⟨0, by norm_num, by dsimp [blocks, raw]; exact ⟨by norm_num, hy⟩⟩
        · exact ⟨7, by norm_num, by dsimp [blocks, raw]; exact ⟨by norm_num, hy⟩⟩
        · exact ⟨7, by norm_num, by dsimp [blocks, raw]; exact ⟨by norm_num, hy⟩⟩
        · exact ⟨8, by norm_num, by dsimp [blocks, raw]; exact ⟨by norm_num, hy⟩⟩
        · exact ⟨8, by norm_num, by dsimp [blocks, raw]; exact ⟨by norm_num, hy⟩⟩
        · exact ⟨1, by norm_num, by dsimp [blocks, raw]; exact ⟨by norm_num, hy⟩⟩
      · have h0 : (blocks 0).ncard ≤ 1 := by
          simpa [blocks, raw] using (singleton_le_one (a := (11 : ℤ)))
        have h1b : (blocks 1).ncard ≤ 1 := by
          simpa [blocks, raw] using (singleton_le_one (a := (16 : ℤ)))
        have h2 : (blocks 2).ncard ≤ 1 :=
          by simpa [blocks, raw] using
            pair_le_one h11S (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        have h3 : (blocks 3).ncard ≤ 1 :=
          by simpa [blocks, raw] using
            pair_le_one h11S (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        have h4 : (blocks 4).ncard ≤ 1 :=
          by simpa [blocks, raw] using
            pair_le_one h11S (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        have h5 : (blocks 5).ncard ≤ 1 :=
          by simpa [blocks, raw] using
            pair_le_one h11S (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        have h6 : (blocks 6).ncard ≤ 1 :=
          by simpa [blocks, raw] using
            pair_le_one h11S (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        have h7 : (blocks 7).ncard ≤ 1 :=
          by simpa [blocks, raw] using
            pair_le_one h11S (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        have h8 : (blocks 8).ncard ≤ 1 :=
          by simpa [blocks, raw] using
            pair_le_one h11S (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        norm_num [Finset.sum_range_succ]
        omega
    have card_le_of_mem_thirteen (h13S : (13 : ℤ) ∈ S) : S.ncard ≤ 11 := by
      have h0single : (((({13} : Finset ℤ) : Set ℤ) ∩ S).ncard ≤ 1) :=
        singleton_le_one (a := (13 : ℤ))
      have h1single : (((({16} : Finset ℤ) : Set ℤ) ∩ S).ncard ≤ 1) :=
        singleton_le_one (a := (16 : ℤ))
      have h2pair : (((({1, 2} : Finset ℤ) : Set ℤ) ∩ S).ncard ≤ 1) := by
        exact pair_le_one (x := 13) (p := 1) (q := 2) h13S
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have h3pair : (((({3, 4} : Finset ℤ) : Set ℤ) ∩ S).ncard ≤ 1) := by
        exact pair_le_one (x := 13) (p := 3) (q := 4) h13S
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have h4pair : (((({5, 6} : Finset ℤ) : Set ℤ) ∩ S).ncard ≤ 1) := by
        exact pair_le_one (x := 13) (p := 5) (q := 6) h13S
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have h5pair : (((({7, 8} : Finset ℤ) : Set ℤ) ∩ S).ncard ≤ 1) := by
        exact pair_le_one (x := 13) (p := 7) (q := 8) h13S
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have h6pair : (((({9, 10} : Finset ℤ) : Set ℤ) ∩ S).ncard ≤ 1) := by
        exact pair_le_one (x := 13) (p := 9) (q := 10) h13S
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have h7pair : (((({11, 12} : Finset ℤ) : Set ℤ) ∩ S).ncard ≤ 1) := by
        exact pair_le_one (x := 13) (p := 11) (q := 12) h13S
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have h8pair : (((({14, 15} : Finset ℤ) : Set ℤ) ∩ S).ncard ≤ 1) := by
        exact pair_le_one (x := 13) (p := 14) (q := 15) h13S
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      let raw : ℕ → Set ℤ := fun i =>
        match i with
        | 0 => (({13} : Finset ℤ) : Set ℤ)
        | 1 => (({16} : Finset ℤ) : Set ℤ)
        | 2 => (({1, 2} : Finset ℤ) : Set ℤ)
        | 3 => (({3, 4} : Finset ℤ) : Set ℤ)
        | 4 => (({5, 6} : Finset ℤ) : Set ℤ)
        | 5 => (({7, 8} : Finset ℤ) : Set ℤ)
        | 6 => (({9, 10} : Finset ℤ) : Set ℤ)
        | 7 => (({11, 12} : Finset ℤ) : Set ℤ)
        | _ => (({14, 15} : Finset ℤ) : Set ℤ)
      let blocks : ℕ → Set ℤ := fun i => raw i ∩ S
      refine block_bound 13 h13S blocks 9 (by intro i y hy; exact hy.2) ?_ ?_
      · intro y hy
        have hyI := hSI hy
        have hyge : (1 : ℤ) ≤ y := hyI.1
        have hyle : y ≤ 16 := hyI.2
        have hylt : y < 17 := by omega
        simp only [mem_iUnion, Finset.mem_range, exists_prop]
        interval_cases y using hyge, hylt
        · exact ⟨2, by norm_num, by dsimp [blocks, raw]; exact ⟨by norm_num, hy⟩⟩
        · exact ⟨2, by norm_num, by dsimp [blocks, raw]; exact ⟨by norm_num, hy⟩⟩
        · exact ⟨3, by norm_num, by dsimp [blocks, raw]; exact ⟨by norm_num, hy⟩⟩
        · exact ⟨3, by norm_num, by dsimp [blocks, raw]; exact ⟨by norm_num, hy⟩⟩
        · exact ⟨4, by norm_num, by dsimp [blocks, raw]; exact ⟨by norm_num, hy⟩⟩
        · exact ⟨4, by norm_num, by dsimp [blocks, raw]; exact ⟨by norm_num, hy⟩⟩
        · exact ⟨5, by norm_num, by dsimp [blocks, raw]; exact ⟨by norm_num, hy⟩⟩
        · exact ⟨5, by norm_num, by dsimp [blocks, raw]; exact ⟨by norm_num, hy⟩⟩
        · exact ⟨6, by norm_num, by dsimp [blocks, raw]; exact ⟨by norm_num, hy⟩⟩
        · exact ⟨6, by norm_num, by dsimp [blocks, raw]; exact ⟨by norm_num, hy⟩⟩
        · exact ⟨7, by norm_num, by dsimp [blocks, raw]; exact ⟨by norm_num, hy⟩⟩
        · exact ⟨7, by norm_num, by dsimp [blocks, raw]; exact ⟨by norm_num, hy⟩⟩
        · exact ⟨0, by norm_num, by dsimp [blocks, raw]; exact ⟨by norm_num, hy⟩⟩
        · exact ⟨8, by norm_num, by dsimp [blocks, raw]; exact ⟨by norm_num, hy⟩⟩
        · exact ⟨8, by norm_num, by dsimp [blocks, raw]; exact ⟨by norm_num, hy⟩⟩
        · exact ⟨1, by norm_num, by dsimp [blocks, raw]; exact ⟨by norm_num, hy⟩⟩
      · have h0 : (blocks 0).ncard ≤ 1 := by
          dsimp [blocks, raw]
          exact h0single
        have h1b : (blocks 1).ncard ≤ 1 := by
          dsimp [blocks, raw]
          exact h1single
        have h2 : (blocks 2).ncard ≤ 1 := by
          dsimp [blocks, raw]
          exact h2pair
        have h3 : (blocks 3).ncard ≤ 1 := by
          dsimp [blocks, raw]
          exact h3pair
        have h4 : (blocks 4).ncard ≤ 1 := by
          dsimp [blocks, raw]
          exact h4pair
        have h5 : (blocks 5).ncard ≤ 1 := by
          dsimp [blocks, raw]
          exact h5pair
        have h6 : (blocks 6).ncard ≤ 1 := by
          dsimp [blocks, raw]
          exact h6pair
        have h7 : (blocks 7).ncard ≤ 1 := by
          dsimp [blocks, raw]
          exact h7pair
        have h8 : (blocks 8).ncard ≤ 1 := by
          dsimp [blocks, raw]
          exact h8pair
        clear h0single h1single h2pair h3pair h4pair h5pair h6pair h7pair h8pair
        calc
          (∑ i ∈ Finset.range 9, (blocks i).ncard) ≤ ∑ _i ∈ Finset.range 9, (1 : ℕ) := by
            apply Finset.sum_le_sum
            intro i hi
            have hi' : i < 9 := Finset.mem_range.mp hi
            interval_cases i
            · exact h0
            · exact h1b
            · exact h2
            · exact h3
            · exact h4
            · exact h5
            · exact h6
            · exact h7
            · exact h8
          _ = 9 := by norm_num
          _ ≤ 11 := by norm_num
    have hSncard : S.ncard ≤ 11 := by
      by_cases h1 : (1 : ℤ) ∈ S
      · exact card_le_of_mem_one h1
      by_cases h5 : (5 : ℤ) ∈ S
      · exact card_le_of_mem_five h5
      by_cases h7 : (7 : ℤ) ∈ S
      · exact card_le_of_mem_seven h7
      by_cases h11 : (11 : ℤ) ∈ S
      · exact card_le_of_mem_eleven h11
      by_cases h13 : (13 : ℤ) ∈ S
      · exact card_le_of_mem_thirteen h13
      have hSA : S ⊆ A := by
        intro y hy
        have hyI := hSI hy
        have hyge : (1 : ℤ) ≤ y := hyI.1
        have hyle : y ≤ 16 := hyI.2
        have hylt : y < 17 := by omega
        interval_cases y using hyge, hylt
        · exfalso
          exact h1 hy
        · dsimp [A]
          decide
        · dsimp [A]
          decide
        · dsimp [A]
          decide
        · exfalso
          exact h5 hy
        · dsimp [A]
          decide
        · exfalso
          exact h7 hy
        · dsimp [A]
          decide
        · dsimp [A]
          decide
        · dsimp [A]
          decide
        · exfalso
          exact h11 hy
        · dsimp [A]
          decide
        · exfalso
          exact h13 hy
        · dsimp [A]
          decide
        · dsimp [A]
          decide
        · dsimp [A]
          decide
      have A_finite : A.Finite := by
        dsimp [A]
        exact Finset.finite_toSet _
      calc
        S.ncard ≤ A.ncard := Set.ncard_le_ncard hSA A_finite
        _ = 11 := by
          dsimp [A]
          rw [Set.ncard_coe_finset, A_card]
    have hSencard : S.encard ≤ (11 : ℕ∞) :=
      hSfinite.cast_ncard_eq ▸ (ENat.coe_le_coe.mpr hSncard)
    have hkENat : (k : ℕ∞) ≤ (11 : ℕ∞) := by
      simpa [hcard] using hSencard
    exact hkENat
