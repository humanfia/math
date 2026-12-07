import Mathlib

open Nat Filter Topology Real

private def putnam_1983_b2_reps (n : ℕ) : Set (Multiset ℕ) :=
  {M | (∀ m ∈ M, ∃ k : ℕ, m = 2 ^ k) ∧
    (∀ m ∈ M, M.count m ≤ 3) ∧ M.sum = n}

private def putnam_1983_b2_bits (a : ℕ) : Multiset ℕ :=
  (a.bitIndices : Multiset ℕ).map fun k => 2 ^ k

private def putnam_1983_b2_rep (n j : ℕ) : Multiset ℕ :=
  putnam_1983_b2_bits (n - 2 * j) + 2 • putnam_1983_b2_bits j

private def putnam_1983_b2_finBits (s : Finset ℕ) : Multiset ℕ :=
  s.val.map fun k => 2 ^ k

private def putnam_1983_b2_oddIdx (n : ℕ) (M : Multiset ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter fun k => M.count (2 ^ k) % 2 = 1

private def putnam_1983_b2_carryIdx (n : ℕ) (M : Multiset ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter fun k => 2 ≤ M.count (2 ^ k)

private def putnam_1983_b2_carry (n : ℕ) (M : Multiset ℕ) : ℕ :=
  ∑ k ∈ putnam_1983_b2_carryIdx n M, 2 ^ k

private lemma putnam_1983_b2_bits_count_pow (a k : ℕ) :
    (putnam_1983_b2_bits a).count (2 ^ k) =
      if k ∈ a.bitIndices then 1 else 0 := by
  classical
  rw [putnam_1983_b2_bits]
  rw [Multiset.count_map_eq_count' (fun k : ℕ => 2 ^ k) _
    (Nat.pow_right_injective (by norm_num : 2 ≤ 2)) k]
  by_cases hk : k ∈ a.bitIndices
  · simp [hk, Nat.bitIndices_nodup]
  · simp [hk, Multiset.count_eq_zero_of_notMem]

private lemma putnam_1983_b2_bits_count_not_pow {a m : ℕ}
    (hm : ¬ ∃ k : ℕ, m = 2 ^ k) :
    (putnam_1983_b2_bits a).count m = 0 := by
  rw [Multiset.count_eq_zero]
  intro hmem
  rw [putnam_1983_b2_bits] at hmem
  rcases Multiset.mem_map.mp hmem with ⟨k, _hk, hkm⟩
  exact hm ⟨k, hkm.symm⟩

private lemma putnam_1983_b2_bits_mem_pow {a m : ℕ}
    (hm : m ∈ putnam_1983_b2_bits a) :
    ∃ k : ℕ, m = 2 ^ k := by
  rw [putnam_1983_b2_bits] at hm
  rcases Multiset.mem_map.mp hm with ⟨k, _hk, rfl⟩
  exact ⟨k, rfl⟩

private lemma putnam_1983_b2_bits_sum (a : ℕ) :
    (putnam_1983_b2_bits a).sum = a := by
  simp [putnam_1983_b2_bits, Nat.twoPowSum_bitIndices]

private lemma putnam_1983_b2_finBits_sum (s : Finset ℕ) :
    (putnam_1983_b2_finBits s).sum = ∑ k ∈ s, 2 ^ k :=
  Finset.sum_map_val s fun k => 2 ^ k

private lemma putnam_1983_b2_finBits_count_pow (s : Finset ℕ) (k : ℕ) :
    (putnam_1983_b2_finBits s).count (2 ^ k) =
      if k ∈ s then 1 else 0 := by
  classical
  rw [putnam_1983_b2_finBits]
  rw [Multiset.count_map_eq_count' (fun k : ℕ => 2 ^ k) _
    (Nat.pow_right_injective (by norm_num : 2 ≤ 2)) k]
  by_cases hk : k ∈ s
  · simp [hk, s.nodup]
  · simp [hk, Multiset.count_eq_zero_of_notMem]

private lemma putnam_1983_b2_finBits_count_not_pow {s : Finset ℕ} {m : ℕ}
    (hm : ¬ ∃ k : ℕ, m = 2 ^ k) :
    (putnam_1983_b2_finBits s).count m = 0 := by
  rw [Multiset.count_eq_zero]
  intro hmem
  rw [putnam_1983_b2_finBits] at hmem
  rcases Multiset.mem_map.mp hmem with ⟨k, _hk, hkm⟩
  exact hm ⟨k, hkm.symm⟩

private lemma putnam_1983_b2_bits_finset_sum (s : Finset ℕ) :
    putnam_1983_b2_bits (∑ k ∈ s, 2 ^ k) =
      putnam_1983_b2_finBits s := by
  classical
  rw [Multiset.ext]
  intro m
  by_cases hpow : ∃ k : ℕ, m = 2 ^ k
  · rcases hpow with ⟨k, rfl⟩
    have hbits : k ∈ (∑ k ∈ s, 2 ^ k).bitIndices ↔ k ∈ s := by
      constructor
      · intro hk
        have hkf : k ∈ (∑ k ∈ s, 2 ^ k).bitIndices.toFinset :=
          List.mem_toFinset.mpr hk
        rw [Finset.toFinset_bitIndices_twoPowSum s] at hkf
        exact hkf
      · intro hk
        have hkf : k ∈ (∑ k ∈ s, 2 ^ k).bitIndices.toFinset := by
          rw [Finset.toFinset_bitIndices_twoPowSum s]
          exact hk
        exact List.mem_toFinset.mp hkf
    simp [putnam_1983_b2_bits_count_pow, putnam_1983_b2_finBits_count_pow, hbits]
  · simp [putnam_1983_b2_bits_count_not_pow hpow,
      putnam_1983_b2_finBits_count_not_pow hpow]

private lemma putnam_1983_b2_multiset_mem_le_sum {M : Multiset ℕ} {m : ℕ}
    (hm : m ∈ M) :
    m ≤ M.sum := by
  induction M using Multiset.induction_on with
  | empty => simp at hm
  | cons a s ih =>
      rw [Multiset.mem_cons] at hm
      rw [Multiset.sum_cons]
      rcases hm with rfl | hm
      · omega
      · have := ih hm
        omega

private lemma putnam_1983_b2_rep_mem_pow {n j m : ℕ}
    (hm : m ∈ putnam_1983_b2_rep n j) :
    ∃ k : ℕ, m = 2 ^ k := by
  rw [putnam_1983_b2_rep] at hm
  rcases Multiset.mem_add.mp hm with hm | hm
  · exact putnam_1983_b2_bits_mem_pow hm
  · exact putnam_1983_b2_bits_mem_pow (Multiset.mem_of_mem_nsmul hm)

private lemma putnam_1983_b2_rep_count_le_three {n j m : ℕ}
    (hm : m ∈ putnam_1983_b2_rep n j) :
    (putnam_1983_b2_rep n j).count m ≤ 3 := by
  classical
  rcases putnam_1983_b2_rep_mem_pow hm with ⟨k, rfl⟩
  simp [putnam_1983_b2_rep, putnam_1983_b2_bits_count_pow,
    Multiset.count_add, Multiset.count_nsmul]
  split_ifs <;> omega

private lemma putnam_1983_b2_rep_sum {n j : ℕ} (hj : j ≤ n / 2) :
    (putnam_1983_b2_rep n j).sum = n := by
  have hj2 : 2 * j ≤ n := by omega
  simp [putnam_1983_b2_rep, putnam_1983_b2_bits_sum,
    Multiset.sum_add, Multiset.sum_nsmul]
  omega

private lemma putnam_1983_b2_rep_mem_reps {n j : ℕ} (hj : j ≤ n / 2) :
    putnam_1983_b2_rep n j ∈ putnam_1983_b2_reps n := by
  refine ⟨?_, ?_, putnam_1983_b2_rep_sum hj⟩
  · intro m hm
    exact putnam_1983_b2_rep_mem_pow hm
  · intro m hm
    exact putnam_1983_b2_rep_count_le_three hm

private lemma putnam_1983_b2_reps_count_le_three {n : ℕ} {M : Multiset ℕ}
    (hM : M ∈ putnam_1983_b2_reps n) (k : ℕ) :
    M.count (2 ^ k) ≤ 3 := by
  by_cases hmem : 2 ^ k ∈ M
  · exact hM.2.1 _ hmem
  · rw [Multiset.count_eq_zero_of_notMem hmem]
    omega

private lemma putnam_1983_b2_reps_count_eq_zero_of_not_range {n : ℕ} {M : Multiset ℕ}
    (hM : M ∈ putnam_1983_b2_reps n) {k : ℕ}
    (hk : k ∉ Finset.range (n + 1)) :
    M.count (2 ^ k) = 0 := by
  by_contra hne
  have hmem : 2 ^ k ∈ M := Multiset.count_pos.mp (Nat.pos_of_ne_zero hne)
  have hle : 2 ^ k ≤ n := by
    simpa [putnam_1983_b2_reps] using
      (putnam_1983_b2_multiset_mem_le_sum hmem).trans_eq hM.2.2
  have hklt : k < n + 1 := by
    have hpow : k < 2 ^ k := Nat.lt_two_pow_self
    omega
  exact hk (Finset.mem_range.mpr hklt)

private lemma putnam_1983_b2_count_split_three (c : ℕ) (hc : c ≤ 3) :
    c = (if c % 2 = 1 then 1 else 0) + (if 2 ≤ c then 2 else 0) := by
  interval_cases c <;> norm_num

private lemma putnam_1983_b2_reps_decomp {n : ℕ} {M : Multiset ℕ}
    (hM : M ∈ putnam_1983_b2_reps n) :
    M =
      putnam_1983_b2_finBits (putnam_1983_b2_oddIdx n M) +
        2 • putnam_1983_b2_finBits (putnam_1983_b2_carryIdx n M) := by
  classical
  rw [Multiset.ext]
  intro m
  by_cases hpow : ∃ k : ℕ, m = 2 ^ k
  · rcases hpow with ⟨k, rfl⟩
    by_cases hkr : k ∈ Finset.range (n + 1)
    · have hc := putnam_1983_b2_reps_count_le_three hM k
      simp [putnam_1983_b2_finBits_count_pow, putnam_1983_b2_oddIdx,
        putnam_1983_b2_carryIdx, hkr, Multiset.count_add, Multiset.count_nsmul]
      exact putnam_1983_b2_count_split_three (M.count (2 ^ k)) hc
    · have hc0 := putnam_1983_b2_reps_count_eq_zero_of_not_range hM hkr
      simp [putnam_1983_b2_finBits_count_pow, putnam_1983_b2_oddIdx,
        putnam_1983_b2_carryIdx, hkr, Multiset.count_add, Multiset.count_nsmul, hc0]
  · have hM0 : M.count m = 0 := by
      rw [Multiset.count_eq_zero]
      intro hm
      exact hpow (hM.1 m hm)
    simp [putnam_1983_b2_finBits_count_not_pow hpow,
      Multiset.count_add, Multiset.count_nsmul, hM0]

private lemma putnam_1983_b2_reps_sum_split {n : ℕ} {M : Multiset ℕ}
    (hM : M ∈ putnam_1983_b2_reps n) :
    (∑ k ∈ putnam_1983_b2_oddIdx n M, 2 ^ k) +
        2 * putnam_1983_b2_carry n M = n := by
  calc
    (∑ k ∈ putnam_1983_b2_oddIdx n M, 2 ^ k) +
          2 * putnam_1983_b2_carry n M
        =
          (putnam_1983_b2_finBits (putnam_1983_b2_oddIdx n M) +
              2 • putnam_1983_b2_finBits (putnam_1983_b2_carryIdx n M)).sum := by
            simp [putnam_1983_b2_finBits_sum, putnam_1983_b2_carry,
              Multiset.sum_add, Multiset.sum_nsmul]
    _ = M.sum := by rw [← putnam_1983_b2_reps_decomp hM]
    _ = n := hM.2.2

private lemma putnam_1983_b2_reps_carry_le {n : ℕ} {M : Multiset ℕ}
    (hM : M ∈ putnam_1983_b2_reps n) :
    putnam_1983_b2_carry n M ≤ n / 2 := by
  have h := putnam_1983_b2_reps_sum_split hM
  omega

private lemma putnam_1983_b2_reps_rep_carry {n : ℕ} {M : Multiset ℕ}
    (hM : M ∈ putnam_1983_b2_reps n) :
    putnam_1983_b2_rep n (putnam_1983_b2_carry n M) = M := by
  have hsplit := putnam_1983_b2_reps_sum_split hM
  have hodd :
      ∑ k ∈ putnam_1983_b2_oddIdx n M, 2 ^ k =
        n - 2 * putnam_1983_b2_carry n M := by
    omega
  have hoddBits :
      putnam_1983_b2_bits (n - 2 * putnam_1983_b2_carry n M) =
        putnam_1983_b2_finBits (putnam_1983_b2_oddIdx n M) := by
    rw [← hodd]
    exact putnam_1983_b2_bits_finset_sum (putnam_1983_b2_oddIdx n M)
  have hcarryBits :
      putnam_1983_b2_bits (putnam_1983_b2_carry n M) =
        putnam_1983_b2_finBits (putnam_1983_b2_carryIdx n M) := by
    rw [putnam_1983_b2_carry]
    exact putnam_1983_b2_bits_finset_sum (putnam_1983_b2_carryIdx n M)
  rw [putnam_1983_b2_rep, hoddBits, hcarryBits]
  exact (putnam_1983_b2_reps_decomp hM).symm

private lemma putnam_1983_b2_rep_carry {n j : ℕ} (hj : j ≤ n / 2) :
    putnam_1983_b2_carry n (putnam_1983_b2_rep n j) = j := by
  classical
  have hj2 : 2 * j ≤ n := by omega
  have hidx :
      putnam_1983_b2_carryIdx n (putnam_1983_b2_rep n j) =
        j.bitIndices.toFinset := by
    ext k
    constructor
    · intro hk
      rw [putnam_1983_b2_carryIdx] at hk
      have hle : 2 ≤ (putnam_1983_b2_rep n j).count (2 ^ k) :=
        (Finset.mem_filter.mp hk).2
      by_contra hnot
      have hknot : k ∉ j.bitIndices := by simpa using hnot
      have hcnt : (putnam_1983_b2_rep n j).count (2 ^ k) ≤ 1 := by
        simp [putnam_1983_b2_rep, putnam_1983_b2_bits_count_pow,
          Multiset.count_add, Multiset.count_nsmul, hknot]
        split_ifs <;> omega
      omega
    · intro hk
      rw [putnam_1983_b2_carryIdx]
      have hklej : 2 ^ k ≤ j := Nat.two_pow_le_of_mem_bitIndices (by simpa using hk)
      have hpowle : 2 ^ k ≤ n := by omega
      have hkrange : k ∈ Finset.range (n + 1) := by
        have hkltpow : k < 2 ^ k := Nat.lt_two_pow_self
        have hklt : k < n + 1 := by omega
        exact Finset.mem_range.mpr hklt
      have hcnt : 2 ≤ (putnam_1983_b2_rep n j).count (2 ^ k) := by
        simp [putnam_1983_b2_rep, putnam_1983_b2_bits_count_pow,
          Multiset.count_add, Multiset.count_nsmul]
        have hkb : j.testBit k = true := Nat.mem_bitIndices.mp (by simpa using hk)
        rw [if_pos hkb]
        split_ifs <;> omega
      exact Finset.mem_filter.mpr ⟨hkrange, hcnt⟩
  rw [putnam_1983_b2_carry, hidx]
  exact Finset.twoPowSum_toFinset_bitIndices j

private noncomputable def putnam_1983_b2_repsEquiv (n : ℕ) :
    Fin (n / 2 + 1) ≃ {M : Multiset ℕ // M ∈ putnam_1983_b2_reps n} where
  toFun j := ⟨putnam_1983_b2_rep n j, putnam_1983_b2_rep_mem_reps (by omega)⟩
  invFun M := ⟨putnam_1983_b2_carry n M.1, by
    have h := putnam_1983_b2_reps_carry_le M.2
    omega⟩
  left_inv j := by
    apply Fin.ext
    simp [putnam_1983_b2_rep_carry (by omega : (j : ℕ) ≤ n / 2)]
  right_inv M := by
    apply Subtype.ext
    exact putnam_1983_b2_reps_rep_carry M.2

private lemma putnam_1983_b2_reps_ncard (n : ℕ) :
    Set.ncard (putnam_1983_b2_reps n) = n / 2 + 1 := by
  calc
    Set.ncard (putnam_1983_b2_reps n) =
        Nat.card {M : Multiset ℕ // M ∈ putnam_1983_b2_reps n} := rfl
    _ = Nat.card (Fin (n / 2 + 1)) :=
        Nat.card_congr (putnam_1983_b2_repsEquiv n).symm
    _ = n / 2 + 1 := by simp

private lemma putnam_1983_b2_original_reps (n : ℕ+) :
    {M : Multiset ℕ |
        (∀ m ∈ M, ∃ k : ℕ, m = (2 ^ k : ℤ)) ∧
        (∀ m ∈ M, M.count m ≤ 3) ∧
        (M.sum : ℤ) = n} =
      putnam_1983_b2_reps (n : ℕ) := by
  ext M
  constructor
  · rintro ⟨hpow, hcount, hsum⟩
    refine ⟨?_, hcount, ?_⟩
    · intro m hm
      rcases hpow m hm with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      exact_mod_cast hk
    · exact_mod_cast hsum
  · rintro ⟨hpow, hcount, hsum⟩
    refine ⟨?_, hcount, ?_⟩
    · intro m hm
      rcases hpow m hm with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      exact_mod_cast hk
    · exact_mod_cast hsum

private lemma putnam_1983_b2_floor_half_add_one (n : ℕ+) :
    ⌊((n : ℝ) / 2 + 1)⌋ = ((n : ℕ) / 2 + 1 : ℕ) := by
  have hfloor : ⌊((n : ℝ) / 2)⌋ = ((n : ℕ) / 2 : ℤ) := by
    simpa using (Int.floor_div_natCast ((n : ℕ) : ℝ) 2)
  rw [← Int.cast_one, Int.floor_add_intCast]
  rw [hfloor]
  norm_num [Int.natCast_ediv]

abbrev putnam_1983_b2_solution : Prop := True
-- True
/--
Let $f(n)$ be the number of ways of representing $n$ as a sum of powers of $2$ with no power being used more than $3$ times. For example, $f(7) = 4$ (the representations are $4 + 2 + 1$, $4 + 1 + 1 + 1$, $2 + 2 + 2 + 1$, $2 + 2 + 1 + 1 + 1$). Can we find a real polynomial $p(x)$ such that $f(n) = [p(n)]$, where $[u]$ denotes the greatest integer less than or equal to $u$?
-/
theorem putnam_1983_b2
    (f : ℕ+ → ℕ)
    (hf : f = fun (n : ℕ+) ↦
      Set.ncard {M : Multiset ℕ |
        (∀ m ∈ M, ∃ k : ℕ, m = (2 ^ k : ℤ)) ∧
        (∀ m ∈ M, M.count m ≤ 3) ∧
        (M.sum : ℤ) = n}) :
    putnam_1983_b2_solution ↔
      (∃ p : Polynomial ℝ, ∀ n : ℕ+, ⌊p.eval (n : ℝ)⌋ = f n) :=
by
  subst f
  constructor
  · intro _
    refine ⟨Polynomial.C (1 / 2 : ℝ) * Polynomial.X + Polynomial.C 1, ?_⟩
    intro n
    change
      ⌊Polynomial.eval (n : ℝ) (Polynomial.C (1 / 2 : ℝ) * Polynomial.X + Polynomial.C 1)⌋ =
        (Set.ncard {M : Multiset ℕ |
          (∀ m ∈ M, ∃ k : ℕ, m = (2 ^ k : ℤ)) ∧
          (∀ m ∈ M, M.count m ≤ 3) ∧
          (M.sum : ℤ) = n} : ℤ)
    rw [putnam_1983_b2_original_reps n, putnam_1983_b2_reps_ncard]
    have heval :
        Polynomial.eval (n : ℝ) (Polynomial.C (1 / 2 : ℝ) * Polynomial.X + Polynomial.C 1) =
          (n : ℝ) / 2 + 1 := by
      simp
      ring
    rw [heval, putnam_1983_b2_floor_half_add_one]
  · intro _
    trivial
