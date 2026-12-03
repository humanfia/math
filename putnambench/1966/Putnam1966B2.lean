import Mathlib

private theorem putnam_1966_b2_good_residue :
    ∀ r : Fin 2520, ∃ i : Fin 10,
      Int.gcd (((r : ℕ) + (i : ℕ) : ℕ) : ℤ) (2520 : ℤ) = 1 := by
  native_decide

private lemma putnam_1966_b2_exists_offset_coprime_2520 (n : ℤ) :
    ∃ i : Fin 10, IsCoprime (n + ((i : ℕ) : ℤ)) (2520 : ℤ) := by
  let r : Fin 2520 :=
    ⟨(n % (2520 : ℤ)).toNat, by
      have hnonneg : 0 ≤ n % (2520 : ℤ) := Int.emod_nonneg n (by norm_num)
      have hlt : n % (2520 : ℤ) < 2520 := Int.emod_lt_of_pos n (by norm_num)
      exact (Int.toNat_lt hnonneg).2 hlt⟩
  rcases putnam_1966_b2_good_residue r with ⟨i, hi⟩
  refine ⟨i, ?_⟩
  rw [Int.isCoprime_iff_gcd_eq_one]
  have hnonneg : 0 ≤ n % (2520 : ℤ) := Int.emod_nonneg n (by norm_num)
  have hr : ((r : ℕ) : ℤ) = n % (2520 : ℤ) := by
    dsimp [r]
    rw [Int.toNat_of_nonneg hnonneg]
  have hmodEq : n ≡ ((r : ℕ) : ℤ) [ZMOD (2520 : ℤ)] := by
    simpa [hr] using (Int.mod_modEq n (2520 : ℤ)).symm
  have hmod :
      (n + ((i : ℕ) : ℤ)) % (2520 : ℤ) =
        ((((r : ℕ) + (i : ℕ) : ℕ) : ℤ) % (2520 : ℤ)) := by
    have h := hmodEq.add_right (((i : ℕ) : ℤ))
    simpa [Int.ModEq, add_comm, add_left_comm, add_assoc] using h.eq
  calc
    Int.gcd (n + ((i : ℕ) : ℤ)) (2520 : ℤ)
        = Int.gcd ((n + ((i : ℕ) : ℤ)) % (2520 : ℤ)) (2520 : ℤ) := by
          exact (Int.gcd_emod (n + ((i : ℕ) : ℤ)) (2520 : ℤ)).symm
    _ = Int.gcd ((((r : ℕ) + (i : ℕ) : ℕ) : ℤ) % (2520 : ℤ)) (2520 : ℤ) := by
          rw [hmod]
    _ = Int.gcd ((((r : ℕ) + (i : ℕ) : ℕ) : ℤ)) (2520 : ℤ) := by
          exact Int.gcd_emod ((((r : ℕ) + (i : ℕ) : ℕ) : ℤ)) (2520 : ℤ)
    _ = 1 := hi

private lemma putnam_1966_b2_close_coprime {m k : ℤ}
    (hk : IsCoprime k (2520 : ℤ)) (hmk : m ≠ k) (habs : (m - k).natAbs ≤ 9) :
    IsCoprime m k := by
  rw [Int.isCoprime_iff_gcd_eq_one] at hk ⊢
  let d := Int.gcd m k
  have hd_dvd_m : (d : ℤ) ∣ m := by
    simpa [d] using (Int.gcd_dvd_left m k)
  have hd_dvd_k : (d : ℤ) ∣ k := by
    simpa [d] using (Int.gcd_dvd_right m k)
  have hd_dvd_diff : (d : ℤ) ∣ m - k := Int.dvd_sub hd_dvd_m hd_dvd_k
  have hdiff_ne : m - k ≠ 0 := by omega
  have hd_ne_zero : d ≠ 0 := by
    intro hd
    have hzero_dvd : (0 : ℤ) ∣ m - k := by simpa [d, hd] using hd_dvd_diff
    exact hdiff_ne (zero_dvd_iff.mp hzero_dvd)
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd_ne_zero
  have hd_le_abs : d ≤ (m - k).natAbs := by
    have h := Int.natAbs_le_of_dvd_ne_zero hd_dvd_diff hdiff_ne
    simpa [d] using h
  have hd_le9 : d ≤ 9 := le_trans hd_le_abs habs
  have hd_dvd_2520_nat : d ∣ 2520 := by
    interval_cases d <;> norm_num
  have hd_dvd_2520 : (d : ℤ) ∣ (2520 : ℤ) := by
    exact_mod_cast hd_dvd_2520_nat
  have hd_dvd_gcd : (d : ℤ) ∣ (Int.gcd k (2520 : ℤ) : ℤ) :=
    Int.dvd_coe_gcd hd_dvd_k hd_dvd_2520
  have hd_dvd_one_int : (d : ℤ) ∣ (1 : ℤ) := by
    simpa [hk] using hd_dvd_gcd
  have hd_dvd_one_nat : d ∣ 1 := Int.natCast_dvd.mp hd_dvd_one_int
  exact Nat.dvd_one.mp hd_dvd_one_nat

/--
Prove that, for any ten consecutive integers, at least one is relatively prime to all of the others.
-/
theorem putnam_1966_b2
(S : ℤ → Set ℤ)
(hS : S = fun n : ℤ => {n, n + 1, n + 2, n + 3, n + 4, n + 5, n + 6, n + 7, n + 8, n + 9})
: ∀ n : ℤ, n > 0 → (∃ k ∈ S n, ∀ m ∈ S n, k ≠ m → IsCoprime m k) :=
by
  intro n _
  rcases putnam_1966_b2_exists_offset_coprime_2520 n with ⟨i, hi⟩
  refine ⟨n + ((i : ℕ) : ℤ), ?_, ?_⟩
  · rw [hS]
    fin_cases i <;> simp
  · intro m hm hne
    have habs : (m - (n + ((i : ℕ) : ℤ))).natAbs ≤ 9 := by
      rw [hS] at hm
      fin_cases i <;> simp at hm ⊢ <;> omega
    exact putnam_1966_b2_close_coprime hi (Ne.symm hne) habs
