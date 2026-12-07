import Mathlib

abbrev putnam_2017_a1_solution : Set ℤ := {x : ℤ | x > 0 ∧ (x = 1 ∨ 5 ∣ x)}
/--
Let $S$ be the smallest set of positive integers such that (a) $2$ is in $S$, (b) $n$ is in $S$ whenever $n^2$ is in $S$, and (c) $(n+5)^2$ is in $S$ whenever $n$ is in $S$. Which positive integers are not in $S$?.
-/
theorem putnam_2017_a1
    (IsQualifying : Set ℤ → Prop)
    (IsQualifying_def : ∀ S, IsQualifying S ↔
      (∀ n ∈ S, 0 < n) ∧
      2 ∈ S ∧
      (∀ n > 0, n ^ 2 ∈ S → n ∈ S) ∧
      (∀ n ∈ S, (n + 5) ^ 2 ∈ S))
    (S : Set ℤ)
    (hS : IsLeast {T : Set ℤ | IsQualifying T} S) :
    Sᶜ ∩ {n | 0 < n} = putnam_2017_a1_solution := by
  let Good : Set ℤ := {n : ℤ | 0 < n ∧ ¬ (n = 1 ∨ 5 ∣ n)}
  have mem_add5 : ∀ {T : Set ℤ}, IsQualifying T → ∀ {n : ℤ}, n ∈ T → n + 5 ∈ T := by
    intro T hT n hn
    rcases (IsQualifying_def T).1 hT with ⟨hpos, _, hsqrt, hstep⟩
    exact hsqrt (n + 5) (by have hnpos := hpos n hn; omega) (hstep n hn)
  have mem_add5_iter :
      ∀ {T : Set ℤ}, IsQualifying T → ∀ {a : ℤ}, a ∈ T → ∀ k : ℕ,
        a + 5 * (k : ℤ) ∈ T := by
    intro T hT a ha k
    induction k with
    | zero => simpa using ha
    | succ k ih =>
        have hnext : (a + 5 * (k : ℤ)) + 5 ∈ T := mem_add5 hT ih
        convert hnext using 1
        norm_num [Nat.cast_succ]
        ring
  have base_members :
      ∀ {T : Set ℤ}, IsQualifying T →
        (2 : ℤ) ∈ T ∧ (3 : ℤ) ∈ T ∧ (4 : ℤ) ∈ T ∧ (6 : ℤ) ∈ T := by
    intro T hT
    rcases (IsQualifying_def T).1 hT with ⟨_, h2, hsqrt, hstep⟩
    have h49 : (49 : ℤ) ∈ T := by
      have h := hstep 2 h2
      norm_num at h
      exact h
    have h2916 : (2916 : ℤ) ∈ T := by
      have h := hstep 49 h49
      norm_num at h
      exact h
    have h6561 : (6561 : ℤ) ∈ T := by
      have h := mem_add5_iter hT h2916 729
      norm_num at h
      exact h
    have h81 : (81 : ℤ) ∈ T := by
      apply hsqrt 81 (by norm_num)
      norm_num
      exact h6561
    have h9 : (9 : ℤ) ∈ T := by
      apply hsqrt 9 (by norm_num)
      norm_num
      exact h81
    have h3 : (3 : ℤ) ∈ T := by
      apply hsqrt 3 (by norm_num)
      norm_num
      exact h9
    have h65536 : (65536 : ℤ) ∈ T := by
      have h := mem_add5_iter hT h2916 12524
      norm_num at h
      exact h
    have h256 : (256 : ℤ) ∈ T := by
      apply hsqrt 256 (by norm_num)
      norm_num
      exact h65536
    have h16 : (16 : ℤ) ∈ T := by
      apply hsqrt 16 (by norm_num)
      norm_num
      exact h256
    have h4 : (4 : ℤ) ∈ T := by
      apply hsqrt 4 (by norm_num)
      norm_num
      exact h16
    have h1679616 : (1679616 : ℤ) ∈ T := by
      have h := mem_add5_iter hT h2916 335340
      norm_num at h
      exact h
    have h1296 : (1296 : ℤ) ∈ T := by
      apply hsqrt 1296 (by norm_num)
      norm_num
      exact h1679616
    have h36 : (36 : ℤ) ∈ T := by
      apply hsqrt 36 (by norm_num)
      norm_num
      exact h1296
    have h6 : (6 : ℤ) ∈ T := by
      apply hsqrt 6 (by norm_num)
      norm_num
      exact h36
    exact ⟨h2, h3, h4, h6⟩
  have every_good_in_qualifying :
      ∀ {T : Set ℤ}, IsQualifying T → ∀ {x : ℤ}, 0 < x → ¬ (x = 1 ∨ 5 ∣ x) →
        x ∈ T := by
    intro T hT x hx hnot
    rcases base_members hT with ⟨h2, h3, h4, h6⟩
    have hdecomp : 5 * (x / 5) + x % 5 = x := Int.mul_ediv_add_emod x 5
    have mem_base_plus :
        ∀ {a q : ℤ}, a ∈ T → 0 ≤ q → a + 5 * q ∈ T := by
      intro a q ha hq
      let k : ℕ := Int.toNat q
      have hkcast : (k : ℤ) = q := by
        dsimp [k]
        exact Int.toNat_of_nonneg hq
      simpa [hkcast] using mem_add5_iter hT ha k
    have hrem_cases : x % 5 = 0 ∨ x % 5 = 1 ∨ x % 5 = 2 ∨
        x % 5 = 3 ∨ x % 5 = 4 := by
      have h0 : 0 ≤ x % 5 := Int.emod_nonneg x (by norm_num)
      have h5 : x % 5 < 5 := Int.emod_lt_of_pos x (by norm_num)
      omega
    rcases hrem_cases with hrem0 | hrem1 | hrem2 | hrem3 | hrem4
    · exfalso
      apply hnot
      right
      exact Int.dvd_of_emod_eq_zero hrem0
    · have hqpred_nonneg : 0 ≤ x / 5 - 1 := by
        have hxne1 : x ≠ 1 := by
          intro hx1
          exact hnot (Or.inl hx1)
        omega
      have hmem := mem_base_plus h6 hqpred_nonneg
      convert hmem using 1
      omega
    · have hmem := mem_base_plus h2 (by omega : 0 ≤ x / 5)
      convert hmem using 1
      omega
    · have hmem := mem_base_plus h3 (by omega : 0 ≤ x / 5)
      convert hmem using 1
      omega
    · have hmem := mem_base_plus h4 (by omega : 0 ≤ x / 5)
      convert hmem using 1
      omega
  have hGoodQual : IsQualifying Good := by
    change IsQualifying ({n : ℤ | 0 < n ∧ ¬ (n = 1 ∨ 5 ∣ n)})
    rw [IsQualifying_def]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro n hn
      exact hn.1
    · exact ⟨by norm_num, by intro h; rcases h with h | h <;> norm_num at h⟩
    · intro n hnpos hn2
      refine ⟨hnpos, ?_⟩
      intro hbad
      exact hn2.2 (by
        rcases hbad with h1 | h5
        · left
          rw [h1]
          norm_num
        · right
          exact dvd_pow h5 (by norm_num : (2 : ℕ) ≠ 0))
    · intro n hn
      have hnpos : 0 < n := hn.1
      have hnp5 : 0 < n + 5 := by omega
      refine ⟨?_, ?_⟩
      · exact sq_pos_of_ne_zero (by omega : n + 5 ≠ 0)
      · intro hbad
        apply hn.2
        rcases hbad with hsq1 | hdivsq
        · left
          nlinarith [sq_nonneg (n + 5)]
        · right
          have hprime : Prime (5 : ℤ) := by norm_num [Int.prime_iff_natAbs_prime]
          have hdiv : (5 : ℤ) ∣ n + 5 := hprime.dvd_of_dvd_pow hdivsq
          rcases hdiv with ⟨k, hk⟩
          use k - 1
          omega
  have hSsubGood : S ⊆ Good := hS.2 hGoodQual
  have hGoodSubS : Good ⊆ S := by
    intro x hx
    exact every_good_in_qualifying hS.1 hx.1 hx.2
  ext x
  constructor
  · intro hx
    rcases hx with ⟨hxnotS, hxpos⟩
    refine ⟨hxpos, ?_⟩
    by_contra hnotbad
    exact hxnotS (hGoodSubS ⟨hxpos, hnotbad⟩)
  · intro hx
    rcases hx with ⟨hxpos, hbad⟩
    refine ⟨?_, hxpos⟩
    intro hxS
    exact (hSsubGood hxS).2 hbad
