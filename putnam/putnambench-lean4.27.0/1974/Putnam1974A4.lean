import Mathlib

noncomputable abbrev putnam_1974_a4_solution : ℕ → ℚ :=
  fun n ↦ (1 : ℚ) / (2 ^ (n - 1)) * (n * (n - 1).choose ⌊n / 2⌋₊)

private lemma putnam_1974_a4_term_eq (m k : ℕ) (hk : k ≤ (m + 1) / 2) :
    (((m + 1 - 2 * k) * Nat.choose (m + 1) k : ℕ) : ℚ) =
      (m + 1 : ℚ) *
        ((Nat.choose m k : ℚ) - (if k = 0 then 0 else Nat.choose m (k - 1))) := by
  by_cases hk0 : k = 0
  · subst k
    simp [Nat.choose_zero_right]
  · have hk_le_mp1 : k ≤ m + 1 := by omega
    have h2k : 2 * k ≤ m + 1 := by omega
    have hsub_cast : ((m + 1 - k : ℕ) : ℚ) = (m : ℚ) + 1 - k := by
      rw [Nat.cast_sub hk_le_mp1]
      norm_num
    have hsub2_cast : ((m + 1 - 2 * k : ℕ) : ℚ) = (m : ℚ) + 1 - 2 * k := by
      rw [Nat.cast_sub h2k]
      norm_num
    have hA :
        (m + 1 : ℚ) * (Nat.choose m k : ℚ) =
          (Nat.choose (m + 1) k : ℚ) * ((m : ℚ) + 1 - k) := by
      have hc :
          ((Nat.choose m k * (m + 1) : ℕ) : ℚ) =
            ((Nat.choose (m + 1) k * (m + 1 - k) : ℕ) : ℚ) := by
        exact_mod_cast Nat.choose_mul_succ_eq m k
      rw [Nat.cast_mul, Nat.cast_mul] at hc
      simpa [hsub_cast, Nat.cast_add, Nat.cast_one, mul_comm, mul_left_comm, mul_assoc] using hc
    have hB :
        (m + 1 : ℚ) * (Nat.choose m (k - 1) : ℚ) =
          (Nat.choose (m + 1) k : ℚ) * k := by
      have hkpred : k - 1 + 1 = k := by omega
      have hc0 :
          (m + 1) * Nat.choose m (k - 1) = Nat.choose (m + 1) k * k := by
        simpa [hkpred] using Nat.add_one_mul_choose_eq m (k - 1)
      have hc :
          (((m + 1) * Nat.choose m (k - 1) : ℕ) : ℚ) =
            ((Nat.choose (m + 1) k * k : ℕ) : ℚ) := by
        exact_mod_cast hc0
      rw [Nat.cast_mul, Nat.cast_mul] at hc
      simpa [Nat.cast_add, Nat.cast_one, mul_comm, mul_left_comm, mul_assoc] using hc
    rw [if_neg hk0]
    rw [mul_sub, hA, hB]
    rw [Nat.cast_mul, hsub2_cast]
    ring

private lemma putnam_1974_a4_sum_identity_rat (m : ℕ) :
    (∑ k ∈ Finset.Icc 0 ((m + 1) / 2),
      (((m + 1 - 2 * k) * Nat.choose (m + 1) k : ℕ) : ℚ)) =
      (m + 1 : ℚ) * Nat.choose m ((m + 1) / 2) := by
  let t := (m + 1) / 2
  let f : ℕ → ℚ := fun k => if k = 0 then 0 else Nat.choose m (k - 1)
  change (∑ k ∈ Finset.Icc 0 t,
      (((m + 1 - 2 * k) * Nat.choose (m + 1) k : ℕ) : ℚ)) =
      (m + 1 : ℚ) * Nat.choose m t
  rw [← Nat.range_succ_eq_Icc_zero t]
  calc
    (∑ k ∈ Finset.range (t + 1),
      (((m + 1 - 2 * k) * Nat.choose (m + 1) k : ℕ) : ℚ))
        = ∑ k ∈ Finset.range (t + 1), (m + 1 : ℚ) * (f (k + 1) - f k) := by
            refine Finset.sum_congr rfl ?_
            intro k hk
            have hk_le_t : k ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            have h := putnam_1974_a4_term_eq m k (by simpa [t] using hk_le_t)
            simpa [f] using h
    _ = (m + 1 : ℚ) * (∑ k ∈ Finset.range (t + 1), (f (k + 1) - f k)) := by
            rw [Finset.mul_sum]
    _ = (m + 1 : ℚ) * (f (t + 1) - f 0) := by
            rw [Finset.sum_range_sub]
    _ = (m + 1 : ℚ) * Nat.choose m t := by
            simp [f]

private lemma putnam_1974_a4_sum_identity (m : ℕ) :
    (∑ k ∈ Finset.Icc 0 ((m + 1) / 2),
      (m + 1 - 2 * k) * Nat.choose (m + 1) k) =
      (m + 1) * Nat.choose m ((m + 1) / 2) := by
  exact_mod_cast putnam_1974_a4_sum_identity_rat m

/--
Evaluate in closed form: $\frac{1}{2^{n-1}} \sum_{k < n/2} (n-2k)*{n \choose k}$.
-/
theorem putnam_1974_a4
    (n : ℕ)
    (hn : 0 < n) :
    (1 : ℚ) / (2 ^ (n - 1)) * ∑ k ∈ Finset.Icc 0 ⌊n / 2⌋₊, (n - 2 * k) * (n.choose k) =
    putnam_1974_a4_solution n :=
  by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  simp [putnam_1974_a4_solution, Nat.succ_eq_add_one, putnam_1974_a4_sum_identity]
