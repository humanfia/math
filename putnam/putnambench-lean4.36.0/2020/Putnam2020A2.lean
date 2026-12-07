import Mathlib

private def putnam_2020_a2_term (k j : ℕ) : ℚ :=
  (2 : ℚ) ^ (k - j) * Nat.choose (k + j) j

private def putnam_2020_a2_cert (k j : ℕ) : ℚ :=
  - (2 * (j : ℚ) / (k + 1)) * (2 : ℚ) ^ (k + 1 - j) * Nat.choose (k + j) j

private lemma putnam_2020_a2_choose_succ_right_div (k j : ℕ) :
    (Nat.choose (k + j + 1) (j + 1) : ℚ) =
      ((k + j + 1 : ℚ) * Nat.choose (k + j) j) / (j + 1) := by
  have hden : ((j : ℚ) + 1) ≠ 0 := by positivity
  have h : (((k + j + 1) * Nat.choose (k + j) j : ℕ) : ℚ) =
      ((Nat.choose (k + j + 1) (j + 1) * (j + 1) : ℕ) : ℚ) := by
    exact_mod_cast (Nat.add_one_mul_choose_eq (k + j) j)
  rw [Nat.cast_mul, Nat.cast_mul] at h
  field_simp [hden]
  simpa [Nat.cast_add, Nat.cast_one, mul_comm, mul_left_comm, mul_assoc] using h.symm

private lemma putnam_2020_a2_choose_succ_same_right_div (k j : ℕ) :
    (Nat.choose (k + j + 1) j : ℚ) =
      ((k + j + 1 : ℚ) * Nat.choose (k + j) j) / (k + 1) := by
  have hden : ((k : ℚ) + 1) ≠ 0 := by positivity
  have h : (((Nat.choose (k + j) j) * ((k + j) + 1) : ℕ) : ℚ) =
      ((Nat.choose ((k + j) + 1) j * (((k + j) + 1) - j) : ℕ) : ℚ) := by
    exact_mod_cast Nat.choose_mul_succ_eq (k + j) j
  have hsub : (k + j + 1) - j = k + 1 := by omega
  rw [Nat.cast_mul, Nat.cast_mul] at h
  field_simp [hden]
  simpa [hsub, Nat.cast_add, Nat.cast_one, mul_comm, mul_left_comm, mul_assoc] using h.symm

private lemma putnam_2020_a2_step (k j : ℕ) (hj : j ≤ k) :
    putnam_2020_a2_term (k + 1) j =
      4 * putnam_2020_a2_term k j +
        (putnam_2020_a2_cert k (j + 1) - putnam_2020_a2_cert k j) := by
  unfold putnam_2020_a2_term putnam_2020_a2_cert
  have hp1 : k + 1 - j = k - j + 1 := by omega
  have hp2 : k + 1 - (j + 1) = k - j := by omega
  have hp3 : k + (j + 1) = k + j + 1 := by omega
  have hp4 : k + 1 + j = k + j + 1 := by omega
  rw [hp1, hp2, hp3, hp4, putnam_2020_a2_choose_succ_right_div,
    putnam_2020_a2_choose_succ_same_right_div]
  have hdenk : ((k : ℚ) + 1) ≠ 0 := by positivity
  have hdenj : ((j : ℚ) + 1) ≠ 0 := by positivity
  field_simp [hdenk, hdenj]
  push_cast
  ring

private lemma putnam_2020_a2_choose_boundary (k : ℕ) :
    Nat.choose (2 * k + 2) (k + 1) =
      2 * Nat.choose (2 * k + 1) (k + 1) := by
  have hsym : Nat.choose (2 * k + 1) k = Nat.choose (2 * k + 1) (k + 1) := by
    have h := Nat.choose_symm (n := 2 * k + 1) (k := k) (by omega)
    have hsub : 2 * k + 1 - k = k + 1 := by omega
    simpa [hsub] using h.symm
  have hpas : Nat.choose (2 * k + 2) (k + 1) =
      Nat.choose (2 * k + 1) k + Nat.choose (2 * k + 1) (k + 1) := by
    simpa [Nat.succ_eq_add_one, add_assoc] using Nat.choose_succ_succ' (2 * k + 1) k
  rw [hpas, hsym]
  ring

private lemma putnam_2020_a2_boundary (k : ℕ) :
    putnam_2020_a2_term (k + 1) (k + 1) +
      putnam_2020_a2_cert k (k + 1) = 0 := by
  unfold putnam_2020_a2_term putnam_2020_a2_cert
  have hsub : k + 1 - (k + 1) = 0 := by omega
  have hadd1 : k + 1 + (k + 1) = 2 * k + 2 := by omega
  have hadd2 : k + (k + 1) = 2 * k + 1 := by omega
  rw [hsub, hadd1, hadd2]
  simp only [pow_zero, one_mul]
  have hchoose : (Nat.choose (2 * k + 2) (k + 1) : ℚ) =
      2 * Nat.choose (2 * k + 1) (k + 1) := by
    exact_mod_cast putnam_2020_a2_choose_boundary k
  rw [hchoose]
  have hden : ((k : ℚ) + 1) ≠ 0 := by positivity
  field_simp [hden]
  push_cast
  ring

private lemma putnam_2020_a2_sum_range_term (k : ℕ) :
    (∑ j ∈ Finset.range (k + 1), putnam_2020_a2_term k j) = (4 : ℚ) ^ k := by
  induction k with
  | zero =>
      simp [putnam_2020_a2_term]
  | succ k ih =>
      change
        (∑ j ∈ Finset.range (k + 1 + 1), putnam_2020_a2_term (k + 1) j) =
          (4 : ℚ) ^ (k + 1)
      calc
        (∑ j ∈ Finset.range (k + 1 + 1), putnam_2020_a2_term (k + 1) j)
            = (∑ j ∈ Finset.range (k + 1), putnam_2020_a2_term (k + 1) j) +
                putnam_2020_a2_term (k + 1) (k + 1) := by
                rw [Finset.sum_range_succ]
        _ = (∑ j ∈ Finset.range (k + 1),
              (4 * putnam_2020_a2_term k j +
                (putnam_2020_a2_cert k (j + 1) - putnam_2020_a2_cert k j))) +
              putnam_2020_a2_term (k + 1) (k + 1) := by
                congr 1
                refine Finset.sum_congr rfl ?_
                intro j hj
                have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
                exact putnam_2020_a2_step k j hjle
        _ = 4 * (∑ j ∈ Finset.range (k + 1), putnam_2020_a2_term k j) +
              (∑ j ∈ Finset.range (k + 1),
                (putnam_2020_a2_cert k (j + 1) - putnam_2020_a2_cert k j)) +
              putnam_2020_a2_term (k + 1) (k + 1) := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = 4 * (∑ j ∈ Finset.range (k + 1), putnam_2020_a2_term k j) +
              (putnam_2020_a2_cert k (k + 1) - putnam_2020_a2_cert k 0) +
              putnam_2020_a2_term (k + 1) (k + 1) := by
                rw [Finset.sum_range_sub]
        _ = 4 * ((4 : ℚ) ^ k) := by
                rw [ih]
                have hc0 : putnam_2020_a2_cert k 0 = 0 := by
                  simp [putnam_2020_a2_cert]
                linarith [putnam_2020_a2_boundary k, hc0]
        _ = (4 : ℚ) ^ (k + 1) := by
                ring

abbrev putnam_2020_a2_solution : ℕ → ℕ := fun k ↦ 4 ^ k
-- fun k ↦ 4 ^ k
/--
Let $k$ be a nonnegative integer. Evaluate
\[
\sum_{j=0}^k 2^{k-j} \binom{k+j}{j}.
\]
-/
theorem putnam_2020_a2
(k : ℕ)
: (∑ j ∈ Finset.Icc 0 k, 2 ^ (k - j) * Nat.choose (k + j) j = putnam_2020_a2_solution k) :=
by
  change (∑ j ∈ Finset.Icc 0 k, 2 ^ (k - j) * Nat.choose (k + j) j) = 4 ^ k
  apply Nat.cast_injective (R := ℚ)
  rw [← Nat.range_succ_eq_Icc_zero k]
  simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
  change (∑ j ∈ Finset.range (k + 1), putnam_2020_a2_term k j) = (4 : ℚ) ^ k
  exact putnam_2020_a2_sum_range_term k
