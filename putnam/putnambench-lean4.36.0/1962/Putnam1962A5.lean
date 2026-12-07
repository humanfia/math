import Mathlib

abbrev putnam_1962_a5_solution : ℕ → ℕ := fun n : ℕ => n * (n + 1) * 2^(n - 2)

private lemma putnam_1962_a5_sum_range_choose_mul (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), Nat.choose n k * k) = n * 2 ^ (n - 1) := by
  cases n with
  | zero => simp
  | succ m =>
      rw [Finset.sum_range_succ']
      simp_rw [show ∀ k, Nat.choose (m + 1) (k + 1) * (k + 1) =
          (m + 1) * Nat.choose m k from
        fun k => (Nat.add_one_mul_choose_eq m k).symm]
      rw [(Finset.mul_sum (s := Finset.range (m + 1)) (a := m + 1)
        (f := fun x => Nat.choose m x)).symm]
      rw [Nat.sum_range_choose]
      simp

private lemma putnam_1962_a5_sum_range_choose_mul_sq_add_two (r : ℕ) :
    (∑ k ∈ Finset.range (r + 2 + 1), Nat.choose (r + 2) k * k ^ 2) =
      (r + 2) * (r + 3) * 2 ^ r := by
  rw [Finset.sum_range_succ']
  simp
  have hterm : ∀ j,
      Nat.choose (r + 2) (j + 1) * (j + 1) ^ 2 =
        (r + 2) * (Nat.choose (r + 1) j * (j + 1)) := by
    intro j
    have h := (Nat.add_one_mul_choose_eq (r + 1) j).symm
    calc
      Nat.choose (r + 2) (j + 1) * (j + 1) ^ 2
          = (Nat.choose (r + 2) (j + 1) * (j + 1)) * (j + 1) := by ring
      _ = ((r + 2) * Nat.choose (r + 1) j) * (j + 1) := by rw [h]
      _ = (r + 2) * (Nat.choose (r + 1) j * (j + 1)) := by ring
  simp_rw [hterm]
  rw [(Finset.mul_sum (s := Finset.range (r + 2)) (a := r + 2)
    (f := fun j => Nat.choose (r + 1) j * (j + 1))).symm]
  have hsplit :
      (∑ j ∈ Finset.range (r + 2), Nat.choose (r + 1) j * (j + 1)) =
        (∑ j ∈ Finset.range (r + 2), Nat.choose (r + 1) j * j) +
          (∑ j ∈ Finset.range (r + 2), Nat.choose (r + 1) j) := by
    simp [Nat.mul_add, Finset.sum_add_distrib]
  rw [hsplit, putnam_1962_a5_sum_range_choose_mul (r + 1), Nat.sum_range_choose]
  have hsub : r + 1 - 1 = r := by omega
  rw [hsub, pow_succ]
  ring

/--
Evaluate in closed form \[ \sum_{k=1}^n {n \choose k} k^2. \]
-/
theorem putnam_1962_a5
: ∀ n ≥ 2, putnam_1962_a5_solution n = ∑ k ∈ Finset.Icc 1 n, Nat.choose n k * k^2 :=
by
  intro n hn
  cases Nat.exists_eq_add_of_le' hn with
  | intro r hr =>
      rw [hr]
      unfold putnam_1962_a5_solution
      have hIcc : Finset.Icc 1 (r + 2) = (Finset.range (r + 2 + 1)).erase 0 := by
        ext k
        simp [Nat.succ_le_iff]
        omega
      rw [hIcc]
      have hmem := Finset.mem_range.mpr (show 0 < r + 2 + 1 by omega)
      have herase :
          (∑ k ∈ (Finset.range (r + 2 + 1)).erase 0,
            Nat.choose (r + 2) k * k ^ 2) =
            ∑ k ∈ Finset.range (r + 2 + 1), Nat.choose (r + 2) k * k ^ 2 := by
        have h := Finset.sum_erase_add (s := Finset.range (r + 2 + 1))
          (f := fun k => Nat.choose (r + 2) k * k ^ 2) hmem
        simpa using h
      rw [herase, putnam_1962_a5_sum_range_choose_mul_sq_add_two]
      have hsub : r + 2 - 2 = r := by omega
      rw [hsub]
