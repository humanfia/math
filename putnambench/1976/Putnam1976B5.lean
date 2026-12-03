import Mathlib

open Polynomial Filter Topology ProbabilityTheory MeasureTheory
open Finset

private lemma putnam_1976_b5_prod_range_sub_self_eq_factorial (k : ℕ) :
    (∏ j ∈ Finset.range k, (k - j)) = Nat.factorial k := by
  rw [← Nat.descFactorial_eq_prod_range, Nat.descFactorial_self]

private lemma putnam_1976_b5_prod_range_rat_sub_eq_signed_factorial (k : ℕ) :
    (∏ j ∈ Finset.range k, ((j : ℚ) - k)) =
      (-1 : ℚ) ^ k * (Nat.factorial k : ℚ) := by
  calc
    (∏ j ∈ Finset.range k, ((j : ℚ) - k))
        = ∏ j ∈ Finset.range k, ((-1 : ℚ) * ((k : ℚ) - j)) := by
            apply Finset.prod_congr rfl
            intro j hj
            ring
    _ = (∏ j ∈ Finset.range k, (-1 : ℚ)) *
          ∏ j ∈ Finset.range k, ((k : ℚ) - j) := by
            rw [Finset.prod_mul_distrib]
    _ = (-1 : ℚ) ^ k * (Nat.factorial k : ℚ) := by
            rw [Finset.prod_const, Finset.card_range, Finset.prod_range_natCast_sub,
              putnam_1976_b5_prod_range_sub_self_eq_factorial]

private lemma putnam_1976_b5_prod_Ico_rat_sub_eq_factorial (n k : ℕ) (hk : k ≤ n) :
    (∏ j ∈ Finset.Ico (k + 1) (n + 1), ((j : ℚ) - k)) =
      (Nat.factorial (n - k) : ℚ) := by
  rw [Finset.prod_Ico_eq_prod_range]
  have hlen : n + 1 - (k + 1) = n - k := by omega
  rw [hlen]
  calc
    (∏ x ∈ Finset.range (n - k), (((k + 1 + x : ℕ) : ℚ) - k))
        = ∏ x ∈ Finset.range (n - k), ((x + 1 : ℕ) : ℚ) := by
            apply Finset.prod_congr rfl
            intro x hx
            norm_num
            ring
    _ = (Nat.factorial (n - k) : ℚ) := by
            rw [← Finset.prod_natCast, Finset.prod_range_add_one_eq_factorial]

private lemma putnam_1976_b5_node_prod_rat (n k : ℕ) (hk : k ∈ Finset.range (n + 1)) :
    (∏ j ∈ (Finset.range (n + 1)).erase k, ((j : ℚ) - k)) =
      (-1 : ℚ) ^ k * (Nat.factorial k : ℚ) * (Nat.factorial (n - k) : ℚ) := by
  have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsplit :
      (Finset.range (n + 1)).erase k = Finset.range k ∪ Finset.Ico (k + 1) (n + 1) := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range k) (Finset.Ico (k + 1) (n + 1)) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Finset.mem_range] at hj1
    simp only [Finset.mem_Ico] at hj2
    omega
  rw [hsplit, Finset.prod_union hdisj]
  rw [putnam_1976_b5_prod_range_rat_sub_eq_signed_factorial,
    putnam_1976_b5_prod_Ico_rat_sub_eq_factorial n k hkle]

private lemma putnam_1976_b5_scalar_identity (n : ℕ) (x : ℚ) :
    (∑ k ∈ Finset.range (n + 1), ((-1 : ℚ) ^ k * (Nat.choose n k : ℚ)) * (x - k) ^ n) =
      (Nat.factorial n : ℚ) := by
  have hvs : Set.InjOn (fun k : ℕ => x - (k : ℚ)) (Finset.range (n + 1) : Set ℕ) := by
    intro a ha b hb h
    apply Nat.cast_injective (R := ℚ)
    linarith
  have hdeg : ((Polynomial.X : ℚ[X]) ^ n).degree < (Finset.range (n + 1)).card := by
    rw [Finset.card_range, Polynomial.degree_X_pow]
    exact_mod_cast Nat.lt_succ_self n
  have hlag := Lagrange.coeff_eq_sum (s := Finset.range (n + 1))
    (v := fun k : ℕ => x - (k : ℚ)) (P := (Polynomial.X : ℚ[X]) ^ n) hvs hdeg
  have hlag_simplified :
      (1 : ℚ) = ∑ k ∈ Finset.range (n + 1),
        (x - k) ^ n / (∏ j ∈ (Finset.range (n + 1)).erase k, ((j : ℚ) - k)) := by
    simpa [Finset.card_range, Polynomial.coeff_X_pow_self, Polynomial.eval_X_pow,
      sub_sub_sub_cancel_left] using hlag
  have hlag_one :
      (1 : ℚ) = ∑ k ∈ Finset.range (n + 1),
        (x - k) ^ n /
          (((-1 : ℚ) ^ k * (Nat.factorial k : ℚ) * (Nat.factorial (n - k) : ℚ))) := by
    calc
      (1 : ℚ) = ∑ k ∈ Finset.range (n + 1),
          (x - k) ^ n / (∏ j ∈ (Finset.range (n + 1)).erase k, ((j : ℚ) - k)) :=
            hlag_simplified
      _ = ∑ k ∈ Finset.range (n + 1),
          (x - k) ^ n /
            (((-1 : ℚ) ^ k * (Nat.factorial k : ℚ) * (Nat.factorial (n - k) : ℚ))) := by
            apply Finset.sum_congr rfl
            intro k hk
            rw [putnam_1976_b5_node_prod_rat n k hk]
  calc
    (∑ k ∈ Finset.range (n + 1), ((-1 : ℚ) ^ k * (Nat.choose n k : ℚ)) * (x - k) ^ n)
        = (Nat.factorial n : ℚ) * ∑ k ∈ Finset.range (n + 1),
            (x - k) ^ n /
              (((-1 : ℚ) ^ k * (Nat.factorial k : ℚ) * (Nat.factorial (n - k) : ℚ))) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k hk
          have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hchoose : (Nat.factorial n : ℚ) =
              (Nat.choose n k : ℚ) * (Nat.factorial k : ℚ) * (Nat.factorial (n - k) : ℚ) := by
            exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hkle).symm
          have hs : ((-1 : ℚ) ^ k) ≠ 0 := pow_ne_zero _ (by norm_num)
          have hfk : (Nat.factorial k : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
          have hfnk : (Nat.factorial (n - k) : ℚ) ≠ 0 := by
            exact_mod_cast Nat.factorial_ne_zero (n - k)
          rw [hchoose]
          field_simp [hs, hfk, hfnk]
          rw [show ((-1 : ℚ) ^ k) ^ 2 = 1 by
            rw [pow_two, ← pow_add]
            simp [← two_mul]]
          ring
    _ = (Nat.factorial n : ℚ) * 1 := by rw [← hlag_one]
    _ = (Nat.factorial n : ℚ) := by ring

noncomputable abbrev putnam_1976_b5_solution : ℕ → Polynomial ℤ := fun n => C (Nat.factorial n : ℤ)
-- fun n => C (Nat.factorial n)
/--
Find $$\sum_{k=0}^{n} (-1)^k {n \choose k} (x - k)^n.$$
-/
theorem putnam_1976_b5
: ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), C ((-(1 : ℤ))^k * Nat.choose n k) * (X - (C (k : ℤ)))^n = putnam_1976_b5_solution n :=
by
  intro n
  change ∑ k ∈ Finset.range (n + 1), C ((-(1 : ℤ)) ^ k * Nat.choose n k) *
      (X - (C (k : ℤ))) ^ n = C (Nat.factorial n : ℤ)
  apply Polynomial.map_injective (Int.castRingHom ℚ) (Int.cast_injective)
  apply Polynomial.funext
  intro x
  rw [Polynomial.eval_map, Polynomial.eval₂_finset_sum]
  simp [Polynomial.eval₂_mul, Polynomial.eval₂_X, Polynomial.eval₂_sub, Polynomial.eval₂_pow,
    putnam_1976_b5_scalar_identity n x]
