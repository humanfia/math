import Mathlib

open Topology Filter Nat Function Polynomial

/--
For nonnegative integers $n$ and $k$, define $Q(n, k)$ to be the coefficient of $x^k$ in the expansion of $(1 + x + x^2 + x^3)^n$. Prove that
\[
Q(n, k) = \sum_{j=0}^k \binom{n}{j} \binom{n}{k-2j},
\]
where $\binom{a}{b}$ is the standard binomial coefficient. (Reminder: For integers $a$ and $b$ with $a \geq 0$, $\binom{a}{b} = \frac{a!}{b!(a-b)!}$ for $0 \leq b \leq a$, with $\binom{a}{b} = 0$ otherwise.)
-/
theorem putnam_1992_b2
    (Q : ℕ → ℕ → ℕ)
    (hQ : Q = fun n k ↦ ((1 + X + X ^ 2 + X ^ 3 : ℕ[X]) ^ n).coeff k)
    (n k : ℕ) :
    Q n k = ∑ j ∈ Finset.Iic k, choose n j * (if 2 * j ≤ k then choose n (k - 2 * j) else 0) :=
  by
  simp only [hQ]
  have hfactor : (1 + X + X ^ 2 + X ^ 3 : ℕ[X]) = (1 + X) * (1 + X ^ 2) := by
    ring
  rw [hfactor, mul_pow]
  have hcoeff₂ (m : ℕ) :
      ((1 + X ^ 2 : ℕ[X]) ^ n).coeff m = if 2 ∣ m then choose n (m / 2) else 0 := by
    have hpoly :
        ((1 + X ^ 2 : ℕ[X]) ^ n) = Polynomial.expand ℕ 2 ((1 + X : ℕ[X]) ^ n) := by
      rw [Polynomial.expand_eq_comp_X_pow]
      simp
    rw [hpoly, Polynomial.coeff_expand (by decide : 0 < 2)]
    split_ifs with h
    · simp [Polynomial.coeff_one_add_X_pow]
    · rfl
  have hconv :
      (((1 + X : ℕ[X]) ^ n) * ((1 + X ^ 2 : ℕ[X]) ^ n)).coeff k =
        ∑ m ∈ Finset.range (k + 1),
          choose n (k - m) * (if 2 ∣ m then choose n (m / 2) else 0) := by
    calc
      (((1 + X : ℕ[X]) ^ n) * ((1 + X ^ 2 : ℕ[X]) ^ n)).coeff k
          = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
              ((1 + X : ℕ[X]) ^ n).coeff p.1 *
                ((1 + X ^ 2 : ℕ[X]) ^ n).coeff p.2 := by
              rw [Polynomial.coeff_mul]
      _ = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
              ((1 + X : ℕ[X]) ^ n).coeff p.2 *
                ((1 + X ^ 2 : ℕ[X]) ^ n).coeff p.1 := by
              rw [← Finset.Nat.sum_antidiagonal_swap]
              rfl
      _ = ∑ m ∈ Finset.range (k + 1),
            choose n (k - m) * (if 2 ∣ m then choose n (m / 2) else 0) := by
              rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
                (fun i j => ((1 + X : ℕ[X]) ^ n).coeff j *
                  ((1 + X ^ 2 : ℕ[X]) ^ n).coeff i) k]
              simp [Polynomial.coeff_one_add_X_pow, hcoeff₂]
  have hevenSum :
      (∑ m ∈ Finset.range (k + 1),
        choose n (k - m) * (if 2 ∣ m then choose n (m / 2) else 0)) =
        ∑ j ∈ Finset.Iic (k / 2), choose n (k - 2 * j) * choose n j := by
    calc
      (∑ m ∈ Finset.range (k + 1),
        choose n (k - m) * (if 2 ∣ m then choose n (m / 2) else 0))
          = ∑ m ∈ (Finset.range (k + 1)).filter (fun m => 2 ∣ m),
              choose n (k - m) * choose n (m / 2) := by
              rw [Finset.sum_filter]
              apply Finset.sum_congr rfl
              intro m hm
              by_cases h : 2 ∣ m <;> simp [h]
      _ = ∑ j ∈ Finset.Iic (k / 2), choose n (k - 2 * j) * choose n j := by
              refine Finset.sum_bij (fun m hm => m / 2) ?_ ?_ ?_ ?_
              · intro m hm
                simp only [Finset.mem_filter, Finset.mem_range] at hm
                simpa using (Nat.div_le_div_right (Nat.lt_succ_iff.mp hm.1) :
                  m / 2 ≤ k / 2)
              · intro a ha b hb hab
                simp only [Finset.mem_filter, Finset.mem_range] at ha hb
                change a / 2 = b / 2 at hab
                have ha2 : 2 * (a / 2) = a := by
                  simpa [Nat.mul_comm] using (Nat.div_mul_cancel ha.2)
                have hb2 : 2 * (b / 2) = b := by
                  simpa [Nat.mul_comm] using (Nat.div_mul_cancel hb.2)
                rw [← ha2, ← hb2, hab]
              · intro j hj
                simp only [Finset.mem_Iic] at hj
                refine ⟨2 * j, ?_, ?_⟩
                · simp only [Finset.mem_filter, Finset.mem_range]
                  have hle : 2 * j ≤ k := by
                    have := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).1 hj
                    simpa [Nat.mul_comm] using this
                  exact ⟨Nat.lt_succ_of_le hle, ⟨j, rfl⟩⟩
                · change (2 * j) / 2 = j
                  rw [Nat.mul_comm]
                  exact Nat.mul_div_cancel j (by decide : 0 < 2)
              · intro m hm
                simp only [Finset.mem_filter, Finset.mem_range] at hm
                have hm2 : 2 * (m / 2) = m := by
                  simpa [Nat.mul_comm] using (Nat.div_mul_cancel hm.2)
                rw [hm2]
  have hrhs :
      (∑ j ∈ Finset.Iic k,
        choose n j * (if 2 * j ≤ k then choose n (k - 2 * j) else 0)) =
        ∑ j ∈ Finset.Iic (k / 2), choose n (k - 2 * j) * choose n j := by
    have hfilter : (Finset.Iic k).filter (fun j => 2 * j ≤ k) = Finset.Iic (k / 2) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Iic]
      constructor
      · intro hj
        exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).2
          (by simpa [Nat.mul_comm] using hj.2)
      · intro hj
        have hle : 2 * j ≤ k := by
          have := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).1 hj
          simpa [Nat.mul_comm] using this
        exact ⟨by omega, hle⟩
    calc
      (∑ j ∈ Finset.Iic k,
        choose n j * (if 2 * j ≤ k then choose n (k - 2 * j) else 0))
          = ∑ j ∈ Finset.Iic k,
              if 2 * j ≤ k then choose n j * choose n (k - 2 * j) else 0 := by
              apply Finset.sum_congr rfl
              intro j hj
              by_cases h : 2 * j ≤ k <;> simp [h]
      _ = ∑ j ∈ (Finset.Iic k).filter (fun j => 2 * j ≤ k),
            choose n j * choose n (k - 2 * j) := by
              rw [Finset.sum_filter]
      _ = ∑ j ∈ Finset.Iic (k / 2), choose n (k - 2 * j) * choose n j := by
              rw [hfilter]
              apply Finset.sum_congr rfl
              intro j hj
              rw [Nat.mul_comm]
  rw [hconv, hevenSum]
  exact hrhs.symm
