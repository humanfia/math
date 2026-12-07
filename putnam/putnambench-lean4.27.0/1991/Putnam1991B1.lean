import Mathlib

open Filter Topology

abbrev putnam_1991_b1_solution : Set ℤ := {A : ℤ | ∃ x > 0, A = x ^ 2}
-- {A : ℤ | ∃ x > 0, A = x ^ 2}

private theorem putnam_1991_b1_square_of_next_square
    (m S : ℤ → ℤ)
    (hm : ∀ n, 0 ≤ n → (m n) ^ 2 ≤ n ∧ (∀ m' : ℤ, m' ^ 2 ≤ n → m' ≤ m n))
    (hS : ∀ n, 0 ≤ n → S n = n - (m n) ^ 2)
    {n y : ℤ} (hn : 0 ≤ n) (hy : n + S n = y ^ 2) :
    n = (m n) ^ 2 := by
  let q := m n
  let r := n - q ^ 2
  have hq_sq_le : q ^ 2 ≤ n := by simpa [q] using (hm n hn).1
  have hq_nonneg : 0 ≤ q := by
    have h0sq : (0 : ℤ) ^ 2 ≤ n := by simpa using hn
    simpa [q] using (hm n hn).2 0 h0sq
  have hn_lt_next : n < (q + 1) ^ 2 := by
    by_contra hnot
    have hle : (q + 1) ^ 2 ≤ n := le_of_not_gt hnot
    have hleq : q + 1 ≤ q := by
      simpa [q] using (hm n hn).2 (q + 1) (by simpa [q] using hle)
    omega
  have hr_nonneg : 0 ≤ r := by
    dsimp [r]
    linarith
  have hr_lt : r < 2 * q + 1 := by
    dsimp [r]
    nlinarith
  have hy_sq : y ^ 2 = q ^ 2 + 2 * r := by
    rw [← hy, hS n hn]
    dsimp [r, q]
    ring
  by_cases hr0 : r = 0
  · dsimp [r] at hr0
    linarith
  · have hr_pos : 0 < r := lt_of_le_of_ne hr_nonneg (Ne.symm hr0)
    have hgt : q ^ 2 < y ^ 2 := by nlinarith
    have hlt : y ^ 2 < (q + 2) ^ 2 := by nlinarith
    have habs : |y| = q + 1 := by
      have hqabs : |q| = q := abs_of_nonneg hq_nonneg
      have hq2abs : |q + 2| = q + 2 := abs_of_nonneg (by omega)
      have hygt_abs : q < |y| := by
        have := (sq_lt_sq.mp hgt)
        simpa [hqabs] using this
      have hylt_abs : |y| < q + 2 := by
        have := (sq_lt_sq.mp hlt)
        simpa [hq2abs] using this
      omega
    have hy_mid : y ^ 2 = (q + 1) ^ 2 := by
      rw [← habs, sq_abs]
    have hpar : 2 * r = 2 * q + 1 := by nlinarith
    omega

/--
For each integer $n \geq 0$, let $S(n)=n-m^2$, where $m$ is the greatest integer with $m^2 \leq n$. Define a sequence $(a_k)_{k=0}^\infty$ by $a_0=A$ and $a_{k+1}=a_k+S(a_k)$ for $k \geq 0$. For what positive integers $A$ is this sequence eventually constant?
-/
theorem putnam_1991_b1
  (m S : ℤ → ℤ)
  (A : ℤ)
  (a : ℕ → ℤ)
  (hm : ∀ n, 0 ≤ n → (m n) ^ 2 ≤ n ∧ (∀ m' : ℤ, m' ^ 2 ≤ n → m' ≤ m n))
  (hS : ∀ n, 0 ≤ n → S n = n - (m n) ^ 2)
  (ha : a 0 = A ∧ (∀ k, a (k + 1) = a k + S (a k)))
  (hA : A > 0) :
  (∃ (K : ℕ) (c : ℕ), ∀ k ≥ K, a k = c) ↔ A ∈ putnam_1991_b1_solution :=
by
  constructor
  · intro hconst
    rcases hconst with ⟨K, c, hc⟩
    have hnonneg : ∀ k, 0 ≤ a k := by
      intro k
      induction k with
      | zero =>
          rw [ha.1]
          exact le_of_lt hA
      | succ k ih =>
          rw [ha.2 k]
          have hS_nonneg : 0 ≤ S (a k) := by
            rw [hS (a k) ih]
            linarith [(hm (a k) ih).1]
          linarith
    have hSK : S (a K) = 0 := by
      linarith [ha.2 K, hc K (le_refl K), hc (K + 1) (Nat.le_succ K)]
    have hsqK : ∃ x : ℤ, a K = x ^ 2 := by
      refine ⟨m (a K), ?_⟩
      linarith [hS (a K) (hnonneg K), hSK]
    have step_square_back :
        ∀ k, (∃ x : ℤ, a (k + 1) = x ^ 2) → ∃ x : ℤ, a k = x ^ 2 := by
      intro k hsquare
      rcases hsquare with ⟨y, hy⟩
      refine ⟨m (a k), ?_⟩
      apply putnam_1991_b1_square_of_next_square m S hm hS (hnonneg k)
      rw [← ha.2 k, hy]
    have square_a0_of_square : ∀ K, (∃ x : ℤ, a K = x ^ 2) → ∃ x : ℤ, a 0 = x ^ 2 := by
      intro K
      induction K with
      | zero =>
          intro hsquare
          simpa using hsquare
      | succ K ih =>
          intro hsquare
          exact ih (step_square_back K (by simpa [Nat.succ_eq_add_one] using hsquare))
    rcases square_a0_of_square K hsqK with ⟨x, hx⟩
    have hA_sq : A = x ^ 2 := by
      simpa [ha.1] using hx
    refine ⟨|x|, ?_, ?_⟩
    · have hx_ne : x ≠ 0 := by
        intro hx0
        nlinarith
      exact abs_pos.mpr hx_ne
    · rw [sq_abs]
      exact hA_sq
  · intro hsol
    rcases hsol with ⟨x, hxpos, hxA⟩
    have hA_nonneg : 0 ≤ A := le_of_lt hA
    have hSA : S A = 0 := by
      let q := m A
      have hq_sq : q ^ 2 ≤ A := (hm A hA_nonneg).1
      have hx_le_q : x ≤ q := (hm A hA_nonneg).2 x (by nlinarith)
      have hq_nonneg : 0 ≤ q := by nlinarith
      have hq_le_x : q ≤ x := by
        have hsq : q ^ 2 ≤ x ^ 2 := by nlinarith
        have h_abs : |q| ≤ |x| := (sq_le_sq.mp hsq)
        have hqabs : |q| = q := abs_of_nonneg hq_nonneg
        have hxabs : |x| = x := abs_of_nonneg (le_of_lt hxpos)
        simpa [hqabs, hxabs] using h_abs
      have hq_eq : q = x := le_antisymm hq_le_x hx_le_q
      rw [hS A hA_nonneg]
      dsimp [q] at hq_eq
      nlinarith
    have hconstA : ∀ k, a k = A := by
      intro k
      induction k with
      | zero =>
          exact ha.1
      | succ k ih =>
          rw [ha.2 k, ih, hSA, add_zero]
    refine ⟨0, A.toNat, ?_⟩
    intro k _hk
    rw [hconstA k]
    exact (Int.toNat_of_nonneg hA_nonneg).symm
