import Mathlib

open Topology Filter

/--
Let $\{f(n)\}$ be a strictly increasing sequence of positive integers such that $f(2)=2$ and $f(mn)=f(m)f(n)$ for every relatively prime pair of positive integers $m$ and $n$ (the greatest common divisor of $m$ and $n$ is equal to $1$). Prove that $f(n)=n$ for every positive integer $n$.
-/
theorem putnam_1963_a2
(f : ℕ → ℕ)
(hfpos : ∀ n, f n > 0)
(hfinc : StrictMonoOn f (Set.Ici 1))
(hf2 : f 2 = 2)
(hfmn : ∀ m n, m > 0 → n > 0 → IsRelPrime m n → f (m * n) = f m * f n)
: ∀ n > 0, f n = n :=
by
  have hstep (a : ℕ) (ha : 0 < a) : f a + 1 ≤ f (a + 1) := by
    have hlt : f a < f (a + 1) := by
      exact hfinc (a := a) (b := a + 1) (by exact ha) (by exact Nat.succ_pos a) (Nat.lt_succ_self a)
    omega
  have hf1 : f 1 = 1 := by
    have hlt : f 1 < f 2 := by
      exact hfinc (by norm_num) (by norm_num) (by norm_num)
    have hpos : 0 < f 1 := hfpos 1
    omega
  have hslope (a d : ℕ) (ha : 0 < a) : f a + d ≤ f (a + d) := by
    induction d with
    | zero =>
        simp
    | succ d ih =>
        have hnext : f (a + d) + 1 ≤ f (a + (d + 1)) := by
          simpa [Nat.add_assoc] using hstep (a + d) (by omega)
        omega
  have hge_id (n : ℕ) (hn : 0 < n) : n ≤ f n := by
    have h := hslope 1 (n - 1) (by norm_num)
    have hsum : 1 + (n - 1) = n := by omega
    rw [hf1, hsum] at h
    simpa using h
  have hle_of_endpoint (n b : ℕ) (hn : 0 < n) (hnb : n ≤ b) (hb : f b = b) : f n ≤ n := by
    have h := hslope n (b - n) hn
    have hsum : n + (b - n) = b := by omega
    rw [hsum, hb] at h
    omega
  have heq_of_endpoint (n b : ℕ) (hn : 0 < n) (hnb : n ≤ b) (hb : f b = b) : f n = n := by
    exact le_antisymm (hle_of_endpoint n b hn hnb hb) (hge_id n hn)
  have hf3 : f 3 = 3 := by
    let m : ℕ := f 3
    have hm_ge : 3 ≤ m := by
      have hlt : f 2 < f 3 := by
        exact hfinc (by norm_num) (by norm_num) (by norm_num)
      omega
    have hf6 : f 6 = 2 * m := by
      have h := hfmn 2 3 (by norm_num) (by norm_num)
        (Nat.coprime_iff_isRelPrime.mp (by norm_num : Nat.Coprime 2 3))
      norm_num [hf2, m] at h
      exact h
    have hf5_lower : m + 2 ≤ f 5 := by
      simpa [m] using hslope 3 2 (by norm_num)
    have hf5_upper : f 5 + 1 ≤ 2 * m := by
      simpa [hf6] using hslope 5 1 (by norm_num)
    have hf10 : f 10 = 2 * f 5 := by
      have h := hfmn 2 5 (by norm_num) (by norm_num)
        (Nat.coprime_iff_isRelPrime.mp (by norm_num : Nat.Coprime 2 5))
      norm_num [hf2] at h
      exact h
    have hf10_upper : f 10 + 2 ≤ 4 * m := by
      rw [hf10]
      omega
    have hf9_upper : f 9 + 3 ≤ 4 * m := by
      have h : f 9 + 1 ≤ f 10 := by
        simpa using hslope 9 1 (by norm_num)
      omega
    have hf18 : f 18 = 2 * f 9 := by
      have h := hfmn 2 9 (by norm_num) (by norm_num)
        (Nat.coprime_iff_isRelPrime.mp (by norm_num : Nat.Coprime 2 9))
      norm_num [hf2] at h
      exact h
    have hf18_upper : f 18 + 6 ≤ 8 * m := by
      rw [hf18]
      omega
    have hf15_upper : f 15 + 9 ≤ 8 * m := by
      have h : f 15 + 3 ≤ f 18 := by
        simpa using hslope 15 3 (by norm_num)
      omega
    have hf15 : f 15 = m * f 5 := by
      have h := hfmn 3 5 (by norm_num) (by norm_num)
        (Nat.coprime_iff_isRelPrime.mp (by norm_num : Nat.Coprime 3 5))
      norm_num [m] at h
      exact h
    have hf15_lower : m * (m + 2) ≤ f 15 := by
      rw [hf15]
      exact Nat.mul_le_mul_left m hf5_lower
    have hpoly : m * (m + 2) + 9 ≤ 8 * m :=
      le_trans (Nat.add_le_add_right hf15_lower 9) hf15_upper
    have hpoly_int : (m : ℤ) * ((m : ℤ) + 2) + 9 ≤ 8 * (m : ℤ) := by
      exact_mod_cast hpoly
    have hm_ge_int : (3 : ℤ) ≤ m := by
      exact_mod_cast hm_ge
    have hm_le_int : (m : ℤ) ≤ 3 := by
      nlinarith [hpoly_int, hm_ge_int, sq_nonneg ((m : ℤ) - 3)]
    have hm_le : m ≤ 3 := by
      exact_mod_cast hm_le_int
    have hm : m = 3 := le_antisymm hm_le hm_ge
    simpa [m] using hm
  have hmul_two_odd (N : ℕ) (hNpos : 0 < N) (hNodd : Odd N) (hN : f N = N) :
      f (2 * N) = 2 * N := by
    have hcop : IsRelPrime 2 N :=
      Nat.coprime_iff_isRelPrime.mp (Nat.coprime_two_left.mpr hNodd)
    have h := hfmn 2 N (by norm_num) hNpos hcop
    simpa [hf2, hN] using h
  have hmain : ∀ n, 0 < n → f n = n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        intro hn
        by_cases h1 : n = 1
        · subst n
          exact hf1
        by_cases h2n : n = 2
        · subst n
          exact hf2
        by_cases h3n : n = 3
        · subst n
          exact hf3
        have hn4 : 4 ≤ n := by omega
        rcases Nat.even_or_odd n with hneven | hnodd
        · let N : ℕ := n - 1
          have hNpos : 0 < N := by
            dsimp [N]
            omega
          have hNlt : N < n := by
            dsimp [N]
            omega
          have hNle : n ≤ 2 * N := by
            dsimp [N]
            omega
          have hNodd : Odd N := by
            dsimp [N]
            rcases hneven with ⟨k, hk⟩
            use k - 1
            omega
          have hN : f N = N := ih N hNlt hNpos
          have hb : f (2 * N) = 2 * N := hmul_two_odd N hNpos hNodd hN
          exact heq_of_endpoint n (2 * N) hn hNle hb
        · let N : ℕ := n - 2
          have hNpos : 0 < N := by
            dsimp [N]
            omega
          have hNlt : N < n := by
            dsimp [N]
            omega
          have hNle : n ≤ 2 * N := by
            dsimp [N]
            omega
          have hNodd : Odd N := by
            dsimp [N]
            rcases hnodd with ⟨k, hk⟩
            use k - 1
            omega
          have hN : f N = N := ih N hNlt hNpos
          have hb : f (2 * N) = 2 * N := hmul_two_odd N hNpos hNodd hN
          exact heq_of_endpoint n (2 * N) hn hNle hb
  exact hmain
