import Mathlib

open Filter Topology

private def putnam_1994_b4_u : ℤ√(2 : ℤ) := ⟨3, 2⟩

private def putnam_1994_b4_X (n : ℕ) : ℤ := (putnam_1994_b4_u ^ n).re

private def putnam_1994_b4_Y (n : ℕ) : ℤ := (putnam_1994_b4_u ^ n).im

private def putnam_1994_b4_matOf (z : ℤ√(2 : ℤ)) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![z.re, z.im; 2 * z.im, z.re]

private def putnam_1994_b4_B : Matrix (Fin 2) (Fin 2) ℤ := !![3, 2; 4, 3]

private lemma putnam_1994_b4_X_succ (n : ℕ) :
    putnam_1994_b4_X (n + 1) =
      3 * putnam_1994_b4_X n + 4 * putnam_1994_b4_Y n := by
  simp [putnam_1994_b4_X, putnam_1994_b4_Y, putnam_1994_b4_u, pow_succ, Zsqrtd.re_mul]
  ring

private lemma putnam_1994_b4_Y_succ (n : ℕ) :
    putnam_1994_b4_Y (n + 1) =
      2 * putnam_1994_b4_X n + 3 * putnam_1994_b4_Y n := by
  simp [putnam_1994_b4_X, putnam_1994_b4_Y, putnam_1994_b4_u, pow_succ, Zsqrtd.im_mul]
  ring

private lemma putnam_1994_b4_X_add (m n : ℕ) :
    putnam_1994_b4_X (m + n) =
      putnam_1994_b4_X m * putnam_1994_b4_X n +
        2 * putnam_1994_b4_Y m * putnam_1994_b4_Y n := by
  simp [putnam_1994_b4_X, putnam_1994_b4_Y, pow_add, Zsqrtd.re_mul]

private lemma putnam_1994_b4_Y_add (m n : ℕ) :
    putnam_1994_b4_Y (m + n) =
      putnam_1994_b4_X m * putnam_1994_b4_Y n +
        putnam_1994_b4_Y m * putnam_1994_b4_X n := by
  simp [putnam_1994_b4_X, putnam_1994_b4_Y, pow_add, Zsqrtd.im_mul]

private lemma putnam_1994_b4_pell (n : ℕ) :
    putnam_1994_b4_X n ^ 2 - 2 * putnam_1994_b4_Y n ^ 2 = 1 := by
  induction n with
  | zero => simp [putnam_1994_b4_X, putnam_1994_b4_Y]
  | succ n ih =>
      rw [putnam_1994_b4_X_succ, putnam_1994_b4_Y_succ]
      nlinarith

private lemma putnam_1994_b4_lower (n : ℕ) :
    1 ≤ putnam_1994_b4_X n ∧ (n : ℤ) ≤ putnam_1994_b4_Y n := by
  induction n with
  | zero => simp [putnam_1994_b4_X, putnam_1994_b4_Y]
  | succ n ih =>
      constructor
      · rw [putnam_1994_b4_X_succ]
        have hy0 : 0 ≤ putnam_1994_b4_Y n := le_trans (Int.natCast_nonneg n) ih.2
        nlinarith
      · rw [putnam_1994_b4_Y_succ]
        have hncast : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by norm_num
        nlinarith [ih.1, ih.2, hncast]

private lemma putnam_1994_b4_X_add_self_sub_one (m : ℕ) :
    putnam_1994_b4_X (m + m) - 1 = 4 * putnam_1994_b4_Y m ^ 2 := by
  rw [putnam_1994_b4_X_add]
  nlinarith [putnam_1994_b4_pell m]

private lemma putnam_1994_b4_Y_add_self (m : ℕ) :
    putnam_1994_b4_Y (m + m) = 2 * putnam_1994_b4_X m * putnam_1994_b4_Y m := by
  rw [putnam_1994_b4_Y_add]
  ring

private lemma putnam_1994_b4_X_two_mul_add_one_sub_one (m : ℕ) :
    putnam_1994_b4_X (2 * m + 1) - 1 =
      2 * (putnam_1994_b4_X m + 2 * putnam_1994_b4_Y m) ^ 2 := by
  have harg : 2 * m + 1 = m + (m + 1) := by omega
  rw [harg, putnam_1994_b4_X_add, putnam_1994_b4_X_succ, putnam_1994_b4_Y_succ]
  nlinarith [putnam_1994_b4_pell m]

private lemma putnam_1994_b4_Y_two_mul_add_one (m : ℕ) :
    putnam_1994_b4_Y (2 * m + 1) =
      2 * (putnam_1994_b4_X m + putnam_1994_b4_Y m) *
        (putnam_1994_b4_X m + 2 * putnam_1994_b4_Y m) := by
  have harg : 2 * m + 1 = m + (m + 1) := by omega
  rw [harg, putnam_1994_b4_Y_add, putnam_1994_b4_X_succ, putnam_1994_b4_Y_succ]
  ring

private lemma putnam_1994_b4_matOf_mul (z w : ℤ√(2 : ℤ)) :
    putnam_1994_b4_matOf (z * w) = putnam_1994_b4_matOf z * putnam_1994_b4_matOf w := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [putnam_1994_b4_matOf, Zsqrtd.re_mul, Zsqrtd.im_mul] <;> ring

private lemma putnam_1994_b4_matOf_one :
    putnam_1994_b4_matOf (1 : ℤ√(2 : ℤ)) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [putnam_1994_b4_matOf]

private lemma putnam_1994_b4_matOf_pow (n : ℕ) :
    putnam_1994_b4_matOf (putnam_1994_b4_u ^ n) = putnam_1994_b4_B ^ n := by
  induction n with
  | zero => simp [putnam_1994_b4_matOf_one]
  | succ n ih =>
      rw [pow_succ, pow_succ, putnam_1994_b4_matOf_mul, ih]
      simp [putnam_1994_b4_B, putnam_1994_b4_u, putnam_1994_b4_matOf]

private lemma putnam_1994_b4_B_pow (n : ℕ) :
    putnam_1994_b4_B ^ n =
      !![putnam_1994_b4_X n, putnam_1994_b4_Y n;
         2 * putnam_1994_b4_Y n, putnam_1994_b4_X n] := by
  rw [← putnam_1994_b4_matOf_pow n]
  simp [putnam_1994_b4_matOf, putnam_1994_b4_X, putnam_1994_b4_Y]

private lemma putnam_1994_b4_le_gcd4_of_dvd {a b c d k : ℤ} (hb : b ≠ 0)
    (ha : k ∣ a) (hbk : k ∣ b) (hc : k ∣ c) (hd : k ∣ d) :
    k ≤ (Int.gcd (Int.gcd (Int.gcd a b) c) d : ℤ) := by
  have hdiv₁ : k ∣ (Int.gcd a b : ℤ) := Int.dvd_coe_gcd ha hbk
  have hdiv₂ : k ∣ (Int.gcd (Int.gcd a b : ℤ) c : ℤ) := Int.dvd_coe_gcd hdiv₁ hc
  have hdiv₃ : k ∣ (Int.gcd (Int.gcd (Int.gcd a b : ℤ) c : ℤ) d : ℤ) :=
    Int.dvd_coe_gcd hdiv₂ hd
  have hg₁pos : 0 < Int.gcd a b := Int.gcd_pos_of_ne_zero_right a hb
  have hg₂pos : 0 < Int.gcd (Int.gcd a b : ℤ) c :=
    Int.gcd_pos_of_ne_zero_left c (by exact_mod_cast (ne_of_gt hg₁pos))
  have hg₃pos : 0 < Int.gcd (Int.gcd (Int.gcd a b : ℤ) c : ℤ) d :=
    Int.gcd_pos_of_ne_zero_left d (by exact_mod_cast (ne_of_gt hg₂pos))
  exact Int.le_of_dvd (by exact_mod_cast hg₃pos) hdiv₃

private lemma putnam_1994_b4_B_gcd_lower
    (matgcd : Matrix (Fin 2) (Fin 2) ℤ → ℤ)
    (hmatgcd : ∀ M,
      matgcd M = Int.gcd (Int.gcd (Int.gcd (M 0 0) (M 0 1)) (M 1 0)) (M 1 1))
    {n : ℕ} (hn : 1 ≤ n) :
    (n : ℤ) ≤ matgcd (putnam_1994_b4_B ^ n - 1) := by
  rw [hmatgcd, putnam_1994_b4_B_pow]
  simp [Matrix.one_fin_two]
  by_cases heven : Even n
  · rcases heven with ⟨m, hm⟩
    subst n
    have hmpos : 0 < m := by omega
    let k : ℤ := 2 * putnam_1994_b4_Y m
    have hlow := putnam_1994_b4_lower m
    have hk_lower : ((m + m : ℕ) : ℤ) ≤ k := by
      have hy := hlow.2
      dsimp [k]
      nlinarith
    have hy_pos : 0 < putnam_1994_b4_Y m := by
      exact lt_of_lt_of_le (by exact_mod_cast hmpos) hlow.2
    have hb_ne : putnam_1994_b4_Y (m + m) ≠ 0 := by
      rw [putnam_1994_b4_Y_add_self]
      nlinarith [hlow.1, hy_pos]
    have hle_gcd :
        k ≤ (Int.gcd
          (Int.gcd
            (Int.gcd (putnam_1994_b4_X (m + m) - 1) (putnam_1994_b4_Y (m + m)))
            (2 * putnam_1994_b4_Y (m + m)))
          (putnam_1994_b4_X (m + m) - 1) : ℤ) := by
      refine putnam_1994_b4_le_gcd4_of_dvd hb_ne ?_ ?_ ?_ ?_
      · dsimp [k]
        rw [putnam_1994_b4_X_add_self_sub_one]
        use 2 * putnam_1994_b4_Y m
        ring
      · dsimp [k]
        rw [putnam_1994_b4_Y_add_self]
        use putnam_1994_b4_X m
        ring
      · dsimp [k]
        rw [putnam_1994_b4_Y_add_self]
        use 2 * putnam_1994_b4_X m
        ring
      · dsimp [k]
        rw [putnam_1994_b4_X_add_self_sub_one]
        use 2 * putnam_1994_b4_Y m
        ring
    exact_mod_cast (le_trans hk_lower hle_gcd)
  · have hodd : Odd n := Nat.not_even_iff_odd.mp heven
    rcases hodd with ⟨m, hm⟩
    subst n
    let k : ℤ := 2 * (putnam_1994_b4_X m + 2 * putnam_1994_b4_Y m)
    have hlow := putnam_1994_b4_lower m
    have hk_lower : ((2 * m + 1 : ℕ) : ℤ) ≤ k := by
      have hx := hlow.1
      have hy := hlow.2
      dsimp [k]
      norm_num
      nlinarith
    have hb_ne : putnam_1994_b4_Y (2 * m + 1) ≠ 0 := by
      rw [putnam_1994_b4_Y_two_mul_add_one]
      have hx := hlow.1
      have hy0 : 0 ≤ putnam_1994_b4_Y m := le_trans (Int.natCast_nonneg m) hlow.2
      nlinarith
    have hle_gcd :
        k ≤ (Int.gcd
          (Int.gcd
            (Int.gcd (putnam_1994_b4_X (2 * m + 1) - 1)
              (putnam_1994_b4_Y (2 * m + 1)))
            (2 * putnam_1994_b4_Y (2 * m + 1)))
          (putnam_1994_b4_X (2 * m + 1) - 1) : ℤ) := by
      refine putnam_1994_b4_le_gcd4_of_dvd hb_ne ?_ ?_ ?_ ?_
      · dsimp [k]
        rw [putnam_1994_b4_X_two_mul_add_one_sub_one]
        use putnam_1994_b4_X m + 2 * putnam_1994_b4_Y m
        ring
      · dsimp [k]
        rw [putnam_1994_b4_Y_two_mul_add_one]
        use putnam_1994_b4_X m + putnam_1994_b4_Y m
        ring
      · dsimp [k]
        rw [putnam_1994_b4_Y_two_mul_add_one]
        use 2 * (putnam_1994_b4_X m + putnam_1994_b4_Y m)
        ring
      · dsimp [k]
        rw [putnam_1994_b4_X_two_mul_add_one_sub_one]
        use putnam_1994_b4_X m + 2 * putnam_1994_b4_Y m
        ring
    exact_mod_cast (le_trans hk_lower hle_gcd)

/--
For $n \geq 1$, let $d_n$ be the greatest common divisor of the entries of $A^n-I$, where $A=\begin{pmatrix} 3 & 2 \\ 4 & 3 \end{pmatrix}$ and $I=\begin{pmatrix} 1 & 0 \\ 0 & 1 \end{pmatrix}$. Show that $\lim_{n \to \infty} d_n=\infty$.
-/
theorem putnam_1994_b4
(matgcd : Matrix (Fin 2) (Fin 2) ℤ → ℤ)
(A : Matrix (Fin 2) (Fin 2) ℤ)
(d : ℕ → ℤ)
(hmatgcd : ∀ M, matgcd M = Int.gcd (Int.gcd (Int.gcd (M 0 0) (M 0 1)) (M 1 0)) (M 1 1))
(hA : A 0 0 = 3 ∧ A 0 1 = 2 ∧ A 1 0 = 4 ∧ A 1 1 = 3)
(hd : ∀ n ≥ 1, d n = matgcd (A ^ n - 1))
: Tendsto d atTop atTop :=
by
  have hAeq : A = putnam_1994_b4_B := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [putnam_1994_b4_B, hA.1, hA.2.1, hA.2.2.1, hA.2.2.2]
  have hd_lower : ∀ n : ℕ, 1 ≤ n → (n : ℤ) ≤ d n := by
    intro n hn
    rw [hd n hn, hAeq]
    exact putnam_1994_b4_B_gcd_lower matgcd hmatgcd hn
  rw [tendsto_atTop_atTop]
  intro b
  rcases exists_nat_ge b with ⟨N, hN⟩
  refine ⟨max 1 N, ?_⟩
  intro n hn
  have hn1 : 1 ≤ n := le_trans (le_max_left 1 N) hn
  have hNn : N ≤ n := le_trans (le_max_right 1 N) hn
  have hb_n : b ≤ (n : ℤ) := le_trans hN (by exact_mod_cast hNn)
  exact le_trans hb_n (hd_lower n hn1)
