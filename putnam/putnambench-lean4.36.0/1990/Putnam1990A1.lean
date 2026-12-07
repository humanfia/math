import Mathlib

open Filter Topology Nat

abbrev putnam_1990_a1_solution : (ℕ → ℤ) × (ℕ → ℤ) :=
  (fun n : ℕ => (Nat.factorial n : ℤ), fun n : ℕ => (2 : ℤ) ^ n)
-- (fun n : ℕ => (n)!, fun n : ℕ => 2 ^ n)
/--
Let $T_0=2,T_1=3,T_2=6$, and for $n \geq 3$, $T_n=(n+4)T_{n-1}-4nT_{n-2}+(4n-8)T_{n-3}$. The first few terms are $2,3,6,14,40,152,784,5168,40576$. Find, with proof, a formula for $T_n$ of the form $T_n=A_n+B_n$, where $\{A_n\}$ and $\{B_n\}$ are well-known sequences.
-/
theorem putnam_1990_a1
    (T : ℕ → ℤ)
    (hT012 : T 0 = 2 ∧ T 1 = 3 ∧ T 2 = 6)
    (hTn : ∀ n, T (n + 3) = (n + 7) * T (n + 2) - 4 * (n + 3) * T (n + 1) + (4 * n + 4) * T n) :
    T = putnam_1990_a1_solution.1 + putnam_1990_a1_solution.2 :=
  by
  let S : ℕ → ℤ := fun n => (Nat.factorial n : ℤ) + (2 : ℤ) ^ n
  have hSrec : ∀ n, S (n + 3) =
      (n + 7) * S (n + 2) - 4 * (n + 3) * S (n + 1) + (4 * n + 4) * S n := by
    intro n
    dsimp [S]
    norm_num [Nat.factorial_succ]
    ring
  have hT_eq_S : ∀ n, T n = S n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        match n with
        | 0 =>
            dsimp [S]
            exact hT012.1
        | 1 =>
            dsimp [S]
            exact hT012.2.1
        | 2 =>
            dsimp [S]
            exact hT012.2.2
        | m + 3 =>
            have h0 : T m = S m := ih m (by omega)
            have h1 : T (m + 1) = S (m + 1) := ih (m + 1) (by omega)
            have h2 : T (m + 2) = S (m + 2) := ih (m + 2) (by omega)
            rw [hTn m, h0, h1, h2]
            exact (hSrec m).symm
  funext n
  simpa [putnam_1990_a1_solution, S] using hT_eq_S n
