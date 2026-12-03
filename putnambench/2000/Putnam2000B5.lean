import Mathlib

open Topology Filter Nat Set Function

private lemma putnam_2000_b5_xor_cancel (p q r : Prop) :
    Xor' (Xor' p q) (Xor' q r) ↔ Xor' p r := by
  by_cases hp : p <;> by_cases hq : q <;> by_cases hr : r <;> simp [Xor', hp, hq, hr]

private lemma putnam_2000_b5_power_rule
    (S : ℕ → Set ℤ)
    (hSdef : ∀ n, ∀ a, a ∈ S (n + 1) ↔ Xor' (a - 1 ∈ S n) (a ∈ S n)) :
    ∀ k n a, a ∈ S (n + 2 ^ k) ↔ Xor' (a - ((2 ^ k : ℕ) : ℤ) ∈ S n) (a ∈ S n) := by
  intro k
  induction k with
  | zero =>
      intro n a
      simpa using hSdef n a
  | succ k ih =>
      intro n a
      let d : ℕ := 2 ^ k
      have htime : n + 2 ^ (k + 1) = (n + d) + d := by
        simp [d]
        omega
      have hsub :
          (a - (d : ℤ)) - (d : ℤ) = a - ((2 ^ (k + 1) : ℕ) : ℤ) := by
        simp [d, pow_succ]
        ring
      have hstep :
          a ∈ S ((n + d) + d) ↔ Xor' (a - (d : ℤ) ∈ S (n + d)) (a ∈ S (n + d)) := by
        simpa [d] using ih (n + d) a
      have hleft :
          (a - (d : ℤ) ∈ S (n + d)) ↔
            Xor' ((a - (d : ℤ)) - (d : ℤ) ∈ S n) (a - (d : ℤ) ∈ S n) := by
        simpa [d] using ih n (a - (d : ℤ))
      have hright :
          (a ∈ S (n + d)) ↔ Xor' (a - (d : ℤ) ∈ S n) (a ∈ S n) := by
        simpa [d] using ih n a
      calc
        a ∈ S (n + 2 ^ (k + 1))
            ↔ a ∈ S ((n + d) + d) := by rw [htime]
        _ ↔ Xor' (a - (d : ℤ) ∈ S (n + d)) (a ∈ S (n + d)) := hstep
        _ ↔ Xor'
              (Xor' ((a - (d : ℤ)) - (d : ℤ) ∈ S n) (a - (d : ℤ) ∈ S n))
              (Xor' (a - (d : ℤ) ∈ S n) (a ∈ S n)) := by
            rw [hleft, hright]
        _ ↔ Xor' ((a - (d : ℤ)) - (d : ℤ) ∈ S n) (a ∈ S n) :=
            putnam_2000_b5_xor_cancel _ _ _
        _ ↔ Xor' (a - ((2 ^ (k + 1) : ℕ) : ℤ) ∈ S n) (a ∈ S n) := by
            rw [hsub]

private lemma putnam_2000_b5_le_two_pow (m : ℕ) : m ≤ 2 ^ m := by
  exact Nat.le_of_lt m.lt_two_pow_self

/--
Let $S_0$ be a finite set of positive integers. We define finite sets $S_1,S_2,\ldots$ of positive integers as follows: the integer $a$ is in $S_{n+1}$ if and only if exactly one of $a-1$ or $a$ is in $S_n$. Show that there exist infinitely many integers $N$ for which $S_N=S_0\cup\{N+a: a\in S_0\}$.
-/
theorem putnam_2000_b5
(S : ℕ → Set ℤ)
(hSfin : ∀ n, Set.Finite (S n))
(hSpos : ∀ n, ∀ s ∈ S n, s > 0)
(hSdef : ∀ n, ∀ a, a ∈ S (n + 1) ↔ Xor' (a - 1 ∈ S n) (a ∈ S n))
: (∀ n, ∃ N ≥ n, S N = S 0 ∪ {M : ℤ | M - N ∈ S 0}) :=
by
  classical
  intro n
  let F : Finset ℤ := (hSfin 0).toFinset
  let B : ℕ := F.sup Int.toNat
  let k : ℕ := max n B
  let N : ℕ := 2 ^ k
  have hkN : k ≤ N := by
    simpa [N] using putnam_2000_b5_le_two_pow k
  have hnN : n ≤ N := by
    exact (Nat.le_max_left n B).trans hkN
  refine ⟨N, hnN, ?_⟩
  ext M
  have hBN : B ≤ N := (Nat.le_max_right n B).trans hkN
  have hxor :
      M ∈ S N ↔ Xor' (M - (N : ℤ) ∈ S 0) (M ∈ S 0) := by
    simpa [N] using putnam_2000_b5_power_rule S hSdef k 0 M
  have hdisj : ¬(M ∈ S 0 ∧ M - (N : ℤ) ∈ S 0) := by
    rintro ⟨hM, hMN⟩
    have hMF : M ∈ F := by
      simpa [F] using ((hSfin 0).mem_toFinset).2 hM
    have hMB : Int.toNat M ≤ B := by
      simpa [B] using Finset.le_sup (s := F) (f := Int.toNat) hMF
    have hMN_nat : Int.toNat M ≤ N := hMB.trans hBN
    have hM_nonneg : 0 ≤ M := le_of_lt (hSpos 0 M hM)
    have hM_cast : ((Int.toNat M : ℤ) = M) := Int.toNat_of_nonneg hM_nonneg
    have hM_le_N : M ≤ (N : ℤ) := by
      have hcast : ((Int.toNat M : ℤ) ≤ (N : ℤ)) := by exact_mod_cast hMN_nat
      simpa [hM_cast] using hcast
    have hMN_pos : 0 < M - (N : ℤ) := hSpos 0 (M - (N : ℤ)) hMN
    omega
  have hxor_or :
      Xor' (M - (N : ℤ) ∈ S 0) (M ∈ S 0) ↔
        (M - (N : ℤ) ∈ S 0 ∨ M ∈ S 0) := by
    rw [xor_iff_or_and_not_and]
    constructor
    · intro h
      exact h.1
    · intro h
      exact ⟨h, by simpa [and_comm] using hdisj⟩
  calc
    M ∈ S N ↔ Xor' (M - (N : ℤ) ∈ S 0) (M ∈ S 0) := hxor
    _ ↔ M - (N : ℤ) ∈ S 0 ∨ M ∈ S 0 := hxor_or
    _ ↔ M ∈ S 0 ∪ {M : ℤ | M - N ∈ S 0} := by
      simp [or_comm]
