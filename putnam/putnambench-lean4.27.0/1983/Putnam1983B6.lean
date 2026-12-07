import Mathlib

open Polynomial

namespace Putnam1983B6

private noncomputable def pq : ℕ → Polynomial ℤ × Polynomial ℤ
| 0 => (0, Polynomial.X)
| n + 1 =>
    let r := pq n
    (r.1 + Polynomial.X ^ (2 ^ n) * r.2,
     r.2 - Polynomial.X ^ (2 ^ n) * r.1)

private noncomputable def P (n : ℕ) : Polynomial ℤ := (pq n).1
private noncomputable def Q (n : ℕ) : Polynomial ℤ := (pq n).2

private lemma P_zero : P 0 = 0 := rfl
private lemma Q_zero : Q 0 = Polynomial.X := rfl

private lemma P_succ (n : ℕ) :
    P (n + 1) = P n + Polynomial.X ^ (2 ^ n) * Q n := by
  simp [P, Q, pq]

private lemma Q_succ (n : ℕ) :
    Q (n + 1) = Q n - Polynomial.X ^ (2 ^ n) * P n := by
  simp [P, Q, pq]

private lemma even_power_sum_succ (z : ℂ) (n : ℕ) :
    (∑ i ∈ Finset.range (2 ^ (n + 1)), z ^ (2 * (i + 1))) =
      (∑ i ∈ Finset.range (2 ^ n), z ^ (2 * (i + 1))) *
        (1 + (z ^ (2 ^ n)) ^ 2) := by
  let N := 2 ^ n
  have hpow : 2 ^ (n + 1) = N + N := by
    dsimp [N]
    rw [Nat.pow_succ]
    omega
  rw [hpow, Finset.sum_range_add]
  have hshift :
      (∑ x ∈ Finset.range N, z ^ (2 * (N + x + 1))) =
        (∑ x ∈ Finset.range N, z ^ (2 * (x + 1))) * (z ^ N) ^ 2 := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    have hzN : (z ^ N) ^ 2 = z ^ (2 * N) := by
      rw [← pow_mul]
      congr 1
      omega
    rw [hzN, ← pow_add]
    congr 1
    omega
  rw [hshift]
  ring

private lemma eval_sq (z : ℂ) : ∀ n : ℕ,
    (Polynomial.aeval z (P n)) ^ 2 + (Polynomial.aeval z (Q n)) ^ 2 =
      ∑ i ∈ Finset.range (2 ^ n), z ^ (2 * (i + 1)) := by
  intro n
  induction n with
  | zero =>
      simp [P_zero, Q_zero]
  | succ n ih =>
      rw [P_succ, Q_succ]
      simp only [map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X]
      rw [even_power_sum_succ z n, ← ih]
      ring

private lemma sq_ne_one_of_root {n : ℕ} (npos : n > 0) {α : ℂ}
    (hroot : α ^ (2 ^ n + 1) = 1) (hne : α ≠ 1) : α ^ 2 ≠ 1 := by
  intro hsq
  have hαN : α ^ (2 ^ n) = 1 := by
    rcases n with _ | k
    · omega
    · calc
        α ^ (2 ^ (k + 1)) = α ^ (2 * 2 ^ k) := by
          rw [Nat.pow_succ]
          ring_nf
        _ = (α ^ 2) ^ (2 ^ k) := by rw [pow_mul]
        _ = 1 := by simp [hsq]
  have hsucc : α ^ (2 ^ n) * α = 1 := by
    simpa [pow_succ] using hroot
  have hα1 : α = 1 := by
    simpa [hαN] using hsucc
  exact hne hα1

private lemma even_power_sum_root {n : ℕ} (npos : n > 0) {α : ℂ}
    (hroot : α ^ (2 ^ n + 1) = 1) (hne : α ≠ 1) :
    (∑ i ∈ Finset.range (2 ^ n), α ^ (2 * (i + 1))) = -1 := by
  let β : ℂ := α ^ 2
  let N : ℕ := 2 ^ n
  have hβpow : β ^ (N + 1) = 1 := by
    dsimp [β, N]
    calc
      (α ^ 2) ^ (2 ^ n + 1) = α ^ (2 * (2 ^ n + 1)) := by rw [pow_mul]
      _ = α ^ ((2 ^ n + 1) * 2) := by
        congr 1
        omega
      _ = (α ^ (2 ^ n + 1)) ^ 2 := by rw [pow_mul]
      _ = 1 := by simp [hroot]
  have hβne : β ≠ 1 := by
    dsimp [β]
    exact sq_ne_one_of_root npos hroot hne
  have hsum0 : (∑ j ∈ Finset.range (N + 1), β ^ j) = 0 := by
    have hgeom := geom_sum_mul β (N + 1)
    rw [hβpow, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hβne)
  have hS : (∑ j ∈ Finset.range N, β ^ (j + 1)) + 1 = 0 := by
    have hsplit := Finset.sum_range_succ' (fun j : ℕ => β ^ j) N
    rw [hsplit] at hsum0
    simpa using hsum0
  have htarget : (∑ j ∈ Finset.range N, β ^ (j + 1)) = -1 := by
    calc
      (∑ j ∈ Finset.range N, β ^ (j + 1)) =
          (∑ j ∈ Finset.range N, β ^ (j + 1)) + 1 - 1 := by ring
      _ = -1 := by rw [hS]; ring
  calc
    (∑ i ∈ Finset.range (2 ^ n), α ^ (2 * (i + 1))) =
        ∑ i ∈ Finset.range N, β ^ (i + 1) := by
          dsimp [N, β]
          apply Finset.sum_congr rfl
          intro i _
          rw [pow_mul]
    _ = -1 := htarget

end Putnam1983B6

/--
Let $n$ be a positive integer and let $\alpha \neq 1$ be a complex $(2n + 1)\textsuperscript{th}$ root of unity. Prove that there always exist polynomials $p(x)$, $q(x)$ with integer coefficients such that $p(\alpha)^2 + q(\alpha)^2 = -1$.
-/
theorem putnam_1983_b6
(n : ℕ)
(npos : n > 0)
(α : ℂ)
(hα : α ^ (2 ^ n + 1) - 1 = 0 ∧ α ≠ 1)
: (∃ p q : Polynomial ℤ, (aeval α p) ^ 2 + (aeval α q) ^ 2 = -1) :=
by
  refine ⟨Putnam1983B6.P n, Putnam1983B6.Q n, ?_⟩
  have hroot : α ^ (2 ^ n + 1) = 1 := sub_eq_zero.mp hα.1
  rw [Putnam1983B6.eval_sq]
  exact Putnam1983B6.even_power_sum_root npos hroot hα.2
