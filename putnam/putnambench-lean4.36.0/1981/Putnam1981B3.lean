import Mathlib

open Topology Filter Set Polynomial Function

private lemma putnam_1981_b3_int_dvd_of_nat_dvd {p k : ℕ}
    (h : p ∣ k^2 + 3) : (p : ℤ) ∣ (k : ℤ)^2 + 3 := by
  exact_mod_cast h

private lemma putnam_1981_b3_large (n : ℕ) :
    let t := n + 1
    let x := t^2 + t + 2
    let m := x^2 + x + 3
    n < m := by
  intro t x m
  dsimp [m, x, t]
  nlinarith [Nat.zero_le n]

private lemma putnam_1981_b3_sq_lt_m (t y : ℕ)
    (hy : y ≤ t^2 + t + 2) :
    let x := t^2 + t + 2
    let m := x^2 + x + 3
    y^2 < m := by
  intro x m
  dsimp [m, x]
  nlinarith [Nat.zero_le y]

private lemma putnam_1981_b3_factor (t : ℕ) :
    let x := t^2 + t + 2
    let m := x^2 + x + 3
    m^2 + 3 = (x^2 + 3) * ((t^2 + 3) * ((t + 1)^2 + 3)) := by
  intro x m
  dsimp [m, x]
  ring

/--
Prove that, for infinitely many positive integers $n$, all primes $p$ that divide $n^2 + 3$ also divide $k^2 + 3$ for some integer $k$ such that $k^2 < n$.
-/
theorem putnam_1981_b3
    (P : ℕ → Prop)
    (hP : ∀ n, P n ↔
      ∀ p : ℕ, (Nat.Prime p ∧ p ∣ n^2 + 3) →
        ∃ k : ℕ, (p : ℤ) ∣ (k : ℤ)^2 + 3 ∧ k^2 < n) :
    ∀ n : ℕ, ∃ m : ℕ, (m : ℤ) > n ∧ P m :=
  by
  intro n
  let t := n + 1
  let x := t^2 + t + 2
  let m := x^2 + x + 3
  refine ⟨m, ?_, ?_⟩
  · exact_mod_cast (putnam_1981_b3_large n)
  · rw [hP m]
    intro p hp
    rcases hp with ⟨hpprime, hpdvd⟩
    rw [putnam_1981_b3_factor t] at hpdvd
    rcases hpprime.dvd_mul.mp hpdvd with hx | hrest
    · refine ⟨x, putnam_1981_b3_int_dvd_of_nat_dvd hx, ?_⟩
      exact putnam_1981_b3_sq_lt_m t x (by simp [x])
    rcases hpprime.dvd_mul.mp hrest with ht | htsucc
    · refine ⟨t, putnam_1981_b3_int_dvd_of_nat_dvd ht, ?_⟩
      exact putnam_1981_b3_sq_lt_m t t (by nlinarith [Nat.zero_le t])
    · refine ⟨t + 1, putnam_1981_b3_int_dvd_of_nat_dvd htsucc, ?_⟩
      exact putnam_1981_b3_sq_lt_m t (t + 1) (by nlinarith [Nat.zero_le t])
