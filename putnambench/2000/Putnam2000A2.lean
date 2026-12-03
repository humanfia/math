import Mathlib

open Topology Filter

/--
Prove that there exist infinitely many integers $n$ such that $n,n+1,n+2$ are each the sum of the squares of two integers.
-/
theorem putnam_2000_a2 :
  ∀ n : ℕ,
    ∃ N : ℤ,
      ∃ i : Fin 6 → ℕ,
        N > n ∧
        N = (i 0)^2 + (i 1)^2 ∧
        N + 1 = (i 2)^2 + (i 3)^2 ∧
        N + 2 = (i 4)^2 + (i 5)^2 :=
  by
  intro n
  let k : ℕ := n + 1
  let m : ℕ := 2 * k * (k + 1)
  let r : ℕ := 2 * k + 1
  refine ⟨(m : ℤ)^2, ![m, 0, m, 1, m - 1, r], ?_⟩
  constructor
  · norm_num [m, k]
    nlinarith [sq_nonneg ((n : ℤ) + 1)]
  · constructor
    · simp
    constructor
    · simp
    · simp [m, r, k]
      ring_nf
