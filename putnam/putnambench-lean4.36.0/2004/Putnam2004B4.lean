import Mathlib

open Nat Topology Filter

abbrev putnam_2004_b4_solution : ℕ → ℂ → ℂ := fun n z ↦ z + n
/--
Let $n$ be a positive integer, $n \ge 2$, and put $\theta = 2 \pi / n$. Define points $P_k = (k,0)$ in the $xy$-plane, for $k = 1, 2, \dots, n$. Let $R_k$ be the map that rotates the plane counterclockwise by the angle $\theta$ about the point $P_k$. Let $R$ denote the map obtained by applying, in order, $R_1$, then $R_2, \dots$, then $R_n$. For an arbitrary point $(x,y)$, find, and simplify, the coordinates of $R(x,y)$.
-/
theorem putnam_2004_b4
(n : ℕ)
(nge2 : n ≥ 2)
(R Rk : ℕ → ℂ → ℂ)
(hR : R 0 = id ∧ ∀ k : ℕ, R (k + 1) = Rk (k + 1) ∘ R k)
(hRk : Rk = fun (k : ℕ) (Q : ℂ) ↦ k + Complex.exp (Complex.I * 2 * Real.pi / n) * (Q - k))
: (R n = putnam_2004_b4_solution n) :=
by
  let w : ℂ := Complex.exp (Complex.I * 2 * Real.pi / n)
  have hn0 : n ≠ 0 := by omega
  have hprim : IsPrimitiveRoot w n := by
    dsimp [w]
    convert Complex.isPrimitiveRoot_exp n hn0 using 1
    ring_nf
  have hR_formula :
      ∀ m : ℕ,
        R m = fun Q : ℂ =>
          w ^ m * Q + (m : ℂ) - w * (∑ i ∈ Finset.range m, w ^ i) := by
    intro m
    induction m with
    | zero =>
        ext Q
        simp [hR.1]
    | succ m ih =>
        ext Q
        simp only [Nat.cast_add, Nat.cast_one]
        calc
          R (m + 1) Q = Rk (m + 1) (R m Q) := by
            have h := congrArg (fun f : ℂ → ℂ => f Q) (hR.2 m)
            simpa [Function.comp_apply] using h
          _ = ((m : ℂ) + 1) + w * (R m Q - ((m : ℂ) + 1)) := by
            have h := congrArg (fun f : ℕ → ℂ → ℂ => f (m + 1) (R m Q)) hRk
            simpa [w, Nat.cast_add, Nat.cast_one] using h
          _ = ((m : ℂ) + 1) + w *
              ((w ^ m * Q + (m : ℂ) - w * (∑ i ∈ Finset.range m, w ^ i)) -
                ((m : ℂ) + 1)) := by
            rw [ih]
          _ = w ^ (m + 1) * Q + ((m : ℂ) + 1) -
              w * (∑ i ∈ Finset.range (m + 1), w ^ i) := by
            rw [geom_sum_succ (x := w) (n := m), pow_succ]
            ring_nf
  ext Q
  rw [hR_formula n, hprim.pow_eq_one, hprim.geom_sum_eq_zero (by omega)]
  ring_nf
