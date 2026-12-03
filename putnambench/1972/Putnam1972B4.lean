import Mathlib

open EuclideanGeometry Filter Topology Set MeasureTheory Metric

private lemma putnam_1972_b4_pow_identity (n : ℕ) (hn : n > 1) (x : ℤ) :
    x * (-x ^ (n + 1)) ^ (n - 1) = (-1 : ℤ) ^ (n - 1) * (x ^ n) ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hsub : 2 + m - 1 = m + 1 := by omega
  rw [hsub]
  ring_nf

private lemma putnam_1972_b4_int_identity (n : ℕ) (hn : n > 1) (x : ℤ) :
    (x + x ^ (n + 2)) * (∑ k ∈ Finset.range (n - 1), (-x ^ (n + 1)) ^ k) +
      (-1 : ℤ) ^ (n - 1) * (x ^ n) ^ n = x := by
  let S : ℤ := ∑ k ∈ Finset.range (n - 1), (-x ^ (n + 1)) ^ k
  have hC : x + x ^ (n + 2) = x * (1 + x ^ (n + 1)) := by
    ring_nf
  have hgeom : (1 + x ^ (n + 1)) * S = 1 - (-x ^ (n + 1)) ^ (n - 1) := by
    calc
      (1 + x ^ (n + 1)) * S = S * (1 - (-x ^ (n + 1))) := by ring
      _ = 1 - (-x ^ (n + 1)) ^ (n - 1) := by
          simpa [S] using geom_sum_mul_neg (-x ^ (n + 1) : ℤ) (n - 1)
  calc
    (x + x ^ (n + 2)) * (∑ k ∈ Finset.range (n - 1), (-x ^ (n + 1)) ^ k) +
        (-1 : ℤ) ^ (n - 1) * (x ^ n) ^ n
        = x * ((1 + x ^ (n + 1)) * S) + (-1 : ℤ) ^ (n - 1) * (x ^ n) ^ n := by
            rw [hC]
            ring
    _ = x * (1 - (-x ^ (n + 1)) ^ (n - 1)) +
        (-1 : ℤ) ^ (n - 1) * (x ^ n) ^ n := by
            rw [hgeom]
    _ = x := by
            rw [mul_sub, mul_one, putnam_1972_b4_pow_identity n hn x]
            ring

/--
Let $n \geq 2$ be an integer. Show that there exists a polynomial $P(x,y,z)$ with integral coefficients such that $x \equiv P(x^n, x^{n+1}, x + x^{n+2})$.
-/
theorem putnam_1972_b4
(n : ℕ)
(hn : n > 1)
(vars : ℤ → ℤ → ℤ → (Fin 3 → ℤ))
(hvars : vars = fun a b c ↦ fun i ↦ ite (i = 0) a (ite (i = 1) b c))
: ∃ P : MvPolynomial (Fin 3) ℤ, ∀ x : ℤ, x = MvPolynomial.eval (vars (x^n) (x^(n+1)) (x + x^(n+2))) P :=
by
  let P : MvPolynomial (Fin 3) ℤ :=
    MvPolynomial.X 2 * (∑ k ∈ Finset.range (n - 1), (-(MvPolynomial.X 1)) ^ k) +
      MvPolynomial.C ((-1 : ℤ) ^ (n - 1)) * (MvPolynomial.X 0) ^ n
  refine ⟨P, ?_⟩
  intro x
  simpa [P, hvars] using (putnam_1972_b4_int_identity n hn x).symm
