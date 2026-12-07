import Mathlib

open MvPolynomial

namespace Putnam1976A2

noncomputable section

private abbrev R : Type := MvPolynomial (Fin 2) ℤ

private abbrev x : R := X 0

private abbrev y : R := X 1

private abbrev Ppoly : R := x ^ 2 * y + x * y ^ 2

private abbrev Qpoly : R := x ^ 2 + x * y + y ^ 2

private def K (n : ℕ) : R := (x + y) ^ n + (-x) ^ n + (-y) ^ n

private lemma root_s : (x + y) ^ 3 = Qpoly * (x + y) + Ppoly := by
  simp [x, y, Ppoly, Qpoly]
  ring_nf

private lemma root_neg_x : (-x) ^ 3 = Qpoly * (-x) + Ppoly := by
  simp [x, y, Ppoly, Qpoly]
  ring_nf

private lemma root_neg_y : (-y) ^ 3 = Qpoly * (-y) + Ppoly := by
  simp [x, y, Ppoly, Qpoly]
  ring_nf

private lemma pow_rec (r : R) (n : ℕ) (hroot : r ^ 3 = Qpoly * r + Ppoly) :
    r ^ (n + 3) = Qpoly * r ^ (n + 1) + Ppoly * r ^ n := by
  calc
    r ^ (n + 3) = r ^ (3 + n) := by rw [Nat.add_comm]
    _ = r ^ 3 * r ^ n := by rw [pow_add]
    _ = (Qpoly * r + Ppoly) * r ^ n := by rw [hroot]
    _ = Qpoly * r ^ (n + 1) + Ppoly * r ^ n := by
      rw [add_mul, mul_assoc, ← pow_succ']

private lemma K_rec (n : ℕ) : K (n + 3) = Qpoly * K (n + 1) + Ppoly * K n := by
  simp only [K]
  rw [pow_rec (x + y) n root_s, pow_rec (-x) n root_neg_x, pow_rec (-y) n root_neg_y]
  ring

private lemma K_mem (n : ℕ) :
    ∃ A : MvPolynomial (Fin 2) ℤ, K n = aeval ![Ppoly, Qpoly] A := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      match n with
      | 0 =>
          refine ⟨C 3, ?_⟩
          rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_C]
          norm_num [K]
      | 1 =>
          refine ⟨0, ?_⟩
          simp [K, x, y]
      | 2 =>
          refine ⟨C 2 * X 1, ?_⟩
          rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C,
            MvPolynomial.eval₂_X]
          simp [K, x, y, Ppoly, Qpoly]
          ring_nf
      | m + 3 =>
          rcases ih (m + 1) (by omega) with ⟨A1, hA1⟩
          rcases ih m (by omega) with ⟨A0, hA0⟩
          refine ⟨X 1 * A1 + X 0 * A0, ?_⟩
          calc
            K (m + 3) = Qpoly * K (m + 1) + Ppoly * K m := K_rec m
            _ = Qpoly * aeval ![Ppoly, Qpoly] A1
                + Ppoly * aeval ![Ppoly, Qpoly] A0 := by
              rw [hA1, hA0]
            _ = aeval ![Ppoly, Qpoly] (X 1 * A1 + X 0 * A0) := by simp [mul_comm]

end

end Putnam1976A2

/--
Let $P(x, y) = x^2y + xy^2$, $Q(x, y) = x^2 + xy + y^2$, $F_n(x, y) = (x + y)^n - x^n - y^n$, and $G_n(x, y) = (x + y)^n + x^n + y^n$. Prove that for all positive integers $n$, either $F_n$ or $G_n$ can be represented as a polynomial in $P$ and $Q$ with integer coefficients.
-/
theorem putnam_1976_a2
    (P Q : MvPolynomial (Fin 2) ℤ)
    (hP : P = X 0 ^ 2 * X 1 + X 0 * X 1 ^ 2)
    (hQ : Q = X 0 ^ 2 + X 0 * X 1 + X 1 ^ 2)
    (F G : ℕ → MvPolynomial (Fin 2) ℤ)
    (hF : ∀ n, F n = (X 0 + X 1) ^ n - X 0 ^ n - X 1 ^ n)
    (hG : ∀ n, G n = (X 0 + X 1) ^ n + X 0 ^ n + X 1 ^ n)
    (n : ℕ)
    (hn : 0 < n) :
    ∃ A : MvPolynomial (Fin 2) ℤ,
      F n = aeval ![P, Q] A ∨
      G n = aeval ![P, Q] A :=
  by
  subst P
  subst Q
  rcases Nat.eq_zero_or_pos n with rfl | _
  · omega
  rcases Putnam1976A2.K_mem n with ⟨A, hA⟩
  have hA' :
      Putnam1976A2.K n =
        aeval ![X 0 ^ 2 * X 1 + X 0 * X 1 ^ 2,
          X 0 ^ 2 + X 0 * X 1 + X 1 ^ 2] A := by
    simpa [Putnam1976A2.Ppoly, Putnam1976A2.Qpoly, Putnam1976A2.x,
      Putnam1976A2.y] using hA
  refine ⟨A, ?_⟩
  rcases Nat.even_or_odd n with hn_even | hn_odd
  · right
    calc
      G n = (X 0 + X 1) ^ n + X 0 ^ n + X 1 ^ n := hG n
      _ = Putnam1976A2.K n := by
        simp [Putnam1976A2.K, Putnam1976A2.x, Putnam1976A2.y, hn_even.neg_pow]
      _ = aeval ![X 0 ^ 2 * X 1 + X 0 * X 1 ^ 2,
            X 0 ^ 2 + X 0 * X 1 + X 1 ^ 2] A := hA'
  · left
    calc
      F n = (X 0 + X 1) ^ n - X 0 ^ n - X 1 ^ n := hF n
      _ = Putnam1976A2.K n := by
        simp [Putnam1976A2.K, Putnam1976A2.x, Putnam1976A2.y, hn_odd.neg_pow]
        ring
      _ = aeval ![X 0 ^ 2 * X 1 + X 0 * X 1 ^ 2,
            X 0 ^ 2 + X 0 * X 1 + X 1 ^ 2] A := hA'
