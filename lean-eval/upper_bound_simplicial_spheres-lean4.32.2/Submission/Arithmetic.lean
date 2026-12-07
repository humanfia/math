import ChallengeDeps

open BigOperators

namespace Submission.Arithmetic

lemma coeff_invOneSubPow_eq_multichoose (a r : ℕ) :
    PowerSeries.coeff r (PowerSeries.invOneSubPow ℤ a).val =
      (a.multichoose r : ℤ) := by
  cases a with
  | zero =>
      cases r with
      | zero => simp [PowerSeries.invOneSubPow_zero]
      | succ r =>
          simp [PowerSeries.invOneSubPow_zero, Nat.multichoose_zero_succ]
  | succ a =>
      rw [PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose]
      simp only [PowerSeries.coeff_mk]
      norm_cast
      rw [Nat.multichoose_eq]
      have htop : a + 1 + r - 1 = a + r := by omega
      rw [htop]
      exact Nat.choose_symm_add (a := a) (b := r)

/-- Chu--Vandermonde convolution in its multichoose form. -/
lemma sum_range_multichoose_mul (a b r : ℕ) :
    (∑ i ∈ Finset.range (r + 1),
        a.multichoose i * b.multichoose (r - i)) =
      (a + b).multichoose r := by
  have h := congrArg
    (fun u : (PowerSeries ℤ)ˣ => PowerSeries.coeff r u.val)
    (PowerSeries.invOneSubPow_add ℤ a b)
  simp only [Units.val_mul, PowerSeries.coeff_mul,
    coeff_invOneSubPow_eq_multichoose,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  norm_cast at h
  exact h.symm

/-- The degree-two binomial transform of the complete graph is the
degree-two multichoose coefficient on the codimension. -/
lemma choose_two_transform (d n : ℕ) (hd : 1 ≤ d) (hdn : d ≤ n) :
    (d.choose 2 : ℤ) - (d - 1 : ℕ) * n + (n.choose 2 : ℤ) =
      ((n - d).multichoose 2 : ℤ) := by
  have htop : n - d + 2 - 1 = n - d + 1 := by omega
  have hcodim :
      ((n - d + 1 : ℕ) : ℚ) = (n : ℚ) - d + 1 := by
    rw [Nat.cast_add, Nat.cast_sub hdn]
    norm_num
  have hq :
      (d.choose 2 : ℚ) - (d - 1 : ℕ) * n + (n.choose 2 : ℚ) =
        ((n - d).multichoose 2 : ℚ) := by
    rw [Nat.cast_choose_two, Nat.cast_choose_two, Nat.multichoose_eq, htop,
      Nat.cast_choose_two, Nat.cast_sub hd, hcodim]
    ring
  exact_mod_cast hq

/-- Alternating partial sums, in the recursive form convenient for
Euler--Poincaré rank calculations. -/
def alternatingPrefix (C : ℕ → ℤ) : ℕ → ℤ
  | 0 => C 0
  | q + 1 => alternatingPrefix C q + (-1 : ℤ) ^ (q + 1) * C (q + 1)

lemma alternatingPrefix_eq_sum (C : ℕ → ℤ) (q : ℕ) :
    alternatingPrefix C q =
      ∑ p ∈ Finset.range (q + 1), (-1 : ℤ) ^ p * C p := by
  induction q with
  | zero =>
      simp [alternatingPrefix]
  | succ q ih =>
      rw [alternatingPrefix, ih]
      simp only [Finset.sum_range_succ]

/-- In an exact finite rank complex, the alternating partial sum through an
interior term is the zeroth homology rank plus the signed rank of the next
boundary. -/
lemma alternatingPrefix_eq_homology_add_boundary
    (C R : ℕ → ℤ) (H : ℤ)
    (hzero : C 0 = H + R 0)
    {q : ℕ}
    (hmiddle : ∀ p, p < q → C (p + 1) = R p + R (p + 1)) :
    alternatingPrefix C q = H + (-1 : ℤ) ^ q * R q := by
  induction q with
  | zero =>
      simpa [alternatingPrefix] using hzero
  | succ q ih =>
      rw [alternatingPrefix, ih (fun p hp => hmiddle p (by omega)),
        hmiddle q (by omega), pow_succ]
      ring

/-- Closing the preceding rank recurrence with an injective top
differential gives the usual Euler--Poincaré identity. -/
lemma alternatingPrefix_eq_homology_of_exact
    (C R : ℕ → ℤ) (H : ℤ)
    (hzero : C 0 = H + R 0)
    {q : ℕ} (hq : 0 < q)
    (hmiddle : ∀ p, p + 1 < q →
      C (p + 1) = R p + R (p + 1))
    (htop : C q = R (q - 1)) :
    alternatingPrefix C q = H := by
  cases q with
  | zero => omega
  | succ q =>
      have hprev :=
        alternatingPrefix_eq_homology_add_boundary C R H hzero
          (q := q) (fun p hp => hmiddle p (by omega))
      have htop' : C (q + 1) = R q := by
        simpa using htop
      rw [alternatingPrefix, hprev, htop', pow_succ]
      ring

end Submission.Arithmetic
