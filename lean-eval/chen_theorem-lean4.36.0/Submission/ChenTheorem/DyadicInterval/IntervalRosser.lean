import Submission.ChenTheorem.DyadicInterval.ShiftedPrimeSums
import Submission.ChenTheorem.Lemma9.LinearSieve.MiddlePrimeErrors

set_option autoImplicit true

open Finset
open scoped Classical

namespace Chen.LinearSieve

/-!
# Finite Rosser bounds on a shifted-prime interval

These bounds are obtained by subtracting the already-proved prefix bounds at
the two endpoints.  Keeping both the lower and upper Rosser polynomials is
essential: replacing either endpoint by an unstructured estimate would lose
the main term at dyadic scale.
-/

theorem primeShiftInterval_rosser_bounds
    (h : ℕ) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) (hodd : ∀ p ∈ P, 2 < p)
    (hcop : h.Coprime (∏ p ∈ P, p))
    (z : ℕ) (hz : ∀ p ∈ P, p < z) (D : ℝ) (hD : 1 < D)
    (Q : ℕ) (hDQ : D ≤ Q) :
    (b : ℝ) * rosserEval P primeDensity z false D -
          ((a - 1 : ℕ) : ℝ) * rosserEval P primeDensity z true D -
          (∑ d ∈ Icc 1 Q,
            BombieriVinogradov.reducedThetaError b d (negativeResidue h d)) -
          (∑ d ∈ Icc 1 Q,
            BombieriVinogradov.reducedThetaError (a - 1) d (negativeResidue h d)) ≤
        primeShiftIntervalSiftedSum h a b P ∧
      primeShiftIntervalSiftedSum h a b P ≤
        (b : ℝ) * rosserEval P primeDensity z true D -
          ((a - 1 : ℕ) : ℝ) * rosserEval P primeDensity z false D +
          (∑ d ∈ Icc 1 Q,
            BombieriVinogradov.reducedThetaError b d (negativeResidue h d)) +
          (∑ d ∈ Icc 1 Q,
            BombieriVinogradov.reducedThetaError (a - 1) d (negativeResidue h d)) := by
  obtain ⟨hbLower, hbUpper⟩ :=
    primeShift_rosser_bounds h b P hP hodd hcop z hz D hD Q hDQ
  obtain ⟨haLower, haUpper⟩ :=
    primeShift_rosser_bounds h (a - 1) P hP hodd hcop z hz D hD Q hDQ
  rw [primeShiftIntervalSiftedSum_eq_sub h ha hab P]
  constructor <;> linarith

theorem primeShiftIntervalSubsequence_rosser_bounds
    (h : ℕ) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (k : ℕ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) (hodd : ∀ p ∈ P, 2 < p)
    (hkpos : 0 < k) (hcop : h.Coprime ((∏ p ∈ P, p) * k))
    (hkcop : k.Coprime (∏ p ∈ P, p))
    (z : ℕ) (hz : ∀ p ∈ P, p < z) (D : ℝ) (hD : 1 < D)
    (Q : ℕ) (hDQ : D ≤ Q) :
    ((b : ℝ) / Nat.totient k) * rosserEval P primeDensity z false D -
          (((a - 1 : ℕ) : ℝ) / Nat.totient k) *
            rosserEval P primeDensity z true D -
          (∑ d ∈ (∏ p ∈ P, p).divisors with d ≤ Q,
            BombieriVinogradov.reducedThetaError b (d * k)
              (negativeResidue h (d * k))) -
          (∑ d ∈ (∏ p ∈ P, p).divisors with d ≤ Q,
            BombieriVinogradov.reducedThetaError (a - 1) (d * k)
              (negativeResidue h (d * k))) ≤
        primeShiftIntervalSiftedSumAt h a b k P ∧
      primeShiftIntervalSiftedSumAt h a b k P ≤
        ((b : ℝ) / Nat.totient k) * rosserEval P primeDensity z true D -
          (((a - 1 : ℕ) : ℝ) / Nat.totient k) *
            rosserEval P primeDensity z false D +
          (∑ d ∈ (∏ p ∈ P, p).divisors with d ≤ Q,
            BombieriVinogradov.reducedThetaError b (d * k)
              (negativeResidue h (d * k))) +
          (∑ d ∈ (∏ p ∈ P, p).divisors with d ≤ Q,
            BombieriVinogradov.reducedThetaError (a - 1) (d * k)
              (negativeResidue h (d * k))) := by
  obtain ⟨hbLower, hbUpper⟩ :=
    primeShiftSubsequence_rosser_bounds h b k P hP hodd hkpos hcop hkcop
      z hz D hD Q hDQ
  obtain ⟨haLower, haUpper⟩ :=
    primeShiftSubsequence_rosser_bounds h (a - 1) k P hP hodd hkpos hcop hkcop
      z hz D hD Q hDQ
  rw [primeShiftIntervalSiftedSumAt_eq_sub h ha hab k P]
  constructor <;> linarith

/-- The logarithmically weighted interval count minus one half of its
middle-prime correction. -/
noncomputable def primeShiftIntervalWeightedSum
    (h a b : ℕ) (P K : Finset ℕ) : ℝ :=
  primeShiftIntervalSiftedSum h a b P -
    (1 / 2) * ∑ k ∈ K, primeShiftIntervalSiftedSumAt h a b k P

/-- A finite interval version of the shifted Richert input.  Both endpoint
errors retain multiplicity one after summing the middle-prime subsequences. -/
theorem primeShiftInterval_weighted_rosser_lower
    (h : ℕ) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (P K : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) (hodd : ∀ p ∈ P, 2 < p)
    (hK : ∀ k ∈ K, Nat.Prime k) (hsep : ∀ p ∈ P, ∀ k ∈ K, p < k)
    (hcopP : h.Coprime (∏ p ∈ P, p)) (hcopK : ∀ k ∈ K, h.Coprime k)
    (z : ℕ) (hz : ∀ p ∈ P, p < z)
    (Q : ℕ) (D : ℝ) (hD : 1 < D) (hDQ : D ≤ Q)
    (DAt : ℕ → ℝ) (hDAt : ∀ k ∈ K, 1 < DAt k)
    (hDAtQ : ∀ k ∈ K, DAt k ≤ (Q / k : ℕ)) :
    (b : ℝ) * rosserEval P primeDensity z false D -
        ((a - 1 : ℕ) : ℝ) * rosserEval P primeDensity z true D -
        (1 / 2) * (∑ k ∈ K,
          (((b : ℝ) / Nat.totient k) *
              rosserEval P primeDensity z true (DAt k) -
            (((a - 1 : ℕ) : ℝ) / Nat.totient k) *
              rosserEval P primeDensity z false (DAt k))) -
        (3 / 2) * (∑ d ∈ Icc 1 Q,
          BombieriVinogradov.reducedThetaError b d (negativeResidue h d)) -
        (3 / 2) * (∑ d ∈ Icc 1 Q,
          BombieriVinogradov.reducedThetaError (a - 1) d (negativeResidue h d)) ≤
      primeShiftIntervalWeightedSum h a b P K := by
  have hmain := (primeShiftInterval_rosser_bounds h ha hab P hP hodd hcopP
    z hz D hD Q hDQ).1
  have hupper (k : ℕ) (hk : k ∈ K) :=
    (primeShiftIntervalSubsequence_rosser_bounds h ha hab k P hP hodd
      (hK k hk).pos (hcopP.mul_right (hcopK k hk))
      (show k.Coprime (∏ p ∈ P, p) from
        Nat.coprime_prod_right_iff.mpr (fun p hp =>
          (Nat.coprime_primes (hK k hk) (hP p hp)).mpr
            (ne_of_gt (hsep p hp k hk))))
      z hz (DAt k) (hDAt k hk) (Q / k) (hDAtQ k hk)).2
  have hbErr :
      (∑ k ∈ K, ∑ d ∈ (∏ p ∈ P, p).divisors with d ≤ Q / k,
        BombieriVinogradov.reducedThetaError b (d * k)
          (negativeResidue h (d * k))) ≤
        ∑ d ∈ Icc 1 Q,
          BombieriVinogradov.reducedThetaError b d (negativeResidue h d) := by
    calc
      _ = ∑ k ∈ K, ∑ d ∈ (∏ p ∈ P, p).divisors with d * k ≤ Q,
          BombieriVinogradov.reducedThetaError b (d * k)
            (negativeResidue h (d * k)) := by
        apply sum_congr rfl
        intro k hk
        simp only [Nat.le_div_iff_mul_le (hK k hk).pos]
      _ ≤ _ := sum_middlePrime_errors_le P K hP hK hsep Q _
        (fun d => BombieriVinogradov.reducedThetaError_nonneg b d
          (negativeResidue h d))
  have haErr :
      (∑ k ∈ K, ∑ d ∈ (∏ p ∈ P, p).divisors with d ≤ Q / k,
        BombieriVinogradov.reducedThetaError (a - 1) (d * k)
          (negativeResidue h (d * k))) ≤
        ∑ d ∈ Icc 1 Q,
          BombieriVinogradov.reducedThetaError (a - 1) d
            (negativeResidue h d) := by
    calc
      _ = ∑ k ∈ K, ∑ d ∈ (∏ p ∈ P, p).divisors with d * k ≤ Q,
          BombieriVinogradov.reducedThetaError (a - 1) (d * k)
            (negativeResidue h (d * k)) := by
        apply sum_congr rfl
        intro k hk
        simp only [Nat.le_div_iff_mul_le (hK k hk).pos]
      _ ≤ _ := sum_middlePrime_errors_le P K hP hK hsep Q
        (fun d => BombieriVinogradov.reducedThetaError (a - 1) d (negativeResidue h d))
        (fun d => BombieriVinogradov.reducedThetaError_nonneg (a - 1) d
          (negativeResidue h d))
  have hu := Finset.sum_le_sum hupper
  simp only [sum_add_distrib, sum_sub_distrib] at hu
  have hu' := hu.trans (add_le_add
    (add_le_add le_rfl hbErr) haErr)
  unfold primeShiftIntervalWeightedSum
  rw [sum_sub_distrib]
  linarith

end Chen.LinearSieve
