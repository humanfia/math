import Submission.Degree41OddRemainder
import Submission.Degree41Integration
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Expand

set_option warningAsError false

noncomputable section

open Complex
open scoped BigOperators

namespace Degree41TaylorKernel

theorem foldl_add_eq_sum {R α : Type*} [AddMonoid R]
    (xs : List α) (f : α → R) (a : R) :
    xs.foldl (fun acc x ↦ acc + f x) a = a + (xs.map f).sum := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
      rw [List.foldl_cons, ih]
      simp only [List.map_cons, List.sum_cons]
      rw [add_assoc]

def candidateIntegerTerm (j n : Nat)
    (r : Degree41Certificate.WeberRecord) : Int :=
  if r.2.1 = j ∧ Degree41Finite.sourceExponent r ≤ n ∧
      41 ∣ n - Degree41Finite.sourceExponent r then
    r.2.2 * Degree41Finite.powerCoefficient r.1
      ((n - Degree41Finite.sourceExponent r) / 41)
  else 0

theorem canonicalCandidateCoefficient_eq_sum (j n : Nat) :
    Degree41Integration.canonicalCandidateCoefficient j n =
      (Degree41Certificate.phi41ExpandedRecords.map
        (candidateIntegerTerm j n)).sum := by
  unfold Degree41Integration.canonicalCandidateCoefficient
  have hstep :
      (fun (acc : Int) (r : Degree41Certificate.WeberRecord) ↦
        if r.2.1 = j ∧ Degree41Finite.sourceExponent r ≤ n ∧
            41 ∣ n - Degree41Finite.sourceExponent r then
          acc + r.2.2 * Degree41Finite.powerCoefficient r.1
            ((n - Degree41Finite.sourceExponent r) / 41)
        else acc) =
      (fun acc r ↦ acc + candidateIntegerTerm j n r) := by
    funext acc r
    simp only [candidateIntegerTerm]
    split_ifs <;> simp_all
  rw [hstep, foldl_add_eq_sum]
  simp

def prefixCandidateTerm (j : Nat)
    (r : Degree41Certificate.WeberRecord) : Polynomial ℂ :=
  if r.2.1 = j then
    Polynomial.C (r.2.2 : ℂ) *
      (Polynomial.X ^ Degree41Finite.sourceExponent r *
        Polynomial.expand ℂ 41 (complexPrefixPolynomial ^ r.1))
  else 0

def prefixCandidatePolynomial (j : Nat) : Polynomial ℂ :=
  (Degree41Certificate.phi41ExpandedRecords.map
    (prefixCandidateTerm j)).sum

theorem canonical_source_support :
    Degree41Certificate.phi41ExpandedRecords.Forall (fun r ↦
      41 * r.1 + r.2.1 ≤ 1722 ∧
      (1722 - 41 * r.1 - r.2.1) % 24 = 0) := by
  rw [← Degree41Integration.records_eq_canonical]
  exact Degree41Finite.source_support_arithmetic

theorem canonical_first_exponent_le_42
    {r : Degree41Certificate.WeberRecord}
    (hr : r ∈ Degree41Certificate.phi41ExpandedRecords) : r.1 ≤ 42 := by
  have hs := (List.forall_iff_forall_mem.mp canonical_source_support) r hr
  omega

theorem complexPrefix_power_coeff (k n : Nat) (hk : k ≤ 42)
    (hn : n < Degree41Finite.cutoff) :
    (complexPrefixPolynomial ^ k).coeff n =
      (Degree41Finite.powerCoefficient k n : ℂ) := by
  rw [complexPrefixPolynomial, ← Polynomial.map_pow, Polynomial.coeff_map,
    ← powerCoefficient_semantics k n hk hn]
  rfl

theorem prefixCandidateTerm_coeff (j n : Nat)
    (r : Degree41Certificate.WeberRecord)
    (hr : r ∈ Degree41Certificate.phi41ExpandedRecords)
    (hn : n < Degree41Finite.cutoff) :
    (prefixCandidateTerm j r).coeff n =
      (candidateIntegerTerm j n r : ℂ) := by
  have hr42 : r.1 ≤ 42 := canonical_first_exponent_le_42 hr
  unfold prefixCandidateTerm candidateIntegerTerm
  by_cases hy : r.2.1 = j
  · rw [ite_eq_left hy]
    by_cases he : Degree41Finite.sourceExponent r ≤ n
    · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', ite_eq_left he,
        Polynomial.coeff_expand (by norm_num : 0 < 41)]
      by_cases hd : 41 ∣ n - Degree41Finite.sourceExponent r
      · rw [ite_eq_left hd, ite_eq_left ⟨hy, he, hd⟩]
        have hq : (n - Degree41Finite.sourceExponent r) / 41 <
            Degree41Finite.cutoff := by
          have hdivle := Nat.div_le_self
            (n - Degree41Finite.sourceExponent r) 41
          omega
        rw [complexPrefix_power_coeff r.1 _ hr42 hq]
        push_cast
        ring
      · rw [ite_eq_right hd, ite_eq_right]
        · simp
        · exact fun h ↦ hd h.2.2
    · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', ite_eq_right he,
        ite_eq_right]
      · simp
      · exact fun h ↦ he h.2.1
  · rw [ite_eq_right hy, ite_eq_right]
    · simp
    · exact fun h ↦ hy h.1

theorem prefixCandidatePolynomial_coeff (j n : Nat)
    (hn : n < Degree41Finite.cutoff) :
    (prefixCandidatePolynomial j).coeff n =
      (Degree41Integration.canonicalCandidateCoefficient j n : ℂ) := by
  rw [prefixCandidatePolynomial, Polynomial.coeff_list_sum_map,
    canonicalCandidateCoefficient_eq_sum]
  change _ = (Int.castRingHom ℂ)
    ((Degree41Certificate.phi41ExpandedRecords.map
      (candidateIntegerTerm j n)).sum)
  rw [map_list_sum]
  apply congrArg List.sum
  rw [List.map_map]
  apply List.map_congr_left
  intro r hr
  simp only [Function.comp_apply]
  change (prefixCandidateTerm j r).coeff n =
    (candidateIntegerTerm j n r : ℂ)
  exact prefixCandidateTerm_coeff j n r hr hn

def complexAlternatingSign (k : Nat) : ℂ :=
  if k % 2 = 0 then 1 else -1

def prefixTranslationPolynomial (j : Nat) : Polynomial ℂ :=
  if j ≤ 41 then
    Polynomial.C (complexAlternatingSign (41 - j)) * analyticElementary (41 - j)
  else 0

theorem prefixTranslationPolynomial_coeff (j n : Nat)
    (hn : n < Degree41Finite.cutoff) :
    (prefixTranslationPolynomial j).coeff n =
      (Degree41Finite.translationCoefficient j n : ℂ) := by
  unfold prefixTranslationPolynomial Degree41Finite.translationCoefficient
  by_cases hj : j ≤ 41
  · rw [ite_eq_left hj, ite_eq_left hj, Polynomial.coeff_C_mul,
      ← elementaryCoefficient_semantics (41 - j) n (by omega) hn]
    unfold complexAlternatingSign
    by_cases heven : (41 - j) % 2 = 0
    · rw [ite_eq_left heven, ite_eq_left heven]
      simp
    · rw [ite_eq_right heven, ite_eq_right heven]
      push_cast
      ring
  · rw [ite_eq_right hj, ite_eq_right hj]
    simp

def prefixRootPolynomial (j : Nat) : Polynomial ℂ :=
  -prefixTranslationPolynomial j +
    if 0 < j then Polynomial.X ^ 70 * prefixTranslationPolynomial (j - 1)
    else 0

theorem prefixRootPolynomial_coeff (j n : Nat)
    (hn : n < Degree41Finite.cutoff) :
    (prefixRootPolynomial j).coeff n =
      (Degree41Finite.rootCoefficient j n : ℂ) := by
  unfold prefixRootPolynomial Degree41Finite.rootCoefficient
  rw [Polynomial.coeff_add, Polynomial.coeff_neg,
    prefixTranslationPolynomial_coeff j n hn]
  by_cases hj : 0 < j
  · rw [ite_eq_left hj, Polynomial.coeff_X_pow_mul']
    by_cases hn70 : 70 ≤ n
    · rw [ite_eq_left hn70, ite_eq_left ⟨hj, hn70⟩,
        prefixTranslationPolynomial_coeff (j - 1) (n - 70)
          (lt_of_le_of_lt (Nat.sub_le n 70) hn)]
      push_cast
      ring
    · rw [ite_eq_right hn70, ite_eq_right]
      · simp
      · exact fun h ↦ hn70 h.2
  · rw [ite_eq_right hj, ite_eq_right]
    · simp
    · exact fun h ↦ hj h.1

theorem prefixCertificateCoefficient (j n : Nat)
    (hj : j ≤ 42) (hn : n < Degree41Finite.cutoff) :
    (prefixCandidatePolynomial j - prefixRootPolynomial j).coeff n = 0 := by
  rw [Polynomial.coeff_sub, prefixCandidatePolynomial_coeff j n hn,
    prefixRootPolynomial_coeff j n hn]
  let ji : Fin 43 := ⟨j, by omega⟩
  let ni : Fin 141 := ⟨n, by simpa [Degree41Finite.cutoff] using hn⟩
  have hcert := Degree41Integration.canonical_certificate_all ji ni
  change Degree41Integration.canonicalCandidateCoefficient j n =
    Degree41Finite.rootCoefficient j n at hcert
  exact sub_eq_zero.mpr (congrArg (fun x : Int ↦ (x : ℂ)) hcert)

theorem X_pow_141_dvd_prefixDifference (j : Nat) (hj : j ≤ 42) :
    Polynomial.X ^ 141 ∣
      prefixCandidatePolynomial j - prefixRootPolynomial j := by
  rw [Polynomial.X_pow_dvd_iff]
  intro n hn
  exact prefixCertificateCoefficient j n hj
    (by simpa [Degree41Finite.cutoff] using hn)

end Degree41TaylorKernel
