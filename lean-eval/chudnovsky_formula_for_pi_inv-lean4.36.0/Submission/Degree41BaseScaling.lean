import Submission.Degree41CuspCoordinates
import Mathlib.RingTheory.Polynomial.Vieta

set_option warningAsError false

noncomputable section

open Complex Filter Function UpperHalfPlane
open scoped BigOperators Topology

namespace Degree41Analytic

open Degree41Certificate WeberSystemCertificate

def baseScale (j : Nat) (z : ℍ) : ℂ :=
  degree41Lead z ^ (j + 6) * degree41Cusp z ^ 72

theorem lead_cusp_power_cancel (z : ℍ) (m e : Nat)
    (hme : m + 24 * e = 1728) :
    degree41Lead z ^ m * degree41Cusp z ^ 72 = degree41Cusp z ^ e := by
  have he : e ≤ 72 := by omega
  have hm : m = 24 * (72 - e) := by omega
  rw [hm]
  calc
    degree41Lead z ^ (24 * (72 - e)) * degree41Cusp z ^ 72 =
        (degree41Lead z ^ 24 * degree41Cusp z) ^ (72 - e) *
          degree41Cusp z ^ e := by
            rw [mul_pow, ← pow_mul, mul_assoc, ← pow_add,
              Nat.sub_add_cancel he]
    _ = degree41Cusp z ^ e := by
      rw [degree41Lead_pow_24_mul_cusp]
      simp

theorem canonical_sourceExponent_equation
    {r : WeberRecord} (hr : r ∈ phi41ExpandedRecords) :
    41 * r.1 + r.2.1 + 24 * Degree41Finite.sourceExponent r = 1722 := by
  have hs := (List.forall_iff_forall_mem.mp
    Degree41TaylorKernel.canonical_source_support) r hr
  have hmul : Degree41Finite.sourceExponent r * 24 =
      1722 - 41 * r.1 - r.2.1 := by
    exact Nat.div_mul_cancel ((Nat.dvd_iff_mod_eq_zero).mpr hs.2)
  omega

theorem canonical_scaled_exponent_equation
    {j : Nat} {r : WeberRecord} (hr : r ∈ phi41ExpandedRecords)
    (hy : r.2.1 = j) :
    (j + 6 + 41 * r.1) + 24 * Degree41Finite.sourceExponent r = 1728 := by
  have hs := canonical_sourceExponent_equation hr
  omega

theorem recordPolynomialTerm_coeff (x : ℂ) (r : WeberRecord) (j : Nat) :
    (recordPolynomialTerm x r).coeff j =
      if r.2.1 = j then (r.2.2 : ℂ) * x ^ r.1 else 0 := by
  simp only [recordPolynomialTerm, Polynomial.coeff_C_mul_X_pow]
  by_cases h : r.2.1 = j
  · subst j
    simp
  · simp [h, Ne.symm h]

theorem recordPolynomialOfRecords_coeff (rs : List WeberRecord)
    (x : ℂ) (j : Nat) :
    (recordPolynomialOfRecords rs x).coeff j =
      (rs.map (fun r ↦
        if r.2.1 = j then (r.2.2 : ℂ) * x ^ r.1 else 0)).sum := by
  induction rs with
  | nil => simp [recordPolynomialOfRecords]
  | cons r rs ih =>
      simp only [recordPolynomialOfRecords, Polynomial.coeff_add,
        recordPolynomialTerm_coeff, List.map_cons, List.sum_cons, ih]

theorem candidatePolynomial_base_coeff (j : Nat) (z : ℍ) :
    (candidatePolynomial baseState z).coeff j =
      (phi41ExpandedRecords.map (fun r ↦
        if r.2.1 = j then (r.2.2 : ℂ) * weberF z ^ r.1 else 0)).sum := by
  rw [candidatePolynomial_eq_records, baseState_value,
    recordPolynomialOfRecords_coeff]

theorem baseScale_candidate_term (j : Nat) (z : ℍ) (r : WeberRecord)
    (hr : r ∈ phi41ExpandedRecords) :
    baseScale j z *
        (if r.2.1 = j then (r.2.2 : ℂ) * weberF z ^ r.1 else 0) =
      Degree41TaylorKernel.fullCandidateTermValue j r (degree41Cusp z) := by
  by_cases hy : r.2.1 = j
  · rw [ite_eq_left hy]
    simp only [Degree41TaylorKernel.fullCandidateTermValue, ite_eq_left hy,
      Degree41TaylorKernel.fullBasePowerValue]
    rw [weberF_base_cusp, mul_pow, ← pow_mul]
    have hexp := canonical_scaled_exponent_equation hr hy
    calc
      baseScale j z *
          ((r.2.2 : ℂ) *
            (degree41Lead z ^ (41 * r.1) *
              Degree41Analytic.oddProduct (degree41Cusp z ^ 41) ^ r.1)) =
          (r.2.2 : ℂ) *
            (degree41Lead z ^ (j + 6 + 41 * r.1) *
              degree41Cusp z ^ 72) *
              Degree41Analytic.oddProduct (degree41Cusp z ^ 41) ^ r.1 := by
                rw [baseScale, pow_add]
                ring
      _ = (r.2.2 : ℂ) *
            degree41Cusp z ^ Degree41Finite.sourceExponent r *
              Degree41Analytic.oddProduct (degree41Cusp z ^ 41) ^ r.1 := by
                rw [lead_cusp_power_cancel z _ _ hexp]
  · simp [hy, Degree41TaylorKernel.fullCandidateTermValue]

theorem baseScale_candidateCoefficient (j : Nat) (z : ℍ) :
    baseScale j z * (candidatePolynomial baseState z).coeff j =
      Degree41TaylorKernel.fullCandidateValue j (degree41Cusp z) := by
  rw [candidatePolynomial_base_coeff, Degree41TaylorKernel.fullCandidateValue,
    ← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro r hr
  exact baseScale_candidate_term j z r hr

end Degree41Analytic
