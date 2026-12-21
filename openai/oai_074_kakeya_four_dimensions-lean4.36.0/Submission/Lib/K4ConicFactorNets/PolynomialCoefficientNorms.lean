/- Adapted from: here:o267
   Session x1028, commit 44cb49b0, Submission/Obl/k4_original_potential_reference_completion/PolynomialCoefficientNorms.lean.
   General conic-factor library export; the proofs are our own. -/
import Mathlib

/-! Coefficient estimates for the low-degree univariate resultants used
in conic separation. The lower product estimate uses Mathlib's Mahler
measure, including its coefficient bound and exact multiplicativity. -/

namespace Submission.Lib.K4ConicFactorNets.ConicFactors

open Polynomial

noncomputable section

lemma supNorm_le_of_coeff_bound (p : Polynomial ℝ) {E : ℝ}
    (h : ∀ i, |p.coeff i| ≤ E) : p.supNorm ≤ E := by
  obtain ⟨i, hi⟩ := p.exists_eq_supNorm
  simpa only [hi, Real.norm_eq_abs] using h i

lemma coeff_abs_le_supNorm (p : Polynomial ℝ) (i : ℕ) : |p.coeff i| ≤ p.supNorm := by
  simpa only [Real.norm_eq_abs] using p.le_supNorm i

lemma supNorm_add_le (p q : Polynomial ℝ) : (p + q).supNorm ≤ p.supNorm + q.supNorm := by
  apply supNorm_le_of_coeff_bound
  intro i
  rw [coeff_add]
  exact (abs_add_le _ _).trans (add_le_add (coeff_abs_le_supNorm p i) (coeff_abs_le_supNorm q i))

lemma supNorm_sub_le (p q : Polynomial ℝ) : (p - q).supNorm ≤ p.supNorm + q.supNorm := by
  apply supNorm_le_of_coeff_bound
  intro i
  rw [coeff_sub]
  exact (abs_sub _ _).trans (add_le_add (coeff_abs_le_supNorm p i) (coeff_abs_le_supNorm q i))

lemma supNorm_C_mul_le (a : ℝ) (p : Polynomial ℝ) :
    (C a * p).supNorm ≤ |a| * p.supNorm := by
  apply supNorm_le_of_coeff_bound
  intro i
  rw [coeff_C_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (coeff_abs_le_supNorm p i) (abs_nonneg a)

lemma supNorm_mul_upper (p q : Polynomial ℝ) (D E : ℕ)
    (hp : p.natDegree ≤ D) (hq : q.natDegree ≤ E) :
    (p * q).supNorm ≤ (D + E + 1 : ℕ) * p.supNorm * q.supNorm := by
  apply supNorm_le_of_coeff_bound
  intro i
  by_cases hi : i ≤ D + E
  · rw [coeff_mul]
    calc
      _ ≤ ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal i, |p.coeff ij.1 * q.coeff ij.2| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ij ∈ Finset.HasAntidiagonal.antidiagonal i, p.supNorm * q.supNorm := by
        apply Finset.sum_le_sum
        intro ij _
        rw [abs_mul]
        exact mul_le_mul (coeff_abs_le_supNorm p _) (coeff_abs_le_supNorm q _)
          (abs_nonneg _) p.supNorm_nonneg
      _ = (i + 1 : ℕ) * (p.supNorm * q.supNorm) := by simp
      _ ≤ (D + E + 1 : ℕ) * (p.supNorm * q.supNorm) := by
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hi 1)
          (mul_nonneg p.supNorm_nonneg q.supNorm_nonneg)
      _ = _ := by ring
  · rw [coeff_eq_zero_of_natDegree_lt ((natDegree_mul_le.trans (Nat.add_le_add hp hq)).trans_lt
      (Nat.lt_of_not_ge hi)), abs_zero]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) p.supNorm_nonneg) q.supNorm_nonneg

lemma sum_abs_coeff_le_supNorm (p : Polynomial ℝ) (D : ℕ) (hp : p.natDegree ≤ D) :
    p.sum (fun _ a => ‖a‖) ≤ (D + 1 : ℕ) * p.supNorm := by
  classical
  rw [sum_def]
  have hsub : p.support ⊆ Finset.range (D + 1) := by
    intro i hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((le_natDegree_of_mem_supp i hi).trans hp))
  calc
    _ ≤ ∑ _i ∈ p.support, p.supNorm := Finset.sum_le_sum (fun i _ => p.le_supNorm i)
    _ = (p.support.card : ℝ) * p.supNorm := by simp
    _ ≤ (D + 1 : ℕ) * p.supNorm := by
      apply mul_le_mul_of_nonneg_right _ p.supNorm_nonneg
      exact_mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_range _)

lemma coeff_abs_le_pow_mul_mahler (p : Polynomial ℝ) (D i : ℕ) (hp : p.natDegree ≤ D) :
    |p.coeff i| ≤ (2 : ℝ) ^ D * p.mapMahlerMeasure Complex.ofRealHom := by
  have hc := Polynomial.norm_coeff_le_choose_mul_mapMahlerMeasure
    Complex.ofRealHom Complex.isometry_ofReal i p
  have hb : (p.natDegree.choose i : ℝ) ≤ (2 : ℝ) ^ D := by
    calc
      _ ≤ (2 : ℝ) ^ p.natDegree := by exact_mod_cast Nat.choose_le_two_pow p.natDegree i
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hp
  have hc' : |p.coeff i| ≤ (p.natDegree.choose i : ℝ) * p.mapMahlerMeasure Complex.ofRealHom := by
    simpa only [Real.norm_eq_abs] using hc
  exact hc'.trans (mul_le_mul_of_nonneg_right hb (p.mapMahlerMeasure_nonneg _))

/-- Multiplication of bounded-degree polynomials cannot cancel all large
coefficients. The constant depends only on the two degree bounds. -/
theorem supNorm_mul_lower (p q : Polynomial ℝ) (D E : ℕ)
    (hp : p.natDegree ≤ D) (hq : q.natDegree ≤ E) :
    p.supNorm * q.supNorm ≤ (2 : ℝ) ^ (D + E) * (D + E + 1 : ℕ) * (p * q).supNorm := by
  obtain ⟨i, hi⟩ := p.exists_eq_supNorm
  obtain ⟨j, hj⟩ := q.exists_eq_supNorm
  have hpM : p.supNorm ≤ (2 : ℝ) ^ D * p.mapMahlerMeasure Complex.ofRealHom := by
    simpa only [hi, Real.norm_eq_abs] using coeff_abs_le_pow_mul_mahler p D i hp
  have hqM : q.supNorm ≤ (2 : ℝ) ^ E * q.mapMahlerMeasure Complex.ofRealHom := by
    simpa only [hj, Real.norm_eq_abs] using coeff_abs_le_pow_mul_mahler q E j hq
  have hM := ((p*q).mapMahlerMeasure_le_sum_norm_coeff Complex.ofRealHom
    Complex.isometry_ofReal).trans (sum_abs_coeff_le_supNorm (p*q) (D+E)
      (natDegree_mul_le.trans (Nat.add_le_add hp hq)))
  calc
    _ ≤ ((2 : ℝ)^D * p.mapMahlerMeasure Complex.ofRealHom) *
        ((2 : ℝ)^E * q.mapMahlerMeasure Complex.ofRealHom) :=
      mul_le_mul hpM hqM q.supNorm_nonneg
        (mul_nonneg (by positivity) (p.mapMahlerMeasure_nonneg _))
    _ = (2 : ℝ)^(D+E) * (p*q).mapMahlerMeasure Complex.ofRealHom := by
      rw [pow_add, Polynomial.mapMahlerMeasure_mul]
      ring
    _ ≤ (2 : ℝ)^(D+E) * ((D+E+1 : ℕ) * (p*q).supNorm) :=
      mul_le_mul_of_nonneg_left hM (by positivity)
    _ = _ := by ring

end

end Submission.Lib.K4ConicFactorNets.ConicFactors
