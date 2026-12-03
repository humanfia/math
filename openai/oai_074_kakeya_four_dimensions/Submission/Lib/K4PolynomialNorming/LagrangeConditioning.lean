/-
Adapted from: here:root
Original proofs by session x0001.
-/
import Submission.Lib.K4PolynomialNorming.RemezPowers

open Set MeasureTheory

namespace Submission.Lib.K4PolynomialNorming

/-- A separated Lagrange basis has explicit pointwise conditioning in every
normed field. -/
theorem lagrange_basis_eval_norm_le {𝕜 : Type*} [NormedField 𝕜]
    (D : ℕ) (a : Fin (D + 1) → 𝕜) (A B δ : ℝ) (_hA : 0 ≤ A) (_hB : 0 ≤ B) (hδ : 0 < δ)
    (hcoord : ∀ i, ‖a i‖ ≤ A)
    (hsep : ∀ i j, i ≠ j → δ ≤ ‖a i - a j‖) (z : 𝕜) (hz : ‖z‖ ≤ B) (i : Fin (D + 1)) :
    ‖(Lagrange.basis Finset.univ a i).eval z‖ ≤ ((A + B) / δ) ^ D := by
  classical
  have hfactor (j : Fin (D + 1)) (hj : j ∈ Finset.univ.erase i) :
      ‖(Lagrange.basisDivisor (a i) (a j)).eval z‖ ≤ (A + B) / δ := by
    have hji : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    have hinv : ‖a i - a j‖⁻¹ ≤ δ⁻¹ := by
      simpa only [one_div] using one_div_le_one_div_of_le hδ (hsep i j hji)
    have hnum : ‖z - a j‖ ≤ A + B := by
      exact (norm_sub_le _ _).trans (by linarith [hcoord j])
    simp only [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub, Polynomial.eval_X, norm_mul, norm_inv]
    calc
      _ ≤ δ⁻¹ * (A + B) := mul_le_mul hinv hnum (norm_nonneg _) (inv_nonneg.mpr hδ.le)
      _ = _ := by ring
  calc
    _ = ∏ j ∈ Finset.univ.erase i, ‖(Lagrange.basisDivisor (a i) (a j)).eval z‖ := by
      rw [Lagrange.basis, Polynomial.eval_prod, norm_prod]
    _ ≤ ∏ _j ∈ Finset.univ.erase i, (A + B) / δ :=
      Finset.prod_le_prod₀ (fun j hj => norm_nonneg _) hfactor
    _ = _ := by simp [div_pow]

/-- The absolute Lagrange weight sum that enters tensor interpolation. -/
theorem lagrange_weight_sum_norm_le {𝕜 : Type*} [NormedField 𝕜]
    (D : ℕ) (a : Fin (D + 1) → 𝕜) (A B δ : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hδ : 0 < δ)
    (hcoord : ∀ i, ‖a i‖ ≤ A)
    (hsep : ∀ i j, i ≠ j → δ ≤ ‖a i - a j‖) (z : 𝕜) (hz : ‖z‖ ≤ B) :
    (∑ i, ‖(Lagrange.basis Finset.univ a i).eval z‖) ≤ (D + 1 : ℕ) * ((A + B) / δ) ^ D := by
  calc
    _ ≤ ∑ _i : Fin (D + 1), ((A + B) / δ) ^ D :=
      Finset.sum_le_sum fun i _ => lagrange_basis_eval_norm_le D a A B δ hA hB hδ hcoord hsep z hz i
    _ = _ := by simp [div_pow]

/-- Reciprocal-power anchor separation gives a uniform fixed-power bound
for the entire Lagrange weight sum. -/
theorem lagrange_weight_sum_norm_le_power {𝕜 : Type*} [NormedField 𝕜]
    (D : ℕ) (a : Fin (D + 1) → 𝕜) (A : ℝ) (hA : 2 ≤ A)
    (hcoord : ∀ i, ‖a i‖ ≤ A)
    (hsep : ∀ i j, i ≠ j → A⁻¹ ≤ ‖a i - a j‖) (z : 𝕜) (hz : ‖z‖ ≤ A) :
    (∑ i, ‖(Lagrange.basis Finset.univ a i).eval z‖) ≤ A ^ (4 * D) := by
  have hA0 : 0 ≤ A := by linarith
  have hbase : (A + A) / A⁻¹ ≤ A ^ 3 := by
    simp only [div_eq_mul_inv, inv_inv]
    nlinarith [mul_le_mul_of_nonneg_right hA (sq_nonneg A)]
  have hr0 : 0 ≤ (A + A) / A⁻¹ := by positivity
  calc
    _ ≤ (D + 1 : ℕ) * ((A + A) / A⁻¹) ^ D :=
      lagrange_weight_sum_norm_le D a A A A⁻¹ hA0 hA0 (inv_pos.mpr (by linarith)) hcoord hsep z hz
    _ ≤ A ^ D * (A ^ 3) ^ D := mul_le_mul (degree_factor_le_power A hA D)
      (pow_le_pow_left₀ hr0 hbase D) (pow_nonneg hr0 _) (pow_nonneg hA0 _)
    _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; omega

/-- Parseval turns the Lagrange basis's unit-circle bound into a coefficient
bound without expanding the product of its linear factors. -/
theorem complex_lagrange_basis_coeff_norm_le
    (D : ℕ) (a : Fin (D + 1) → ℂ) (A δ : ℝ) (hA : 0 ≤ A) (hδ : 0 < δ)
    (hcoord : ∀ i, ‖a i‖ ≤ A) (hsep : ∀ i j, i ≠ j → δ ≤ ‖a i - a j‖)
    (i : Fin (D + 1)) (n : ℕ) :
    ‖(Lagrange.basis Finset.univ a i).coeff n‖ ≤ ((A + 1) / δ) ^ D := by
  apply complex_polynomial_coeff_norm_le_of_unit_circle _ _ (by positivity) _ n
  intro z hz
  exact lagrange_basis_eval_norm_le D a A 1 δ hA (by norm_num) hδ hcoord hsep z hz.le i

/-- Stable recovery of every coefficient from values at a separated finite
mesh. The polynomial need only have degree at most the mesh order. -/
theorem complex_polynomial_coeff_le_of_separated_values
    (p : Polynomial ℂ) (D : ℕ) (hD : p.natDegree ≤ D) (a : Fin (D + 1) → ℂ)
    (A δ ε : ℝ) (hA : 0 ≤ A) (hδ : 0 < δ) (hε : 0 ≤ ε)
    (hcoord : ∀ i, ‖a i‖ ≤ A) (hsep : ∀ i j, i ≠ j → δ ≤ ‖a i - a j‖)
    (hsmall : ∀ i, ‖p.eval (a i)‖ ≤ ε) (n : ℕ) :
    ‖p.coeff n‖ ≤ (D + 1 : ℕ) * ((A + 1) / δ) ^ D * ε := by
  classical
  have hvs : Set.InjOn a (Finset.univ : Finset (Fin (D + 1))) := by
    intro i hi j hj hij
    by_contra hne
    have h := hsep i j hne
    rw [hij, sub_self, norm_zero] at h
    linarith
  have hdeg : p.degree < (Finset.univ : Finset (Fin (D + 1))).card := by
    simp only [Finset.card_univ, Fintype.card_fin]
    exact (Polynomial.degree_le_of_natDegree_le hD).trans_lt (by exact_mod_cast Nat.lt_succ_self D)
  have hp := Lagrange.eq_interpolate hvs hdeg
  have hc := congrArg (Polynomial.lcoeff ℂ n) hp
  simp only [Lagrange.interpolate_apply, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul] at hc
  calc
    ‖p.coeff n‖ = ‖∑ i : Fin (D + 1), p.eval (a i) * (Lagrange.basis Finset.univ a i).coeff n‖ :=
      congrArg norm hc
    _ ≤ ∑ i : Fin (D + 1), ‖p.eval (a i) * (Lagrange.basis Finset.univ a i).coeff n‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin (D + 1), ε * ((A + 1) / δ) ^ D := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_mul]
      exact mul_le_mul (hsmall i) (complex_lagrange_basis_coeff_norm_le D a A δ hA hδ hcoord hsep i n)
        (norm_nonneg _) hε
    _ = _ := by simp; ring

/-- A single fixed power controls coefficient recovery from reciprocal-power
separated samples. -/
theorem complex_polynomial_coeff_le_of_separated_values_power
    (p : Polynomial ℂ) (D : ℕ) (hD : p.natDegree ≤ D) (a : Fin (D + 1) → ℂ)
    (A ε : ℝ) (hA : 2 ≤ A) (hε : 0 ≤ ε)
    (hcoord : ∀ i, ‖a i‖ ≤ A) (hsep : ∀ i j, i ≠ j → A⁻¹ ≤ ‖a i - a j‖)
    (hsmall : ∀ i, ‖p.eval (a i)‖ ≤ ε) (n : ℕ) : ‖p.coeff n‖ ≤ A ^ (4 * D) * ε := by
  have hA0 : 0 ≤ A := by linarith
  have hbase : (A + 1) / A⁻¹ ≤ A ^ 3 := by
    simp only [div_eq_mul_inv, inv_inv]
    have h₁ := mul_le_mul_of_nonneg_left (by linarith : 1 ≤ A) hA0
    have h₂ := mul_le_mul_of_nonneg_right hA (sq_nonneg A)
    nlinarith
  have hr0 : 0 ≤ (A + 1) / A⁻¹ := by positivity
  have hfactor : (D + 1 : ℕ) * ((A + 1) / A⁻¹) ^ D ≤ A ^ (4 * D) := by
    calc
      _ ≤ A ^ D * (A ^ 3) ^ D := mul_le_mul (degree_factor_le_power A hA D)
        (pow_le_pow_left₀ hr0 hbase D) (pow_nonneg hr0 _) (pow_nonneg hA0 _)
      _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; omega
  exact (complex_polynomial_coeff_le_of_separated_values p D hD a A A⁻¹ ε hA0
    (inv_pos.mpr (by linarith)) hε hcoord hsep hsmall n).trans
    (mul_le_mul_of_nonneg_right hfactor hε)

/-- The real finite-sample version, with absolute coefficient bounds. -/
theorem real_polynomial_coeff_le_of_separated_values_power
    (p : Polynomial ℝ) (D : ℕ) (hD : p.natDegree ≤ D) (a : Fin (D + 1) → ℝ)
    (A ε : ℝ) (hA : 2 ≤ A) (hε : 0 ≤ ε)
    (hcoord : ∀ i, |a i| ≤ A) (hsep : ∀ i j, i ≠ j → A⁻¹ ≤ |a i - a j|)
    (hsmall : ∀ i, |p.eval (a i)| ≤ ε) (n : ℕ) : |p.coeff n| ≤ A ^ (4 * D) * ε := by
  have heval (i : Fin (D + 1)) : ‖(p.map (algebraMap ℝ ℂ)).eval (a i : ℂ)‖ = |p.eval (a i)| := by
    rw [Polynomial.eval_map]
    change ‖p.eval₂ (algebraMap ℝ ℂ) ((algebraMap ℝ ℂ) (a i))‖ = _
    rw [Polynomial.eval₂_at_apply]
    exact Complex.norm_real _
  have h := complex_polynomial_coeff_le_of_separated_values_power (p.map (algebraMap ℝ ℂ)) D
    (by simpa using hD) (fun i => (a i : ℂ)) A ε hA hε
    (fun i => by simpa only [Complex.norm_real, Real.norm_eq_abs] using hcoord i)
    (fun i j hij => by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact hsep i j hij)
    (fun i => by rw [heval]; exact hsmall i) n
  simpa using h

end Submission.Lib.K4PolynomialNorming
