/-
Adapted from: here:o033

Finite packet helper proofs developed by session x0111.
-/

import Mathlib

/-!
Finite Schur estimates used by the packet Bessel bounds in Section 9.
The index sets may be empty, and the estimates do not depend on their sizes.
-/

open scoped BigOperators InnerProductSpace ComplexConjugate

namespace Submission.Lib.BR3PacketFinite

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The finite Schur estimate, with separate row and column bounds. -/
theorem schur_sum_norm_sq_le (K : ι → κ → ℂ) (c : κ → ℂ)
    {R C : ℝ} (hR : 0 ≤ R) (_hC : 0 ≤ C)
    (hrow : ∀ i, ∑ j, ‖K i j‖ ≤ R)
    (hcol : ∀ j, ∑ i, ‖K i j‖ ≤ C) :
    (∑ i, ‖∑ j, K i j * c j‖ ^ 2) ≤ R * C * ∑ j, ‖c j‖ ^ 2 := by
  have hpoint (i : ι) :
      ‖∑ j, K i j * c j‖ ^ 2 ≤ R * ∑ j, ‖K i j‖ * ‖c j‖ ^ 2 := by
    calc
      ‖∑ j, K i j * c j‖ ^ 2 ≤ (∑ j, ‖K i j‖ * ‖c j‖) ^ 2 := by
        apply pow_le_pow_left₀ (norm_nonneg _)
        simpa only [norm_mul] using norm_sum_le (s := Finset.univ) (fun j => K i j * c j)
      _ ≤ (∑ j, ‖K i j‖) * ∑ j, ‖K i j‖ * ‖c j‖ ^ 2 := by
        apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
        · intro j _; exact norm_nonneg _
        · intro j _; positivity
        · intro j _; exact (by ring : (‖K i j‖ * ‖c j‖) ^ 2 =
            ‖K i j‖ * (‖K i j‖ * ‖c j‖ ^ 2)).le
      _ ≤ R * ∑ j, ‖K i j‖ * ‖c j‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (hrow i) (Finset.sum_nonneg fun j _ => by positivity)
  calc
    (∑ i, ‖∑ j, K i j * c j‖ ^ 2) ≤ ∑ i, R * ∑ j, ‖K i j‖ * ‖c j‖ ^ 2 :=
      Finset.sum_le_sum fun i _ => hpoint i
    _ = R * ∑ j, (∑ i, ‖K i j‖) * ‖c j‖ ^ 2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp_rw [Finset.sum_mul]
    _ ≤ R * ∑ j, C * ‖c j‖ ^ 2 := by
      gcongr with j
      exact hcol j
    _ = R * C * ∑ j, ‖c j‖ ^ 2 := by rw [← Finset.mul_sum, mul_assoc]

/-- A real quadratic-form version of Schur's estimate. -/
theorem schur_quadratic_le (K : ι → ι → ℝ) (x : ι → ℝ) {C : ℝ}
    (hK : ∀ i j, 0 ≤ K i j)
    (hrow : ∀ i, ∑ j, K i j ≤ C)
    (hcol : ∀ j, ∑ i, K i j ≤ C) :
    (∑ i, ∑ j, K i j * x i * x j) ≤ C * ∑ i, x i ^ 2 := by
  have hpoint (i j : ι) :
      2 * (K i j * x i * x j) ≤ K i j * x i ^ 2 + K i j * x j ^ 2 := by
    nlinarith [mul_nonneg (hK i j) (sq_nonneg (x i - x j))]
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => hpoint i j
  have hrows : (∑ i, ∑ j, K i j * x i ^ 2) ≤ C * ∑ i, x i ^ 2 := by
    calc
      _ = ∑ i, (∑ j, K i j) * x i ^ 2 := by simp_rw [Finset.sum_mul]
      _ ≤ ∑ i, C * x i ^ 2 := by gcongr with i; exact hrow i
      _ = _ := (Finset.mul_sum ..).symm
  have hcols : (∑ i, ∑ j, K i j * x j ^ 2) ≤ C * ∑ j, x j ^ 2 := by
    rw [Finset.sum_comm]
    calc
      _ = ∑ j, (∑ i, K i j) * x j ^ 2 := by simp_rw [Finset.sum_mul]
      _ ≤ ∑ j, C * x j ^ 2 := by gcongr with j; exact hcol j
      _ = _ := (Finset.mul_sum ..).symm
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h
  linarith

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Absolute Gram row sums give the synthesis Bessel bound. -/
theorem synthesis_sq_le_of_gram_row (g : ι → E) (c : ι → ℂ) {C : ℝ}
    (hrow : ∀ i, ∑ j, ‖⟪g i, g j⟫_ℂ‖ ≤ C) :
    ‖∑ i, c i • g i‖ ^ 2 ≤ C * ∑ i, ‖c i‖ ^ 2 := by
  have hcol (j : ι) : (∑ i, ‖⟪g i, g j⟫_ℂ‖) ≤ C := by
    calc
      _ = ∑ i, ‖⟪g j, g i⟫_ℂ‖ :=
        Finset.sum_congr rfl fun _ _ => norm_inner_symm _ _
      _ ≤ C := hrow j
  calc
    ‖∑ i, c i • g i‖ ^ 2 = (⟪∑ i, c i • g i, ∑ i, c i • g i⟫_ℂ).re :=
      norm_sq_eq_re_inner (𝕜 := ℂ) _
    _ ≤ ‖⟪∑ i, c i • g i, ∑ i, c i • g i⟫_ℂ‖ := Complex.re_le_norm _
    _ ≤ ∑ i, ∑ j, ‖⟪g i, g j⟫_ℂ‖ * ‖c i‖ * ‖c j‖ := by
      simp_rw [sum_inner, inner_sum, inner_smul_left, inner_smul_right]
      calc
        _ ≤ ∑ i, ‖∑ j, conj (c i) * (c j * ⟪g i, g j⟫_ℂ)‖ := norm_sum_le _ _
        _ ≤ ∑ i, ∑ j, ‖conj (c i) * (c j * ⟪g i, g j⟫_ℂ)‖ :=
          Finset.sum_le_sum fun i _ => norm_sum_le _ _
        _ = _ := by simp only [norm_mul, RCLike.norm_conj, mul_comm, mul_left_comm, mul_assoc]
    _ ≤ C * ∑ i, ‖c i‖ ^ 2 :=
      schur_quadratic_le (fun i j => ‖⟪g i, g j⟫_ℂ‖) (fun i => ‖c i‖)
        (fun _ _ => norm_nonneg _) hrow hcol

/-- The dual analysis Bessel bound, with the same Gram row-sum constant. -/
theorem analysis_sq_le_of_gram_row (g : ι → E) (f : E) {C : ℝ} (hC : 0 ≤ C)
    (hrow : ∀ i, ∑ j, ‖⟪g i, g j⟫_ℂ‖ ≤ C) :
    (∑ i, ‖⟪g i, f⟫_ℂ‖ ^ 2) ≤ C * ‖f‖ ^ 2 := by
  let S := ∑ i, ‖⟪g i, f⟫_ℂ‖ ^ 2
  let u := ∑ i, ⟪g i, f⟫_ℂ • g i
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hu : ‖u‖ ^ 2 ≤ C * S := synthesis_sq_le_of_gram_row g _ hrow
  have hid : (⟪u, f⟫_ℂ).re = S := by
    simp only [u, S, sum_inner, inner_smul_left, Complex.re_sum, Complex.conj_mul',
      ← Complex.ofReal_pow, Complex.ofReal_re]
  have hcs : S ≤ ‖u‖ * ‖f‖ := by
    rw [← hid]
    exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  have hsq : S ^ 2 ≤ C * S * ‖f‖ ^ 2 := by
    calc
      S ^ 2 ≤ (‖u‖ * ‖f‖) ^ 2 := pow_le_pow_left₀ hS hcs 2
      _ = ‖u‖ ^ 2 * ‖f‖ ^ 2 := mul_pow _ _ _
      _ ≤ C * S * ‖f‖ ^ 2 := mul_le_mul_of_nonneg_right hu (sq_nonneg _)
  change S ≤ C * ‖f‖ ^ 2
  by_cases hzero : S = 0
  · rw [hzero]
    positivity
  · have hpos : 0 < S := lt_of_le_of_ne hS (Ne.symm hzero)
    nlinarith

/-- Applying analysis to a finite synthesis is a rectangular Schur operator. -/
theorem cross_gram_sq_le (g : ι → E) (h : κ → E) (c : κ → ℂ)
    {R C : ℝ} (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hrow : ∀ i, ∑ j, ‖⟪g i, h j⟫_ℂ‖ ≤ R)
    (hcol : ∀ j, ∑ i, ‖⟪g i, h j⟫_ℂ‖ ≤ C) :
    (∑ i, ‖⟪g i, ∑ j, c j • h j⟫_ℂ‖ ^ 2) ≤ R * C * ∑ j, ‖c j‖ ^ 2 := by
  simpa only [inner_sum, inner_smul_right, mul_comm] using
    schur_sum_norm_sq_le (fun i j => ⟪g i, h j⟫_ℂ) c hR hC hrow hcol

/-- Cap-localized Bessel comparison: the near coefficients are controlled by
the two Bessel constants, while the off-cap cross Gram matrix pays the squared
Schur tail bound. This is the finite part of (9.8). -/
theorem cap_bessel_sq_le (g : ι → E) (h : κ → E) (c : κ → ℂ)
    (P : κ → Prop) [DecidablePred P] {A B R C : ℝ}
    (hA : 0 ≤ A) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hga : ∀ i, ∑ j, ‖⟪g i, g j⟫_ℂ‖ ≤ A)
    (hgb : ∀ i, ∑ j, ‖⟪h i, h j⟫_ℂ‖ ≤ B)
    (hrow : ∀ i, ∑ j, ‖if P j then (0 : ℂ) else ⟪g i, h j⟫_ℂ‖ ≤ R)
    (hcol : ∀ j, ∑ i, ‖if P j then (0 : ℂ) else ⟪g i, h j⟫_ℂ‖ ≤ C) :
    (∑ i, ‖⟪g i, ∑ j, c j • h j⟫_ℂ‖ ^ 2) ≤
      2 * A * B * (∑ j, if P j then ‖c j‖ ^ 2 else 0) +
        2 * R * C * ∑ j, ‖c j‖ ^ 2 := by
  let near := ∑ j, (if P j then c j else 0) • h j
  let far := ∑ j, (if P j then 0 else c j) • h j
  have hsplit : (∑ j, c j • h j) = near + far := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : P j <;> simp [hj]
  have hnear : (∑ i, ‖⟪g i, near⟫_ℂ‖ ^ 2) ≤
      A * B * (∑ j, if P j then ‖c j‖ ^ 2 else 0) := by
    calc
      _ ≤ A * ‖near‖ ^ 2 := analysis_sq_le_of_gram_row g near hA hga
      _ ≤ A * (B * ∑ j, ‖if P j then c j else 0‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (synthesis_sq_le_of_gram_row h _ hgb) hA
      _ = _ := by
        simp only [apply_ite (fun z : ℂ => ‖z‖), norm_zero, ite_pow, zero_pow two_ne_zero]
        ring
  have hfar : (∑ i, ‖⟪g i, far⟫_ℂ‖ ^ 2) ≤ R * C * ∑ j, ‖c j‖ ^ 2 := by
    convert schur_sum_norm_sq_le
      (fun i j => if P j then 0 else ⟪g i, h j⟫_ℂ) c hR hC hrow hcol using 1
    apply Finset.sum_congr rfl
    intro i _
    congr 2
    simp only [far, inner_sum, inner_smul_right]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : P j <;> simp [hj, mul_comm]
  have hadd (i : ι) : ‖⟪g i, near + far⟫_ℂ‖ ^ 2 ≤
      2 * ‖⟪g i, near⟫_ℂ‖ ^ 2 + 2 * ‖⟪g i, far⟫_ℂ‖ ^ 2 := by
    rw [inner_add_right]
    have htri := norm_add_le (⟪g i, near⟫_ℂ) (⟪g i, far⟫_ℂ)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖⟪g i, near⟫_ℂ‖ - ‖⟪g i, far⟫_ℂ‖)]
  rw [hsplit]
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => hadd i
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  nlinarith

end Submission.Lib.BR3PacketFinite
