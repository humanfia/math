/-
Adapted from: here:root
Original proofs by session x0001.
-/
/- Original binary adaptation of the linear-product bounds from Root/ConicConditioning.lean, by x0001. -/
import Submission.Lib.K4CubicTests.ConicKernels

open MvPolynomial

namespace Submission.Lib.K4CubicTests

/-- A homogeneous binary linear polynomial with its two coefficients displayed. -/
noncomputable def binaryLinearPolynomial (a : Fin 2 → ℝ) : MvPolynomial (Fin 2) ℝ :=
  ∑ i : Fin 2, C (a i) * X i

private theorem coeff_monomial_triple_bound (f g h : Fin 2 → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hf : ∀ i, |f i| ≤ B) (hg : ∀ i, |g i| ≤ B) (hh : ∀ i, |h i| ≤ B)
    (m : Fin 2 →₀ ℕ) (i j k : Fin 2) :
    |((C (f i) * X i) * (C (g j) * X j) * (C (h k) * X k)).coeff m| ≤ B ^ 3 := by
  classical
  simp only [C_mul_X_eq_monomial, monomial_mul_monomial, coeff_monomial]
  split_ifs
  · simp only [abs_mul]
    calc
      |f i| * |g j| * |h k| ≤ B * B * B :=
        mul_le_mul (mul_le_mul (hf i) (hg j) (abs_nonneg _) hB) (hh k)
          (abs_nonneg _) (mul_nonneg hB hB)
      _ = _ := by ring
  · simp only [abs_zero]
    positivity

private theorem binaryLinearPolynomial_triple_expand (f g h : Fin 2 → ℝ) :
    binaryLinearPolynomial f * binaryLinearPolynomial g * binaryLinearPolynomial h =
      ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2,
        (C (f i) * X i) * (C (g j) * X j) * (C (h k) * X k) := by
  unfold binaryLinearPolynomial
  rw [Finset.sum_mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  exact Finset.sum_mul_sum _ _ _ _

private theorem binary_abs_sum_le (f : Fin 2 → ℝ) (B : ℝ) (hf : ∀ i, |f i| ≤ B) :
    |∑ i, f i| ≤ 2 * B := by
  calc
    |∑ i, f i| ≤ ∑ i, |f i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin 2, B := Finset.sum_le_sum fun i _ => hf i
    _ = _ := by simp

private theorem binary_abs_sum_cubed_le (f : Fin 2 → Fin 2 → Fin 2 → ℝ)
    (B : ℝ) (hf : ∀ i j k, |f i j k| ≤ B) :
    |∑ i, ∑ j, ∑ k, f i j k| ≤ 8 * B := by
  have hinner (i j : Fin 2) : |∑ k, f i j k| ≤ 2 * B :=
    binary_abs_sum_le (f i j) B (hf i j)
  have hmid (i : Fin 2) : |∑ j, ∑ k, f i j k| ≤ 2 * (2 * B) :=
    binary_abs_sum_le (fun j => ∑ k, f i j k) (2 * B) (hinner i)
  convert binary_abs_sum_le (fun i => ∑ j, ∑ k, f i j k) (2 * (2 * B)) hmid using 1 <;> ring

/-- A coefficient bound for a product of three linear polynomials. -/
theorem binary_coeff_triple_linear_le (f g h : Fin 2 → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hf : ∀ i, |f i| ≤ B) (hg : ∀ i, |g i| ≤ B) (hh : ∀ i, |h i| ≤ B)
    (m : Fin 2 →₀ ℕ) :
    |(binaryLinearPolynomial f * binaryLinearPolynomial g * binaryLinearPolynomial h).coeff m| ≤ 8 * B ^ 3 := by
  classical
  rw [binaryLinearPolynomial_triple_expand]
  simp only [coeff_sum]
  exact binary_abs_sum_cubed_le _ (B ^ 3) (coeff_monomial_triple_bound f g h B hB hf hg hh m)

/-- The homogeneous line vanishing at a binary projective point. -/
noncomputable def binaryLine (u : Fin 2 → ℝ) : MvPolynomial (Fin 2) ℝ :=
  binaryLinearPolynomial ![-u 1, u 0]

theorem binaryLine_isHomogeneous (u : Fin 2 → ℝ) : (binaryLine u).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X _ _

theorem eval_binaryLine (u x : Fin 2 → ℝ) :
    MvPolynomial.eval x (binaryLine u) = u 0 * x 1 - u 1 * x 0 := by
  simp [binaryLine, binaryLinearPolynomial, Fin.sum_univ_two]
  ring

theorem eval_binaryLine_self (u : Fin 2 → ℝ) : MvPolynomial.eval u (binaryLine u) = 0 := by
  rw [eval_binaryLine]
  ring

noncomputable def binaryCubicSeparator (p : Fin 4 → Fin 2 → ℝ) (i : Fin 4) :
    MvPolynomial (Fin 2) ℝ :=
  binaryLine (p (i.succAbove 0)) * binaryLine (p (i.succAbove 1)) * binaryLine (p (i.succAbove 2))

theorem binaryCubicSeparator_isHomogeneous (p : Fin 4 → Fin 2 → ℝ) (i : Fin 4) :
    (binaryCubicSeparator p i).IsHomogeneous 3 :=
  ((binaryLine_isHomogeneous _).mul (binaryLine_isHomogeneous _)).mul (binaryLine_isHomogeneous _)

theorem eval_binaryCubicSeparator_other (p : Fin 4 → Fin 2 → ℝ) {i j : Fin 4} (hji : j ≠ i) :
    MvPolynomial.eval (p j) (binaryCubicSeparator p i) = 0 := by
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
  fin_cases k <;> simp [binaryCubicSeparator, eval_binaryLine_self]

theorem eval_binaryCubicSeparator_self_ne_zero (p : Fin 4 → Fin 2 → ℝ)
    (hp : ∀ i j : Fin 4, i ≠ j → p i 0 * p j 1 - p i 1 * p j 0 ≠ 0) (i : Fin 4) :
    MvPolynomial.eval (p i) (binaryCubicSeparator p i) ≠ 0 := by
  have hpair (k : Fin 3) : MvPolynomial.eval (p i) (binaryLine (p (i.succAbove k))) ≠ 0 := by
    rw [eval_binaryLine]
    exact hp _ _ (Fin.succAbove_ne _ _)
  simp only [binaryCubicSeparator, map_mul]
  exact mul_ne_zero (mul_ne_zero (hpair 0) (hpair 1)) (hpair 2)

noncomputable def binaryCubicCardinal (p : Fin 4 → Fin 2 → ℝ) (i : Fin 4) :
    MvPolynomial (Fin 2) ℝ :=
  C ((MvPolynomial.eval (p i) (binaryCubicSeparator p i))⁻¹) * binaryCubicSeparator p i

theorem binaryCubicCardinal_isHomogeneous (p : Fin 4 → Fin 2 → ℝ) (i : Fin 4) :
    (binaryCubicCardinal p i).IsHomogeneous 3 := (binaryCubicSeparator_isHomogeneous p i).C_mul _

theorem eval_binaryCubicCardinal (p : Fin 4 → Fin 2 → ℝ)
    (hp : ∀ i j : Fin 4, i ≠ j → p i 0 * p j 1 - p i 1 * p j 0 ≠ 0) (i j : Fin 4) :
    MvPolynomial.eval (p j) (binaryCubicCardinal p i) = if i = j then 1 else 0 := by
  classical
  by_cases hij : i = j
  · subst j
    simp [binaryCubicCardinal, eval_binaryCubicSeparator_self_ne_zero p hp i]
  · simp [binaryCubicCardinal, eval_binaryCubicSeparator_other p (Ne.symm hij), hij]

noncomputable def evaluateBinaryCubics (p : Fin 4 → Fin 2 → ℝ) :
    MvPolynomial.homogeneousSubmodule (Fin 2) ℝ 3 →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun F i := MvPolynomial.eval (p i) F.val
  map_add' F G := by ext i; simp
  map_smul' r F := by ext i; simp

theorem evaluateBinaryCubics_surjective (p : Fin 4 → Fin 2 → ℝ)
    (hp : ∀ i j : Fin 4, i ≠ j → p i 0 * p j 1 - p i 1 * p j 0 ≠ 0) :
    Function.Surjective (evaluateBinaryCubics p) := by
  classical
  intro y
  let F := ∑ i : Fin 4, C (y i) * binaryCubicCardinal p i
  have hF : F.IsHomogeneous 3 := IsHomogeneous.sum _ _ _ fun i _ =>
    (binaryCubicCardinal_isHomogeneous p i).C_mul _
  refine ⟨⟨F, hF⟩, ?_⟩
  ext j
  simp [evaluateBinaryCubics, F, eval_binaryCubicCardinal p hp, Finset.sum_ite_eq']

theorem evaluateBinaryCubics_injective (p : Fin 4 → Fin 2 → ℝ)
    (hp : ∀ i j : Fin 4, i ≠ j → p i 0 * p j 1 - p i 1 * p j 0 ≠ 0) :
    Function.Injective (evaluateBinaryCubics p) := by
  letI := homogeneousSubmodule_finiteDimensional 2 3
  have hdim : Module.finrank ℝ (MvPolynomial.homogeneousSubmodule (Fin 2) ℝ 3) =
      Module.finrank ℝ (Fin 4 → ℝ) := by
    rw [finrank_homogeneousSubmodule]
    norm_num [Nat.choose]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr
    (evaluateBinaryCubics_surjective p hp)

set_option maxHeartbeats 800000 in
theorem binary_cubic_interpolation_identity (p : Fin 4 → Fin 2 → ℝ)
    (hp : ∀ i j : Fin 4, i ≠ j → p i 0 * p j 1 - p i 1 * p j 0 ≠ 0)
    (F : MvPolynomial (Fin 2) ℝ) (hF : F.IsHomogeneous 3) :
    F = ∑ i : Fin 4, C (MvPolynomial.eval (p i) F) * binaryCubicCardinal p i := by
  classical
  let R := ∑ i : Fin 4, C (MvPolynomial.eval (p i) F) * binaryCubicCardinal p i
  have hR : R.IsHomogeneous 3 := IsHomogeneous.sum _ _ _ fun i _ =>
    (binaryCubicCardinal_isHomogeneous p i).C_mul _
  have hvals (j : Fin 4) : MvPolynomial.eval (p j) R = MvPolynomial.eval (p j) F := by
    simp [R, eval_binaryCubicCardinal p hp, Finset.sum_ite_eq']
  exact congrArg Subtype.val (evaluateBinaryCubics_injective p hp
    (show evaluateBinaryCubics p ⟨F, hF⟩ = evaluateBinaryCubics p ⟨R, hR⟩ from funext fun j => (hvals j).symm))

theorem coeff_binaryCubicSeparator_le (p : Fin 4 → Fin 2 → ℝ)
    (A : ℝ) (hA : 0 ≤ A) (hcoord : ∀ i j, |p i j| ≤ A) (i : Fin 4) (m : Fin 2 →₀ ℕ) :
    |(binaryCubicSeparator p i).coeff m| ≤ 8 * A ^ 3 := by
  have hc (j : Fin 4) : ∀ k : Fin 2, |(![-p j 1, p j 0]) k| ≤ A := by
    intro k
    fin_cases k
    · simpa using hcoord j 1
    · simpa using hcoord j 0
  exact binary_coeff_triple_linear_le _ _ _ A hA (hc _) (hc _) (hc _) m

theorem abs_eval_binaryCubicSeparator_ge (p : Fin 4 → Fin 2 → ℝ)
    (κ : ℝ) (hκ : 0 < κ)
    (hp : ∀ i j : Fin 4, i ≠ j → κ ≤ |p i 0 * p j 1 - p i 1 * p j 0|) (i : Fin 4) :
    κ ^ 3 ≤ |MvPolynomial.eval (p i) (binaryCubicSeparator p i)| := by
  have hpair (k : Fin 3) : κ ≤ |MvPolynomial.eval (p i) (binaryLine (p (i.succAbove k)))| := by
    rw [eval_binaryLine]
    exact hp _ _ (Fin.succAbove_ne _ _)
  simp only [binaryCubicSeparator, map_mul, abs_mul]
  calc
    κ ^ 3 = κ * κ * κ := by ring
    _ ≤ _ := by gcongr <;> exact hpair _

theorem coeff_binaryCubicCardinal_le (p : Fin 4 → Fin 2 → ℝ)
    (A κ : ℝ) (hA : 0 ≤ A) (hκ : 0 < κ) (hcoord : ∀ i j, |p i j| ≤ A)
    (hp : ∀ i j : Fin 4, i ≠ j → κ ≤ |p i 0 * p j 1 - p i 1 * p j 0|)
    (i : Fin 4) (m : Fin 2 →₀ ℕ) : |(binaryCubicCardinal p i).coeff m| ≤ 8 * A ^ 3 / κ ^ 3 := by
  have hinv : |MvPolynomial.eval (p i) (binaryCubicSeparator p i)|⁻¹ ≤ (κ ^ 3)⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le (pow_pos hκ 3)
      (abs_eval_binaryCubicSeparator_ge p κ hκ hp i)
  simp only [binaryCubicCardinal, coeff_C_mul, abs_mul, abs_inv]
  calc
    _ ≤ (κ ^ 3)⁻¹ * (8 * A ^ 3) := mul_le_mul hinv (coeff_binaryCubicSeparator_le p A hA hcoord i m)
      (abs_nonneg _) (by positivity)
    _ = _ := by ring

/-- Four pairwise independent directions determine a homogeneous binary
cubic with an explicit polynomial inverse bound. -/
theorem binary_cubic_coefficients_le (p : Fin 4 → Fin 2 → ℝ)
    (A κ ε : ℝ) (hA : 0 ≤ A) (hκ : 0 < κ) (hε : 0 ≤ ε) (hcoord : ∀ i j, |p i j| ≤ A)
    (hp : ∀ i j : Fin 4, i ≠ j → κ ≤ |p i 0 * p j 1 - p i 1 * p j 0|)
    (F : MvPolynomial (Fin 2) ℝ) (hF : F.IsHomogeneous 3)
    (hsmall : ∀ i, |MvPolynomial.eval (p i) F| ≤ ε) (m : Fin 2 →₀ ℕ) :
    |F.coeff m| ≤ 32 * A ^ 3 / κ ^ 3 * ε := by
  classical
  have hpne (i j : Fin 4) (hij : i ≠ j) : p i 0 * p j 1 - p i 1 * p j 0 ≠ 0 :=
    abs_pos.mp (hκ.trans_le (hp i j hij))
  have heq := congrArg (fun G : MvPolynomial (Fin 2) ℝ => G.coeff m)
    (binary_cubic_interpolation_identity p hpne F hF)
  simp only [coeff_sum, coeff_C_mul] at heq
  calc
    |F.coeff m| = |∑ i : Fin 4, MvPolynomial.eval (p i) F * (binaryCubicCardinal p i).coeff m| :=
      congrArg abs heq
    _ ≤ ∑ i : Fin 4, |MvPolynomial.eval (p i) F * (binaryCubicCardinal p i).coeff m| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin 4, ε * (8 * A ^ 3 / κ ^ 3) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul]
      exact mul_le_mul (hsmall i) (coeff_binaryCubicCardinal_le p A κ hA hκ hcoord hp i m)
        (abs_nonneg _) hε
    _ = _ := by simp; ring

/-- With reciprocal-power separation the binary interpolation loss is a
single fixed power of the coordinate bound. -/
theorem binary_cubic_coefficients_le_power (p : Fin 4 → Fin 2 → ℝ)
    (A ε : ℝ) (hA : 2 ≤ A) (hε : 0 ≤ ε) (hcoord : ∀ i j, |p i j| ≤ A)
    (hp : ∀ i j : Fin 4, i ≠ j → A⁻¹ ≤ |p i 0 * p j 1 - p i 1 * p j 0|)
    (F : MvPolynomial (Fin 2) ℝ) (hF : F.IsHomogeneous 3)
    (hsmall : ∀ i, |MvPolynomial.eval (p i) F| ≤ ε) (m : Fin 2 →₀ ℕ) :
    |F.coeff m| ≤ A ^ 11 * ε := by
  have hApos : 0 < A := by linarith
  have hC : (32 : ℝ) ≤ A ^ 5 :=
    (show (32 : ℝ) ≤ 2 ^ 5 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hA 5)
  calc
    _ ≤ 32 * A ^ 3 / (A⁻¹) ^ 3 * ε :=
      binary_cubic_coefficients_le p A A⁻¹ ε hApos.le (inv_pos.mpr hApos) hε hcoord hp F hF hsmall m
    _ = 32 * A ^ 6 * ε := by simp only [div_eq_mul_inv, inv_pow, inv_inv]; ring
    _ ≤ A ^ 5 * A ^ 6 * ε := by gcongr
    _ = _ := by ring

/-- The scalar-model form of binary interpolation, for four separated
slopes and the associated directions `(1,v)`. -/
theorem binary_cubic_coefficients_le_of_slopes (v : Fin 4 → ℝ)
    (A κ ε : ℝ) (hA : 1 ≤ A) (hκ : 0 < κ) (hε : 0 ≤ ε)
    (hv : ∀ i, |v i| ≤ A) (hsep : ∀ i j, i ≠ j → κ ≤ |v j - v i|)
    (F : MvPolynomial (Fin 2) ℝ) (hF : F.IsHomogeneous 3)
    (hsmall : ∀ i, |MvPolynomial.eval ![1, v i] F| ≤ ε) (m : Fin 2 →₀ ℕ) :
    |F.coeff m| ≤ 32 * A ^ 3 / κ ^ 3 * ε := by
  apply binary_cubic_coefficients_le (fun i => ![1, v i]) A κ ε (by linarith) hκ hε _ _ F hF hsmall m
  · intro i j
    fin_cases j
    · simpa using hA
    · simpa using hv i
  · intro i j hij
    simpa using hsep i j hij

end Submission.Lib.K4CubicTests
