import Mathlib
import Submission.Obl.k4_matched_pair_representative_realization.Interface

/-!
# The representative test in model coordinates

`rescale T j κ c u Q B P` is the test `P` of the normalized frame (base coordinates and the
scaled hidden coordinate `B w`) written in the model coordinates `(t, y₁, y₂, w)` of `x`.
-/

namespace Submission.Obl.k4_matched_pair_representative_realization

open Submission.Obl.k4_quadratic_atlas_normalization MvPolynomial

/-- The substitution taking model coordinates `(t, y₁, y₂, w)` to `(base, B w)`. -/
noncomputable def frameSub (T : ℕ) (j κ : ℝ) (c u : EuclideanSpace ℝ (Fin 2))
    (Q : Matrix (Fin 2) (Fin 2) ℝ) (B : ℝ) : Fin 4 → MvPolynomial (Fin 4) ℝ :=
  ![C ((2 : ℝ) ^ T / (100 * κ)) * X 0 - C ((j + 1 / 2) / (100 * κ)),
    C (Q⁻¹ 0 0 / (100 * κ)) * (X 1 - C (c 0) - C (u 0) * X 0) +
      C (Q⁻¹ 0 1 / (100 * κ)) * (X 2 - C (c 1) - C (u 1) * X 0),
    C (Q⁻¹ 1 0 / (100 * κ)) * (X 1 - C (c 0) - C (u 0) * X 0) +
      C (Q⁻¹ 1 1 / (100 * κ)) * (X 2 - C (c 1) - C (u 1) * X 0),
    C B * X 3]

/-- The test `P` of the normalized frame, in model coordinates. -/
noncomputable def rescale (T : ℕ) (j κ : ℝ) (c u : EuclideanSpace ℝ (Fin 2))
    (Q : Matrix (Fin 2) (Fin 2) ℝ) (B : ℝ) (P : MvPolynomial (Fin 4) ℝ) :
    MvPolynomial (Fin 4) ℝ :=
  aeval (frameSub T j κ c u Q B) P

/-- The frame point of a trajectory at time `t`: base coordinates and scaled hidden value. -/
noncomputable def framePt (T : ℕ) (j κ : ℝ) (c u : EuclideanSpace ℝ (Fin 2))
    (Q : Matrix (Fin 2) (Fin 2) ℝ) (B : ℝ) (l : ℕ × (Fin 6 → ℝ)) (t : ℝ) : Fin 4 → ℝ :=
  Fin.snoc (fun i : Fin 3 => base T j κ c u Q l t i) (B * x l t 3)

/-! ### Generic helpers on real multivariate polynomials -/

section Generic

variable {σ τ : Type*}

/-- Evaluating a substituted polynomial is evaluating at the evaluated substitution. -/
private theorem eval_aeval_eq (g : σ → MvPolynomial τ ℝ) (v : τ → ℝ) (P : MvPolynomial σ ℝ) :
    eval v (aeval g P) = eval (fun i => eval v (g i)) P := by
  rw [aeval_eq_bind₁, eval, eval₂Hom_bind₁]
  rfl

/-- A substitution by polynomials of total degree at most one does not raise total degree. -/
private theorem totalDegree_aeval_le_of_le_one (g : σ → MvPolynomial τ ℝ)
    (hg : ∀ i, (g i).totalDegree ≤ 1) (P : MvPolynomial σ ℝ) :
    (aeval g P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun m hm => ?_
  rw [aeval_monomial, algebraMap_eq]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ i ∈ m.support, (g i ^ m i).totalDegree ≤ ∑ i ∈ m.support, m i :=
        Finset.sum_le_sum fun i _ =>
          (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m i) (hg i))
    _ ≤ P.totalDegree := le_totalDegree hm

private theorem totalDegree_C_mul_X_le_one (a : ℝ) (k : σ) :
    (C a * X k : MvPolynomial σ ℝ).totalDegree ≤ 1 :=
  (totalDegree_mul _ _).trans (by simp)

private theorem totalDegree_C_mul_le_one {p : MvPolynomial σ ℝ} (a : ℝ)
    (hp : p.totalDegree ≤ 1) : (C a * p).totalDegree ≤ 1 :=
  (totalDegree_mul _ _).trans (by simpa using hp)

private theorem totalDegree_add_le_one {p q : MvPolynomial σ ℝ} (hp : p.totalDegree ≤ 1)
    (hq : q.totalDegree ≤ 1) : (p + q).totalDegree ≤ 1 :=
  (totalDegree_add _ _).trans (max_le hp hq)

private theorem totalDegree_sub_le_one {p q : MvPolynomial σ ℝ} (hp : p.totalDegree ≤ 1)
    (hq : q.totalDegree ≤ 1) : (p - q).totalDegree ≤ 1 :=
  (totalDegree_sub _ _).trans (max_le hp hq)

private theorem totalDegree_X_le_one (k : σ) : (X k : MvPolynomial σ ℝ).totalDegree ≤ 1 := by
  simp

private theorem totalDegree_C_le_one (a : ℝ) : (C a : MvPolynomial σ ℝ).totalDegree ≤ 1 := by
  simp

/-- The `ℓ¹` size of the coefficients of a real polynomial. -/
private noncomputable def coeffL1 (p : MvPolynomial σ ℝ) : ℝ := ∑ m ∈ p.support, |p.coeff m|

private theorem coeffL1_nonneg (p : MvPolynomial σ ℝ) : 0 ≤ coeffL1 p :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

private theorem coeffL1_eq_of_subset (p : MvPolynomial σ ℝ) {s : Finset (σ →₀ ℕ)}
    (h : p.support ⊆ s) : coeffL1 p = ∑ m ∈ s, |p.coeff m| := by
  unfold coeffL1
  apply Finset.sum_subset h
  intro m _ hm
  rw [notMem_support_iff.mp hm, abs_zero]

private theorem abs_coeff_le_coeffL1 (p : MvPolynomial σ ℝ) (m : σ →₀ ℕ) :
    |p.coeff m| ≤ coeffL1 p := by
  by_cases hm : m ∈ p.support
  · exact Finset.single_le_sum (f := fun m => |p.coeff m|) (fun _ _ => abs_nonneg _) hm
  · rw [notMem_support_iff.mp hm, abs_zero]
    exact coeffL1_nonneg p

private theorem coeffL1_add (p q : MvPolynomial σ ℝ) :
    coeffL1 (p + q) ≤ coeffL1 p + coeffL1 q := by
  classical
  rw [coeffL1_eq_of_subset (p + q) support_add,
    coeffL1_eq_of_subset p (Finset.subset_union_left (s₂ := q.support)),
    coeffL1_eq_of_subset q (Finset.subset_union_right (s₁ := p.support)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [show (p + q).coeff m = p.coeff m + q.coeff m by simp]
  exact abs_add_le _ _

private theorem coeffL1_neg (p : MvPolynomial σ ℝ) : coeffL1 (-p) = coeffL1 p := by
  simp [coeffL1]

private theorem coeffL1_sub (p q : MvPolynomial σ ℝ) :
    coeffL1 (p - q) ≤ coeffL1 p + coeffL1 q := by
  rw [sub_eq_add_neg, ← coeffL1_neg q]
  exact coeffL1_add p (-q)

private theorem coeffL1_monomial (m : σ →₀ ℕ) (a : ℝ) : coeffL1 (monomial m a) = |a| := by
  classical
  rw [coeffL1_eq_of_subset _ support_monomial_subset, Finset.sum_singleton]
  simp

private theorem coeffL1_C (a : ℝ) : coeffL1 (C a : MvPolynomial σ ℝ) = |a| := by
  rw [C_apply, coeffL1_monomial]

private theorem coeffL1_one : coeffL1 (1 : MvPolynomial σ ℝ) = 1 := by
  rw [← C_1, coeffL1_C, abs_one]

private theorem coeffL1_X (k : σ) : coeffL1 (X k : MvPolynomial σ ℝ) = 1 := by
  rw [X, coeffL1_monomial, abs_one]

private theorem coeffL1_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℝ) :
    coeffL1 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, coeffL1 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeffL1]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (coeffL1_add _ _).trans (by linarith)

private theorem coeffL1_mul (p q : MvPolynomial σ ℝ) :
    coeffL1 (p * q) ≤ coeffL1 p * coeffL1 q := by
  classical
  conv_lhs => rw [p.as_sum, q.as_sum, Finset.sum_mul_sum]
  refine (coeffL1_sum _ _).trans ?_
  rw [coeffL1, coeffL1, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun m _ => ?_
  refine (coeffL1_sum _ _).trans ?_
  refine Finset.sum_le_sum fun n _ => ?_
  rw [monomial_mul_monomial, coeffL1_monomial, abs_mul]

private theorem coeffL1_pow (p : MvPolynomial σ ℝ) (k : ℕ) : coeffL1 (p ^ k) ≤ coeffL1 p ^ k := by
  induction k with
  | zero => simp [coeffL1_one]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (coeffL1_mul _ _).trans (mul_le_mul_of_nonneg_right ih (coeffL1_nonneg p))

private theorem coeffL1_prod {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℝ) :
    coeffL1 (∏ i ∈ s, f i) ≤ ∏ i ∈ s, coeffL1 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeffL1_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (coeffL1_mul _ _).trans (mul_le_mul_of_nonneg_left ih (coeffL1_nonneg _))

private theorem coeffL1_aeval (g : σ → MvPolynomial τ ℝ) (P : MvPolynomial σ ℝ) :
    coeffL1 (aeval g P) ≤
      ∑ m ∈ P.support, |P.coeff m| * ∏ i ∈ m.support, coeffL1 (g i) ^ m i := by
  classical
  conv_lhs => rw [P.as_sum, map_sum]
  refine (coeffL1_sum _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [aeval_monomial, algebraMap_eq]
  refine (coeffL1_mul _ _).trans ?_
  rw [coeffL1_C]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  refine (coeffL1_prod _ _).trans ?_
  exact Finset.prod_le_prod₀ (fun i _ => coeffL1_nonneg _) (fun i _ => coeffL1_pow _ _)

private theorem coeffL1_C_mul_X_sub_C_le (a b : ℝ) (k : σ) :
    coeffL1 (C a * X k - C b : MvPolynomial σ ℝ) ≤ |a| + |b| := by
  refine (coeffL1_sub _ _).trans ?_
  have h := coeffL1_mul (C a) (X k : MvPolynomial σ ℝ)
  rw [coeffL1_C, coeffL1_X, mul_one] at h
  rw [coeffL1_C]
  linarith

private theorem coeffL1_C_mul_lin_le (a b d : ℝ) (k m : σ) :
    coeffL1 (C a * (X k - C b - C d * X m) : MvPolynomial σ ℝ) ≤ |a| * (1 + |b| + |d|) := by
  refine (coeffL1_mul _ _).trans ?_
  rw [coeffL1_C]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg a)
  have h1 := coeffL1_sub (X k - C b : MvPolynomial σ ℝ) (C d * X m)
  have h2 := coeffL1_sub (X k : MvPolynomial σ ℝ) (C b)
  have h3 := coeffL1_mul (C d) (X m : MvPolynomial σ ℝ)
  rw [coeffL1_X, coeffL1_C] at h2
  rw [coeffL1_C, coeffL1_X, mul_one] at h3
  linarith

end Generic

/-- The derivative in the last coordinate of the evaluation of a polynomial. -/
private theorem hasDerivAt_eval_update (R : MvPolynomial (Fin 4) ℝ) (v : Fin 4 → ℝ) (w : ℝ) :
    HasDerivAt (fun w => eval (Function.update v 3 w) R)
      (eval (Function.update v 3 w) (pderiv (3 : Fin 4) R)) w := by
  induction R using MvPolynomial.induction_on generalizing w with
  | C a => simpa [pderiv_C] using hasDerivAt_const w a
  | add p q hp hq =>
    have := (hp w).add (hq w)
    simp only [map_add]
    exact this
  | mul_X p i hp =>
    by_cases hi : i = 3
    · subst hi
      have := (hp w).mul (hasDerivAt_id' w)
      simp only [map_mul, map_add, eval_X, Function.update_self, pderiv_mul, pderiv_X_self,
        mul_one]
      convert this using 1
      ring
    · have := (hp w).mul (hasDerivAt_const w (v i))
      simp only [map_mul, eval_X, Function.update_of_ne hi, pderiv_mul, pderiv_X_of_ne hi,
        mul_zero, add_zero]
      convert this using 1
      simp

private theorem hasDerivAt_eval_snoc (R : MvPolynomial (Fin 4) ℝ) (z : Fin 3 → ℝ) (w : ℝ) :
    HasDerivAt (fun w => eval (Fin.snoc z w : Fin 4 → ℝ) R)
      (eval (Fin.snoc z w : Fin 4 → ℝ) (pderiv (3 : Fin 4) R)) w := by
  have h := hasDerivAt_eval_update R (Fin.snoc z 0 : Fin 4 → ℝ) w
  have e : ∀ w' : ℝ, Function.update (Fin.snoc z 0 : Fin 4 → ℝ) 3 w' = Fin.snoc z w' :=
    fun w' => by rw [show (3 : Fin 4) = Fin.last 3 from rfl, Fin.update_snoc_last]
  simpa only [e] using h

/-- A test of total degree at most two has vanishing third hidden derivative. -/
private theorem pderiv_three_eq_zero (P : MvPolynomial (Fin 4) ℝ) (hP : P.totalDegree ≤ 2) :
    pderiv (3 : Fin 4) (pderiv (3 : Fin 4) (pderiv (3 : Fin 4) P)) = 0 := by
  ext m
  rw [coeff_pderiv, coeff_pderiv, coeff_pderiv]
  have h : P.coeff (m + Finsupp.single 3 1 + Finsupp.single 3 1 + Finsupp.single 3 1) = 0 := by
    apply coeff_eq_zero_of_totalDegree_lt
    change P.totalDegree < Finsupp.degree _
    simp only [map_add, Finsupp.degree_single]
    omega
  rw [h]
  simp

/-- The frozen `disc` evaluated at `z` is the hidden discriminant at the point `(z, 0)`. -/
private theorem eval_disc (P : MvPolynomial (Fin 4) ℝ) (z : Fin 3 → ℝ) :
    eval z (disc P) = eval (Fin.snoc z 0 : Fin 4 → ℝ)
      ((pderiv (3 : Fin 4) P) ^ 2 - 2 * pderiv (3 : Fin 4) (pderiv (3 : Fin 4) P) * P) := by
  unfold disc
  rw [eval₂Hom_C_eq_bind₁, ← aeval_eq_bind₁, AlgHom.coe_toRingHom, eval_aeval_eq]
  congr 2
  funext i
  refine Fin.lastCases ?_ (fun k => ?_) i
  · simp only [Fin.lastCases_last, Fin.snoc_last, map_zero]
  · simp only [Fin.lastCases_castSucc, Fin.snoc_castSucc, eval_X]

variable {T : ℕ} {j κ : ℝ} {c u : EuclideanSpace ℝ (Fin 2)} {Q : Matrix (Fin 2) (Fin 2) ℝ}
  {B : ℝ}

private theorem eval_frameSub_x (l : ℕ × (Fin 6 → ℝ)) (t : ℝ) :
    (fun i => eval (x l t) (frameSub T j κ c u Q B i)) = framePt T j κ c u Q B l t := by
  funext i
  fin_cases i
  · simp [frameSub, framePt, base, x]
    ring
  · simp [frameSub, framePt, base, x, y, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.vecHead, Matrix.vecTail]
    ring
  · simp [frameSub, framePt, base, x, y, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.vecHead, Matrix.vecTail]
    ring
  · simp [frameSub, framePt, base, x]

theorem eval_rescale (P : MvPolynomial (Fin 4) ℝ) (l : ℕ × (Fin 6 → ℝ)) (t : ℝ) :
    eval (x l t) (rescale T j κ c u Q B P) = eval (framePt T j κ c u Q B l t) P := by
  rw [rescale, eval_aeval_eq, eval_frameSub_x]

private theorem pderiv_frameSub (i : Fin 4) :
    pderiv (3 : Fin 4) (frameSub T j κ c u Q B i) =
      C B * aeval (frameSub T j κ c u Q B)
        (pderiv (3 : Fin 4) (X i : MvPolynomial (Fin 4) ℝ)) := by
  fin_cases i <;> simp [frameSub, pderiv_X]

/-- The hidden derivative of the rescaled test is `B` times the rescaled hidden derivative. -/
private theorem pderiv_rescale (P : MvPolynomial (Fin 4) ℝ) :
    pderiv (3 : Fin 4) (rescale T j κ c u Q B P) =
      C B * rescale T j κ c u Q B (pderiv (3 : Fin 4) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [rescale]
  | add p q hp hq =>
    simp only [rescale] at hp hq ⊢
    rw [map_add, map_add, hp, hq, map_add, map_add, mul_add]
  | mul_X p i hp =>
    simp only [rescale] at hp ⊢
    rw [map_mul, aeval_X, pderiv_mul, hp, pderiv_frameSub, pderiv_mul, map_add, map_mul, map_mul,
      aeval_X]
    ring

theorem eval_pderiv_rescale (P : MvPolynomial (Fin 4) ℝ) (l : ℕ × (Fin 6 → ℝ)) (t : ℝ) :
    eval (x l t) (pderiv (3 : Fin 4) (rescale T j κ c u Q B P)) =
      B * eval (framePt T j κ c u Q B l t) (pderiv (3 : Fin 4) P) := by
  rw [pderiv_rescale, map_mul, eval_C, eval_rescale]

theorem eval_pderiv_pderiv_rescale (P : MvPolynomial (Fin 4) ℝ) (l : ℕ × (Fin 6 → ℝ))
    (t : ℝ) :
    eval (x l t) (pderiv (3 : Fin 4) (pderiv (3 : Fin 4) (rescale T j κ c u Q B P))) =
      B ^ 2 * eval (framePt T j κ c u Q B l t) (pderiv (3 : Fin 4) (pderiv (3 : Fin 4) P)) := by
  rw [pderiv_rescale, pderiv_C_mul, pderiv_rescale, map_mul, map_mul, eval_C, eval_rescale]
  ring

private theorem totalDegree_frameSub_le (i : Fin 4) :
    (frameSub T j κ c u Q B i).totalDegree ≤ 1 := by
  have hlin : ∀ (a b d : ℝ) (k m : Fin 4),
      (C a * (X k - C b - C d * X m) : MvPolynomial (Fin 4) ℝ).totalDegree ≤ 1 :=
    fun a b d k m => totalDegree_C_mul_le_one a
      (totalDegree_sub_le_one (totalDegree_sub_le_one (totalDegree_X_le_one k)
        (totalDegree_C_le_one b)) (totalDegree_C_mul_X_le_one d m))
  fin_cases i
  · exact totalDegree_sub_le_one (totalDegree_C_mul_X_le_one _ _) (totalDegree_C_le_one _)
  · exact totalDegree_add_le_one (hlin _ _ _ _ _) (hlin _ _ _ _ _)
  · exact totalDegree_add_le_one (hlin _ _ _ _ _) (hlin _ _ _ _ _)
  · exact totalDegree_C_mul_X_le_one _ _

theorem totalDegree_rescale_le (P : MvPolynomial (Fin 4) ℝ) :
    (rescale T j κ c u Q B P).totalDegree ≤ P.totalDegree :=
  totalDegree_aeval_le_of_le_one _ totalDegree_frameSub_le P

/-- The hidden discriminant of a test of degree at most two does not depend on the hidden
value, and equals the frozen `disc` at the base point. -/
theorem disc_eval_snoc (P : MvPolynomial (Fin 4) ℝ) (hP : P.totalDegree ≤ 2) (z : Fin 3 → ℝ)
    (w : ℝ) :
    (eval (Fin.snoc z w : Fin 4 → ℝ) (pderiv (3 : Fin 4) P)) ^ 2 -
        2 * eval (Fin.snoc z w : Fin 4 → ℝ) (pderiv (3 : Fin 4) (pderiv (3 : Fin 4) P)) *
          eval (Fin.snoc z w : Fin 4 → ℝ) P = eval z (disc P) := by
  have h0 := fun w => hasDerivAt_eval_snoc P z w
  have h1 := fun w => hasDerivAt_eval_snoc (pderiv (3 : Fin 4) P) z w
  have h2 := fun w => hasDerivAt_eval_snoc (pderiv (3 : Fin 4) (pderiv (3 : Fin 4) P)) z w
  simp only [pderiv_three_eq_zero P hP, map_zero] at h2
  set g : ℝ → ℝ := fun w =>
    (eval (Fin.snoc z w : Fin 4 → ℝ) (pderiv (3 : Fin 4) P)) ^ 2 -
        2 * eval (Fin.snoc z w : Fin 4 → ℝ) (pderiv (3 : Fin 4) (pderiv (3 : Fin 4) P)) *
          eval (Fin.snoc z w : Fin 4 → ℝ) P with hg_def
  have hg : ∀ w, HasDerivAt g 0 w := by
    intro w
    have := ((h1 w).pow 2).sub (((h2 w).const_mul 2).mul (h0 w))
    convert this using 1
    simp
    ring
  have hconst := is_const_of_deriv_eq_zero (fun w => (hg w).differentiableAt)
    (fun w => (hg w).deriv) w 0
  change g w = _
  rw [hconst, eval_disc]
  simp [hg_def]

theorem disc_rescale (P : MvPolynomial (Fin 4) ℝ) (hP : P.totalDegree ≤ 2)
    (l : ℕ × (Fin 6 → ℝ)) (t : ℝ) :
    (eval (x l t) (pderiv (3 : Fin 4) (rescale T j κ c u Q B P))) ^ 2 -
        2 * eval (x l t) (pderiv (3 : Fin 4) (pderiv (3 : Fin 4) (rescale T j κ c u Q B P))) *
          eval (x l t) (rescale T j κ c u Q B P) =
      B ^ 2 * eval (fun i : Fin 3 => base T j κ c u Q l t i) (disc P) := by
  rw [eval_pderiv_rescale, eval_pderiv_pderiv_rescale, eval_rescale]
  have h : (eval (framePt T j κ c u Q B l t) (pderiv (3 : Fin 4) P)) ^ 2 -
        2 * eval (framePt T j κ c u Q B l t) (pderiv (3 : Fin 4) (pderiv (3 : Fin 4) P)) *
          eval (framePt T j κ c u Q B l t) P =
      eval (fun i : Fin 3 => base T j κ c u Q l t i) (disc P) :=
    disc_eval_snoc P hP (fun i : Fin 3 => base T j κ c u Q l t i) (B * x l t 3)
  rw [← h]
  ring

private theorem abs_div_hundred_le {r Z κ : ℝ} (hr : |r| ≤ Z) (hκ : 1 ≤ κ) :
    |r / (100 * κ)| ≤ Z := by
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 100 * κ)]
  exact (div_le_self (abs_nonneg r) (by linarith)).trans hr

private theorem coeffL1_frameSub_le {Z : ℝ} (hZ : 1 ≤ Z) (hκ : 1 ≤ κ) (hT : (2 : ℝ) ^ T ≤ Z)
    (hj : |j| ≤ Z) (hQ : ∀ i k, |Q⁻¹ i k| ≤ Z) (hc : ∀ i, |c i| ≤ Z) (hu : ∀ i, |u i| ≤ Z)
    (hB : |B| ≤ Z) (i : Fin 4) : coeffL1 (frameSub T j κ c u Q B i) ≤ 16 * Z ^ 2 := by
  have hZ0 : 0 ≤ Z := by linarith
  have hZZ : Z ≤ Z ^ 2 := by nlinarith
  have hlin : ∀ (a b d : ℝ) (k m : Fin 4), |a| ≤ Z → |b| ≤ Z → |d| ≤ Z →
      coeffL1 (C a * (X k - C b - C d * X m) : MvPolynomial (Fin 4) ℝ) ≤ Z * (1 + 2 * Z) := by
    intro a b d k m ha hb hd
    refine (coeffL1_C_mul_lin_le a b d k m).trans ?_
    exact mul_le_mul ha (by linarith) (by positivity) hZ0
  fin_cases i
  · change coeffL1 (C ((2 : ℝ) ^ T / (100 * κ)) * X 0 - C ((j + 1 / 2) / (100 * κ))) ≤ _
    refine (coeffL1_C_mul_X_sub_C_le _ _ _).trans ?_
    have h1 : |(2 : ℝ) ^ T / (100 * κ)| ≤ Z :=
      abs_div_hundred_le (by rw [abs_of_pos (by positivity)]; exact hT) hκ
    have h2 : |(j + 1 / 2) / (100 * κ)| ≤ 2 * Z :=
      abs_div_hundred_le ((abs_add_le _ _).trans
        (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith)) hκ
    nlinarith
  · change coeffL1 (C (Q⁻¹ 0 0 / (100 * κ)) * (X 1 - C (c 0) - C (u 0) * X 0) +
      C (Q⁻¹ 0 1 / (100 * κ)) * (X 2 - C (c 1) - C (u 1) * X 0)) ≤ _
    refine (coeffL1_add _ _).trans ?_
    have h1 := hlin _ _ _ 1 0 (abs_div_hundred_le (hQ 0 0) hκ) (hc 0) (hu 0)
    have h2 := hlin _ _ _ 2 0 (abs_div_hundred_le (hQ 0 1) hκ) (hc 1) (hu 1)
    nlinarith
  · change coeffL1 (C (Q⁻¹ 1 0 / (100 * κ)) * (X 1 - C (c 0) - C (u 0) * X 0) +
      C (Q⁻¹ 1 1 / (100 * κ)) * (X 2 - C (c 1) - C (u 1) * X 0)) ≤ _
    refine (coeffL1_add _ _).trans ?_
    have h1 := hlin _ _ _ 1 0 (abs_div_hundred_le (hQ 1 0) hκ) (hc 0) (hu 0)
    have h2 := hlin _ _ _ 2 0 (abs_div_hundred_le (hQ 1 1) hκ) (hc 1) (hu 1)
    nlinarith
  · change coeffL1 (C B * X 3) ≤ _
    have h := coeffL1_mul (C B) (X 3 : MvPolynomial (Fin 4) ℝ)
    rw [coeffL1_C, coeffL1_X, mul_one] at h
    nlinarith

/-- A polynomial in four variables of total degree at most two has at most `3 ^ 4` monomials. -/
private theorem card_support_le_of_totalDegree_le_two (P : MvPolynomial (Fin 4) ℝ)
    (hP : P.totalDegree ≤ 2) : P.support.card ≤ 81 := by
  have h := Finset.card_le_card_of_injOn (s := P.support)
    (t := Fintype.piFinset fun _ : Fin 4 => Finset.range 3) (fun m => (⇑m : Fin 4 → ℕ))
    (fun m hm => by
      rw [Finset.mem_coe] at hm
      rw [Finset.mem_coe, Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_range]
      show m i < 3
      have h1 : m i ≤ Finsupp.degree m := Finsupp.le_degree i m
      have h2 : Finsupp.degree m ≤ P.totalDegree := le_totalDegree hm
      omega)
    (fun m₁ _ m₂ _ h => DFunLike.coe_injective h)
  simpa using h

/-- Coefficients of the rescaled test are polynomially bounded. -/
theorem abs_coeff_rescale_le (P : MvPolynomial (Fin 4) ℝ) (hP : P.totalDegree ≤ 2)
    {K Z : ℝ} (hK : ∀ e, |P.coeff e| ≤ K) (hZ : 1 ≤ Z) (hκ : 1 ≤ κ) (hT : (2 : ℝ) ^ T ≤ Z)
    (hj : |j| ≤ Z) (hQ : ∀ i k, |Q⁻¹ i k| ≤ Z) (hc : ∀ i, |c i| ≤ Z) (hu : ∀ i, |u i| ≤ Z)
    (hB : |B| ≤ Z) (e : Fin 4 →₀ ℕ) :
    |(rescale T j κ c u Q B P).coeff e| ≤ 100 * K * (16 * Z ^ 2) ^ 2 := by
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  have hW : 1 ≤ 16 * Z ^ 2 := by nlinarith
  have hW0 : 0 ≤ 16 * Z ^ 2 := by linarith
  have hg := coeffL1_frameSub_le hZ hκ hT hj hQ hc hu hB
  have hprod : ∀ m ∈ P.support,
      ∏ i ∈ m.support, coeffL1 (frameSub T j κ c u Q B i) ^ m i ≤ (16 * Z ^ 2) ^ 2 := by
    intro m hm
    calc ∏ i ∈ m.support, coeffL1 (frameSub T j κ c u Q B i) ^ m i
        ≤ ∏ i ∈ m.support, (16 * Z ^ 2) ^ m i :=
          Finset.prod_le_prod₀ (fun i _ => pow_nonneg (coeffL1_nonneg _) _)
            (fun i _ => pow_le_pow_left₀ (coeffL1_nonneg _) (hg i) _)
      _ = (16 * Z ^ 2) ^ (∑ i ∈ m.support, m i) := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ (16 * Z ^ 2) ^ 2 := pow_le_pow_right₀ hW ((le_totalDegree hm).trans hP)
  have hcard : (P.support.card : ℝ) ≤ 100 := by
    have := card_support_le_of_totalDegree_le_two P hP
    exact_mod_cast this.trans (by norm_num)
  calc |(rescale T j κ c u Q B P).coeff e| ≤ coeffL1 (rescale T j κ c u Q B P) :=
        abs_coeff_le_coeffL1 _ _
    _ ≤ ∑ m ∈ P.support,
          |P.coeff m| * ∏ i ∈ m.support, coeffL1 (frameSub T j κ c u Q B i) ^ m i :=
        coeffL1_aeval _ _
    _ ≤ ∑ m ∈ P.support, K * (16 * Z ^ 2) ^ 2 :=
        Finset.sum_le_sum fun m hm => mul_le_mul (hK m) (hprod m hm)
          (Finset.prod_nonneg fun i _ => pow_nonneg (coeffL1_nonneg _) _) hK0
    _ = P.support.card * (K * (16 * Z ^ 2) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 100 * (K * (16 * Z ^ 2) ^ 2) :=
        mul_le_mul_of_nonneg_right hcard (mul_nonneg hK0 (pow_nonneg hW0 _))
    _ = 100 * K * (16 * Z ^ 2) ^ 2 := by ring

end Submission.Obl.k4_matched_pair_representative_realization
