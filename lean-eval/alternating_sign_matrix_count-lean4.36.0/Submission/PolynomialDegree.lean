import Submission.GeneralizedPolynomial

namespace Submission.Helpers

open MvPolynomial
open scoped BigOperators

lemma totalDegree_mvSubst_le
    {σ τ : Type*} (p : MvPolynomial σ ℚ)
    (q : σ → MvPolynomial τ ℚ)
    (hq : ∀ i, (q i).totalDegree ≤ 1) :
    (mvSubst p q).totalDegree ≤ p.totalDegree := by
  classical
  change (p.eval₂ C q).totalDegree ≤ p.totalDegree
  conv_lhs => rw [← p.support_sum_monomial_coeff]
  simp only [MvPolynomial.eval₂_sum]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro d hd
  simp only [MvPolynomial.eval₂_monomial]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C]
  simp only [zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc
    (∑ i ∈ d.support, (q i ^ d i).totalDegree) ≤
        ∑ i ∈ d.support, d i := by
      apply Finset.sum_le_sum
      intro i hi
      exact (MvPolynomial.totalDegree_pow (q i) (d i)).trans
        (by simpa using Nat.mul_le_mul_left (d i) (hq i))
    _ = d.sum fun _ e => e := by
      rw [Finsupp.sum]
    _ ≤ p.totalDegree :=
      MvPolynomial.le_totalDegree hd

lemma totalDegree_mvSubst_affine_le
    {σ τ : Type*} (p : MvPolynomial σ ℚ)
    (f : σ → τ) (c : σ → ℚ) :
    (mvSubst p (fun i => X (f i) + C (c i))).totalDegree ≤
      p.totalDegree := by
  apply totalDegree_mvSubst_le
  intro i
  refine (MvPolynomial.totalDegree_add _ _).trans ?_
  simp

lemma optionEquivLeft_symm_C_eq_rename
    {σ : Type*} (p : MvPolynomial σ ℚ) :
    (MvPolynomial.optionEquivLeft ℚ σ).symm (Polynomial.C p) =
      MvPolynomial.rename some p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
      simp
  | add p q hp hq =>
      simp only [map_add, hp, hq]
  | mul_X p i hp =>
      simp only [map_mul, hp, MvPolynomial.optionEquivLeft_symm_C_X,
        MvPolynomial.rename_X]

lemma optionEquivLeft_symm_map_eq_eval₂
    {σ : Type*} (p : Polynomial ℚ) :
    (MvPolynomial.optionEquivLeft ℚ σ).symm
        (p.map (algebraMap ℚ (MvPolynomial σ ℚ))) =
      p.eval₂ C (X none) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      rw [Polynomial.map_add, map_add, hp, hq, Polynomial.eval₂_add]
  | monomial n a =>
      rw [Polynomial.map_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
        map_mul, map_pow, Polynomial.eval₂_monomial]
      change
        (MvPolynomial.optionEquivLeft ℚ σ).symm
              (Polynomial.C (C a)) *
            (MvPolynomial.optionEquivLeft ℚ σ).symm Polynomial.X ^ n =
          C a * X none ^ n
      rw [MvPolynomial.optionEquivLeft_symm_C_C,
        MvPolynomial.optionEquivLeft_symm_X]

lemma totalDegree_polynomial_eval₂_X_le
    {σ : Type*} (p : Polynomial ℚ) :
    (p.eval₂ C (X (none : Option σ))).totalDegree ≤ p.natDegree := by
  classical
  conv_lhs => rw [← p.sum_monomial_eq]
  simp only [Polynomial.eval₂_sum]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro n hn
  simp only [Polynomial.eval₂_monomial]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  simp only [MvPolynomial.totalDegree_C, zero_add,
    MvPolynomial.totalDegree_X_pow]
  exact Polynomial.le_natDegree_of_mem_supp n hn

lemma totalDegree_discreteAntiderivativeOption_le
    {σ : Type*} (p : MvPolynomial (Option σ) ℚ) :
    ((MvPolynomial.optionEquivLeft ℚ σ).symm
        (discreteAntiderivativeAlg (MvPolynomial σ ℚ)
          (MvPolynomial.optionEquivLeft ℚ σ p))).totalDegree ≤
      p.totalDegree + 1 := by
  classical
  rw [discreteAntiderivativeAlg, Polynomial.sum_def, map_sum]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro n hn
  rw [map_mul, optionEquivLeft_symm_C_eq_rename,
    optionEquivLeft_symm_map_eq_eval₂]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have hnle : n ≤ p.totalDegree := by
    refine (Polynomial.le_natDegree_of_mem_supp n hn).trans ?_
    rw [MvPolynomial.natDegree_optionEquivLeft]
    exact MvPolynomial.degreeOf_le_totalDegree p none
  have hcoeff :=
    MvPolynomial.totalDegree_coeff_optionEquivLeft_add_le ℚ σ p n hnle
  have hscalar :
      (MvPolynomial.rename some
          (((n + 1 : ℚ)⁻¹) •
            (MvPolynomial.optionEquivLeft ℚ σ p).coeff n)).totalDegree ≤
        ((MvPolynomial.optionEquivLeft ℚ σ p).coeff n).totalDegree := by
    refine (MvPolynomial.totalDegree_rename_le some _).trans ?_
    rw [Algebra.smul_def]
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  have hbernoulli :
      ((Polynomial.bernoulli (n + 1)).eval₂ C
          (X (none : Option σ))).totalDegree ≤ n + 1 :=
    (totalDegree_polynomial_eval₂_X_le
      (Polynomial.bernoulli (n + 1))).trans
        (bernoulli_natDegree_le (n + 1))
  omega

lemma polynomial_eval_eq_mvSubst_optionEquivLeft_symm
    {σ : Type*} (p : Polynomial (MvPolynomial σ ℚ))
    (q : MvPolynomial σ ℚ) :
    p.eval q =
      mvSubst ((MvPolynomial.optionEquivLeft ℚ σ).symm p)
        (fun o => match o with
          | none => q
          | some i => X i) := by
  induction p using Polynomial.induction_on' with
  | add p r hp hr =>
      rw [Polynomial.eval_add, map_add]
      change
        p.eval q + r.eval q =
          MvPolynomial.eval₂ C
            (fun o => match o with
              | none => q
              | some i => X i)
            ((MvPolynomial.optionEquivLeft ℚ σ).symm p +
              (MvPolynomial.optionEquivLeft ℚ σ).symm r)
      rw [MvPolynomial.eval₂_add]
      change
        p.eval q =
          MvPolynomial.eval₂ C
            (fun o => match o with
              | none => q
              | some i => X i)
            ((MvPolynomial.optionEquivLeft ℚ σ).symm p) at hp
      change
        r.eval q =
          MvPolynomial.eval₂ C
            (fun o => match o with
              | none => q
              | some i => X i)
            ((MvPolynomial.optionEquivLeft ℚ σ).symm r) at hr
      exact congrArg₂ (· + ·) hp hr
  | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, map_mul, map_pow,
        optionEquivLeft_symm_C_eq_rename,
        MvPolynomial.optionEquivLeft_symm_X]
      simp only [mvSubst, MvPolynomial.eval₂_mul,
        MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X,
        MvPolynomial.eval₂_rename]
      have ha :
          MvPolynomial.eval₂ C
              ((fun o : Option σ => match o with
                | none => q
                | some i => X i) ∘ some) a =
            a := by
        rw [show
          ((fun o : Option σ => match o with
            | none => q
            | some i => X i) ∘ some) = X by
              funext i
              rfl]
        exact MvPolynomial.eval₂_eta a
      rw [ha, Polynomial.eval_X]

lemma totalDegree_polynomial_eval_le
    {σ : Type*} (p : Polynomial (MvPolynomial σ ℚ))
    (q : MvPolynomial σ ℚ) (hq : q.totalDegree ≤ 1) :
    (p.eval q).totalDegree ≤
      ((MvPolynomial.optionEquivLeft ℚ σ).symm p).totalDegree := by
  rw [polynomial_eval_eq_mvSubst_optionEquivLeft_symm]
  apply totalDegree_mvSubst_le
  intro i
  cases i with
  | none => exact hq
  | some i => simp

lemma totalDegree_mvExtendedSum_le
    {σ : Type*} (p : MvPolynomial (Option σ) ℚ)
    (a b : MvPolynomial σ ℚ)
    (ha : a.totalDegree ≤ 1) (hb : b.totalDegree ≤ 1) :
    (mvExtendedSum p a b).totalDegree ≤ p.totalDegree + 1 := by
  let F := discreteAntiderivativeAlg (MvPolynomial σ ℚ)
    (MvPolynomial.optionEquivLeft ℚ σ p)
  rw [mvExtendedSum]
  refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
  · refine (totalDegree_polynomial_eval_le F (b + 1) ?_).trans ?_
    · exact (MvPolynomial.totalDegree_add _ _).trans (by simp [hb])
    · exact totalDegree_discreteAntiderivativeOption_le p
  · refine (totalDegree_polynomial_eval_le F a ha).trans ?_
    exact totalDegree_discreteAntiderivativeOption_le p

lemma totalDegree_isolateLastWithBounds_le
    {σ : Type*} (n : ℕ)
    (p : MvPolynomial (Fin (n + 1) ⊕ σ) ℚ) :
    (isolateLastWithBounds n p).totalDegree ≤ p.totalDegree := by
  rw [isolateLastWithBounds]
  apply totalDegree_mvSubst_le
  intro z
  rcases z with i | s
  · refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  · simp

lemma totalDegree_innerExtendedPolynomial_le
    {σ : Type*} (n : ℕ)
    (p : MvPolynomial (Fin (n + 1) ⊕ σ) ℚ) :
    (innerExtendedPolynomial n p).totalDegree ≤ p.totalDegree + 1 := by
  rw [innerExtendedPolynomial]
  refine (totalDegree_mvExtendedSum_le _ _ _ ?_ ?_).trans ?_
  · exact (MvPolynomial.totalDegree_add _ _).trans (by simp)
  · simp
  exact Nat.add_le_add_right (totalDegree_isolateLastWithBounds_le n p) 1

lemma totalDegree_specializeLastAtPivot_le
    {σ : Type*} (n : ℕ)
    (p : MvPolynomial (Fin (n + 1) ⊕ σ) ℚ) :
    (specializeLastAtPivot n p).totalDegree ≤ p.totalDegree := by
  rw [specializeLastAtPivot]
  apply totalDegree_mvSubst_le
  intro z
  rcases z with i | s
  · refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  · simp

lemma totalDegree_installMainBounds_le
    {σ : Type*} (n : ℕ)
    (p : MvPolynomial (Fin (n + 1) ⊕ TwoParams σ) ℚ) :
    (installMainBounds n p).totalDegree ≤ p.totalDegree := by
  rw [installMainBounds]
  apply totalDegree_mvSubst_le
  intro z
  rcases z with i | j | s
  · simp
  · refine Fin.cases ?_ (fun _ => ?_) j <;> simp
  · simp

lemma totalDegree_installPivotCorrection_le
    {σ : Type*} (n : ℕ)
    (p : MvPolynomial (Fin (n + 1) ⊕ OneParam σ) ℚ) :
    (installPivotCorrection n p).totalDegree ≤ p.totalDegree := by
  rw [installPivotCorrection]
  apply totalDegree_mvSubst_le
  intro z
  rcases z with i | j | s
  · refine Fin.lastCases ?_ (fun k => ?_) i
    · simp only [Fin.lastCases_last]
      change
        (X (Sum.inl (Fin.last n).castSucc) -
          (1 : MvPolynomial (Fin (n + 2) ⊕ σ) ℚ)).totalDegree ≤ 1
      calc
        _ ≤ (X (Sum.inl (Fin.last n).castSucc) :
              MvPolynomial (Fin (n + 2) ⊕ σ) ℚ).totalDegree := by
          simpa using MvPolynomial.totalDegree_sub_C_le
            (X (Sum.inl (Fin.last n).castSucc) :
              MvPolynomial (Fin (n + 2) ⊕ σ) ℚ) (1 : ℚ)
        _ = 1 := by simp
    · simp
  · simp
  · simp

lemma totalDegree_generalizedInterlacingPolynomial_le
    {σ : Type*} (n : ℕ) (p : MvPolynomial (Fin n ⊕ σ) ℚ) :
    (generalizedInterlacingPolynomial n p).totalDegree ≤
      p.totalDegree + n := by
  induction n generalizing σ with
  | zero =>
      rw [generalizedInterlacingPolynomial, Nat.add_zero]
      apply totalDegree_mvSubst_le
      intro z
      rcases z with i | s
      · exact Fin.elim0 i
      · simp
  | succ n ih =>
      rw [generalizedInterlacingPolynomial]
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · refine (totalDegree_installMainBounds_le n _).trans ?_
        refine (ih (σ := TwoParams σ) _).trans ?_
        have hinner := totalDegree_innerExtendedPolynomial_le n p
        omega
      · refine (totalDegree_installPivotCorrection_le n _).trans ?_
        refine (ih (σ := OneParam σ) _).trans ?_
        have hspecialize := totalDegree_specializeLastAtPivot_le n p
        omega

lemma totalDegree_generalizedTrianglePolynomial_le (n : ℕ) :
    (generalizedTrianglePolynomial n).totalDegree ≤ Nat.choose n 2 := by
  induction n with
  | zero =>
      simp [generalizedTrianglePolynomial]
  | succ n ih =>
      rw [generalizedTrianglePolynomial]
      refine (totalDegree_generalizedInterlacingPolynomial_le n _).trans ?_
      change
        (generalizedTrianglePolynomial n).totalDegree + n ≤
          Nat.choose (Nat.succ n) (Nat.succ 1)
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
      change
        (generalizedTrianglePolynomial n).totalDegree + n ≤
          n + Nat.choose n 2
      omega

lemma totalDegree_generalizedTrianglePolynomialFin_le (n : ℕ) :
    (generalizedTrianglePolynomialFin n).totalDegree ≤ Nat.choose n 2 := by
  rw [generalizedTrianglePolynomialFin]
  refine (totalDegree_mvSubst_le _ _ ?_).trans
    (totalDegree_generalizedTrianglePolynomial_le n)
  intro z
  rcases z with i | j
  · simp
  · exact Fin.elim0 j

end Submission.Helpers
