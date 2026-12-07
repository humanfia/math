import ChallengeDeps
import Mathlib.Combinatorics.Matroid.Minor.Contract
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Submission.Polynomial

namespace Submission.WeightedIndependence

open MvPolynomial

variable {α : Type*} [Fintype α]

/-- Independent finite subsets of cardinality at most `d`. -/
noncomputable def indepUpTo (M : Matroid α) (d : ℕ) : Finset (Finset α) := by
  classical
  exact Finset.univ.powerset.filter fun I ↦ I.card ≤ d ∧ M.Indep I

@[simp] theorem mem_indepUpTo (M : Matroid α) (d : ℕ) (I : Finset α) :
    I ∈ indepUpTo M d ↔ I.card ≤ d ∧ M.Indep I := by
  classical
  simp [indepUpTo]

@[simp] theorem indepUpTo_zero (M : Matroid α) : indepUpTo M 0 = {∅} := by
  classical
  ext I
  constructor
  · intro hI
    have hcard : I.card = 0 := by
      have := (mem_indepUpTo M 0 I).mp hI |>.1
      omega
    have hIempty := Finset.card_eq_zero.mp hcard
    simpa only [Finset.mem_singleton] using hIempty
  · intro hI
    have hIempty : I = ∅ := by
      simpa only [Finset.mem_singleton] using hI
    subst I
    exact (mem_indepUpTo M 0 ∅).mpr
      ⟨by simp, by simpa only [Finset.coe_empty] using M.empty_indep⟩

/-- The squarefree monomial belonging to a finite set.  `none` is reserved
for the homogenizing variable. -/
noncomputable def setMonomial (I : Finset α) : MvPolynomial (Option α) ℝ :=
  ∏ e ∈ I, X (some e)

omit [Fintype α] in
@[simp] theorem setMonomial_empty :
    setMonomial (α := α) ∅ = 1 := by
  simp [setMonomial]

omit [Fintype α] in
theorem setMonomial_insert [DecidableEq α] {I : Finset α} {e : α} (he : e ∉ I) :
    setMonomial (insert e I) = X (some e) * setMonomial I := by
  simp only [setMonomial, Finset.prod_insert he]

omit [Fintype α] in
theorem setMonomial_isHomogeneous (I : Finset α) :
    (setMonomial I).IsHomogeneous I.card := by
  classical
  simpa [setMonomial] using
    MvPolynomial.IsHomogeneous.prod I (fun e ↦ X (R := ℝ) (some e))
      (fun _ ↦ 1) (fun e _ ↦ isHomogeneous_X ℝ (some e))

omit [Fintype α] in
@[simp] theorem pderiv_none_setMonomial (I : Finset α) :
    pderiv none (setMonomial I) = 0 := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [setMonomial]
  | @insert e I he ih => simp [setMonomial_insert he, ih]

omit [Fintype α] in
@[simp] theorem pderiv_some_setMonomial [DecidableEq α] (I : Finset α) (e : α) :
    pderiv (some e) (setMonomial I) =
      if e ∈ I then setMonomial (I.erase e) else 0 := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [setMonomial]
  | @insert f I hf ih =>
      by_cases hef : e = f
      · subst f
        simp [setMonomial_insert hf, ih, hf]
      · by_cases heI : e ∈ I
        · simp [setMonomial_insert hf, ih, hef, heI]
          rw [Finset.erase_insert_of_ne (Ne.symm hef)]
          rw [setMonomial_insert (fun h ↦ hf (Finset.erase_subset e I h))]
        · simp [setMonomial_insert hf, ih, hef, heI]

/-- The binomially weighted homogeneous independence polynomial

`sum_I choose (N-|I|) (d-|I|) y^(d-|I|) x^I`.

For `d=N` all coefficients are one.  This normalization is stable under
contraction, while differentiating in `y` only introduces the common factor
`N-d+1`. -/
noncomputable def independencePoly (N d : ℕ) (M : Matroid α) :
    MvPolynomial (Option α) ℝ :=
  ∑ I ∈ indepUpTo M d,
    C ((N - I.card).choose (d - I.card) : ℝ) *
      X none ^ (d - I.card) * setMonomial I

@[simp] theorem independencePoly_zero (N : ℕ) (M : Matroid α) :
    independencePoly N 0 M = 1 := by
  simp [independencePoly]

theorem independencePoly_isHomogeneous (N d : ℕ) (M : Matroid α) :
    (independencePoly N d M).IsHomogeneous d := by
  classical
  apply MvPolynomial.IsHomogeneous.sum (indepUpTo M d)
  intro I hI
  have hcard : I.card ≤ d := (mem_indepUpTo M d I).mp hI |>.1
  have hy := isHomogeneous_X_pow (R := ℝ) (none : Option α) (d - I.card)
  have hprod := setMonomial_isHomogeneous I
  simpa only [Nat.sub_add_cancel hcard, mul_assoc] using
    (hy.mul hprod).C_mul ((N - I.card).choose (d - I.card) : ℝ)

theorem independencePoly_self (N : ℕ) (M : Matroid α) :
    independencePoly N N M =
      ∑ I ∈ indepUpTo M N, X none ^ (N - I.card) * setMonomial I := by
  classical
  apply Finset.sum_congr rfl
  intro I hI
  simp only [Nat.choose_self, Nat.cast_one, C_1, one_mul]

omit [Fintype α] in
/-- Every coefficient occurring in the weighted polynomial is positive when
`d ≤ N`. -/
theorem choose_weight_pos {N d : ℕ} (hNd : d ≤ N) {I : Finset α}
    (hId : I.card ≤ d) : 0 < (N - I.card).choose (d - I.card) := by
  apply Nat.choose_pos
  omega

private theorem choose_mul_sub_eq {N d j : ℕ} (hjd : j < d) (hdN : d ≤ N) :
    (N - j).choose (d - j) * (d - j) =
      (N - d + 1) * (N - j).choose (d - 1 - j) := by
  have hm : 0 < d - j := Nat.sub_pos_of_lt hjd
  have hm_pred : d - j - 1 + 1 = d - j := Nat.sub_add_cancel hm
  have ha : N - j - (d - j - 1) = N - d + 1 := by omega
  have h := Nat.choose_succ_right_eq (N - j) (d - j - 1)
  rw [hm_pred, ha] at h
  have hk : d - j - 1 = d - 1 - j := by omega
  simpa only [hk, mul_comm] using h

private theorem weightFactor_pos {N d : ℕ} (hdN : d ≤ N) :
    0 < (N : ℝ) - (d : ℝ) + 1 := by
  have hdNr : (d : ℝ) ≤ (N : ℝ) := by exact_mod_cast hdN
  linarith

omit [Fintype α] in
private theorem pderiv_none_term (N d : ℕ) (I : Finset α) :
    pderiv none
        (C ((N - I.card).choose (d - I.card) : ℝ) *
          X none ^ (d - I.card) * setMonomial I) =
      C (((N - I.card).choose (d - I.card) * (d - I.card) : ℕ) : ℝ) *
        X none ^ (d - I.card - 1) * setMonomial I := by
  classical
  simp only [pderiv_mul, pderiv_C, zero_mul, pderiv_pow,
    pderiv_X_self, mul_one, pderiv_none_setMonomial, mul_zero, add_zero,
    zero_add, Nat.cast_mul, C_mul]
  simp only [map_natCast]
  ring

/-- Differentiating in the homogenizing variable only introduces a common
positive factor. -/
theorem pderiv_none_independencePoly {N d : ℕ} (M : Matroid α)
    (hd : 0 < d) (hdN : d ≤ N) :
    pderiv none (independencePoly N d M) =
      C (N - d + 1 : ℝ) * independencePoly N (d - 1) M := by
  classical
  rw [independencePoly]
  simp only [map_sum, pderiv_none_term]
  have hsub : indepUpTo M (d - 1) ⊆ indepUpTo M d := by
    intro I hI
    rw [mem_indepUpTo] at hI ⊢
    exact ⟨hI.1.trans (Nat.pred_le d), hI.2⟩
  rw [← Finset.sum_subset hsub]
  · rw [independencePoly, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro I hI
    have hcard : I.card ≤ d - 1 := (mem_indepUpTo M (d - 1) I).mp hI |>.1
    have hcard_lt : I.card < d := by omega
    have hcoeff := choose_mul_sub_eq (N := N) hcard_lt hdN
    have hexp : d - I.card - 1 = d - 1 - I.card := by omega
    have hfac : ((N - d + 1 : ℕ) : ℝ) = (N : ℝ) - (d : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_sub hdN]
      norm_num
    simp only [hexp]
    rw [hcoeff]
    simp only [Nat.cast_mul, C_mul, hfac]
    ring
  · intro I hI hnot
    have hId : I.card ≤ d := (mem_indepUpTo M d I).mp hI |>.1
    have hnot' : ¬I.card ≤ d - 1 := by
      intro h
      exact hnot ((mem_indepUpTo M (d - 1) I).mpr ⟨h, (mem_indepUpTo M d I).mp hI |>.2⟩)
    have hcard : I.card = d := by omega
    simp [hcard]

omit [Fintype α] in
private theorem pderiv_some_term [DecidableEq α] (N d : ℕ) (I : Finset α) (e : α) :
    pderiv (some e)
        (C ((N - I.card).choose (d - I.card) : ℝ) *
          X none ^ (d - I.card) * setMonomial I) =
      if e ∈ I then
        C ((N - I.card).choose (d - I.card) : ℝ) *
          X none ^ (d - I.card) * setMonomial (I.erase e)
      else 0 := by
  classical
  simp only [pderiv_mul, pderiv_C, zero_mul, pderiv_pow,
    pderiv_X_of_ne (by simp : none ≠ some e), mul_zero, add_zero, zero_add,
    pderiv_some_setMonomial]
  split_ifs <;> ring

theorem pderiv_some_eq_zero_of_not_isNonloop (N d : ℕ) (M : Matroid α) (e : α)
    (he : ¬M.IsNonloop e) :
    pderiv (some e) (independencePoly N d M) = 0 := by
  classical
  rw [independencePoly]
  simp only [map_sum, pderiv_some_term]
  apply Finset.sum_eq_zero
  intro I hI
  have hIndep := (mem_indepUpTo M d I).mp hI |>.2
  have hei : e ∉ I := fun hei ↦ he (hIndep.isNonloop_of_mem hei)
  simp [hei]

/-- Differentiation in an element variable is the weighted independence
polynomial of the one-element contraction. -/
theorem pderiv_some_independencePoly {N d : ℕ} (M : Matroid α) (e : α)
    (he : M.IsNonloop e) (hd : 0 < d) (hN : 0 < N) :
    pderiv (some e) (independencePoly N d M) =
      independencePoly (N - 1) (d - 1) (M.contract {e}) := by
  classical
  have hN' : 0 < N := hN
  clear hN
  rw [independencePoly]
  simp only [map_sum, pderiv_some_term]
  rw [← Finset.sum_filter]
  rw [independencePoly]
  let s := (indepUpTo M d).filter fun I ↦ e ∈ I
  let t := indepUpTo (M.contract {e}) (d - 1)
  apply Finset.sum_bij'
      (s := s) (t := t)
      (fun I _ ↦ I.erase e) (fun J _ ↦ insert e J)
  · intro I hI
    rw [Finset.mem_filter] at hI
    rw [mem_indepUpTo]
    have hsrc := (mem_indepUpTo M d I).mp hI.1
    have hcard : (I.erase e).card = I.card - 1 := Finset.card_erase_of_mem hI.2
    refine ⟨by omega, (he.contractElem_indep_iff).2 ⟨?_, ?_⟩⟩
    · simp
    · have hfin : insert e (I.erase e) = I := Finset.insert_erase hI.2
      have hset := congrArg (fun J : Finset α ↦ (J : Set α)) hfin
      rw [Finset.coe_insert] at hset
      rw [hset]
      exact hsrc.2
  · intro J hJ
    rw [mem_indepUpTo] at hJ
    rw [Finset.mem_filter, mem_indepUpTo]
    have hcon := (he.contractElem_indep_iff).1 hJ.2
    have heJ : e ∉ J := by simpa using hcon.1
    have hcard : (insert e J).card = J.card + 1 := Finset.card_insert_of_notMem heJ
    refine ⟨⟨by omega, ?_⟩, Finset.mem_insert_self e J⟩
    simpa using hcon.2
  · intro I hI
    rw [Finset.mem_filter] at hI
    exact Finset.insert_erase hI.2
  · intro J hJ
    have hcon := (he.contractElem_indep_iff).1 ((mem_indepUpTo _ _ J).mp hJ |>.2)
    exact Finset.erase_insert (by simpa using hcon.1)
  · intro I hI
    rw [Finset.mem_filter] at hI
    have hsrc := (mem_indepUpTo M d I).mp hI.1
    have hcard : (I.erase e).card = I.card - 1 := Finset.card_erase_of_mem hI.2
    have hIcard : 0 < I.card := Finset.card_pos.mpr ⟨e, hI.2⟩
    have hNcard : N - I.card = N - 1 - (I.erase e).card := by omega
    have hdcard : d - I.card = d - 1 - (I.erase e).card := by omega
    simp only [hNcard, hdcard]

omit [Fintype α] in
@[simp] theorem eval_setMonomial (p : Option α → ℝ) (I : Finset α) :
    eval p (setMonomial I) = ∏ e ∈ I, p (some e) := by
  classical
  simp [setMonomial]

theorem eval_independencePoly (N d : ℕ) (M : Matroid α) (p : Option α → ℝ) :
    eval p (independencePoly N d M) =
      ∑ I ∈ indepUpTo M d,
        ((N - I.card).choose (d - I.card) : ℝ) *
          p none ^ (d - I.card) * ∏ e ∈ I, p (some e) := by
  classical
  simp [independencePoly]

theorem eval_independencePoly_nonneg {N d : ℕ} (M : Matroid α)
    (p : Option α → ℝ) (hp : ∀ i, 0 ≤ p i) :
    0 ≤ eval p (independencePoly N d M) := by
  rw [eval_independencePoly]
  apply Finset.sum_nonneg
  intro I hI
  have hprod : 0 ≤ ∏ e ∈ I, p (some e) := by
    apply Finset.prod_nonneg
    intro e he
    exact hp (some e)
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (hp none) _)) hprod

theorem eval_independencePoly_pos {N d : ℕ} (M : Matroid α)
    (hNd : d ≤ N) (p : Option α → ℝ) (hp : ∀ i, 0 < p i) :
    0 < eval p (independencePoly N d M) := by
  rw [eval_independencePoly]
  have hempty : ∅ ∈ indepUpTo M d := by simp
  have hnonneg : ∀ I ∈ indepUpTo M d,
      0 ≤ ((N - I.card).choose (d - I.card) : ℝ) *
        p none ^ (d - I.card) * ∏ e ∈ I, p (some e) := by
    intro I hI
    have hprod : 0 ≤ ∏ e ∈ I, p (some e) := by
      apply Finset.prod_nonneg
      intro e he
      exact (hp (some e)).le
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (hp none).le _)) hprod
  have hle := Finset.single_le_sum hnonneg hempty
  have hchoose : 0 < N.choose d := Nat.choose_pos hNd
  have hterm : 0 < (N.choose d : ℝ) * p none ^ d :=
    mul_pos (by exact_mod_cast hchoose) (pow_pos (hp none) d)
  simp only [Finset.card_empty, Nat.sub_zero, Finset.prod_empty, mul_one] at hle
  exact hterm.trans_le hle

theorem eval_pderiv_independencePoly_nonneg {N d : ℕ} (M : Matroid α)
    (hd : 0 < d) (hdN : d ≤ N) (p : Option α → ℝ) (hp : ∀ i, 0 ≤ p i)
    (i : Option α) :
    0 ≤ eval p (pderiv i (independencePoly N d M)) := by
  cases i with
  | none =>
      rw [pderiv_none_independencePoly M hd hdN]
      simp only [map_mul, eval_C]
      exact mul_nonneg (weightFactor_pos hdN).le
        (eval_independencePoly_nonneg M p hp)
  | some e =>
      by_cases he : M.IsNonloop e
      · rw [pderiv_some_independencePoly M e he hd (hd.trans_le hdN)]
        exact eval_independencePoly_nonneg _ p hp
      · rw [pderiv_some_eq_zero_of_not_isNonloop N d M e he, map_zero]

theorem hessian_independencePoly_nonneg {N d : ℕ} (M : Matroid α)
    (hd : 1 < d) (hdN : d ≤ N) (p : Option α → ℝ) (hp : ∀ i, 0 ≤ p i)
    (i j : Option α) :
    0 ≤ Polynomial.hessian (independencePoly N d M) p i j := by
  have hd0 : 0 < d := by omega
  cases j with
  | none =>
      rw [Polynomial.hessian, pderiv_none_independencePoly M hd0 hdN]
      simp only [map_mul, pderiv_C_mul, map_mul, eval_C]
      exact mul_nonneg (weightFactor_pos hdN).le
        (eval_pderiv_independencePoly_nonneg (N := N) (d := d - 1)
          M (by omega) (by omega) p hp i)
  | some e =>
      by_cases he : M.IsNonloop e
      · rw [Polynomial.hessian,
          pderiv_some_independencePoly M e he hd0 (hd0.trans_le hdN)]
        exact eval_pderiv_independencePoly_nonneg (N := N - 1) (d := d - 1)
          (M.contract {e}) (by omega) (by omega) p hp i
      · rw [Polynomial.hessian,
          pderiv_some_eq_zero_of_not_isNonloop N d M e he, map_zero, map_zero]

theorem gradient_none_pos {N d : ℕ} (M : Matroid α) (hd : 0 < d) (hdN : d ≤ N)
    (p : Option α → ℝ) (hp : ∀ i, 0 < p i) :
    0 < Polynomial.gradient (independencePoly N d M) p none := by
  rw [Polynomial.gradient, pderiv_none_independencePoly M hd hdN]
  simp only [map_mul, eval_C]
  exact mul_pos (weightFactor_pos hdN)
    (eval_independencePoly_pos (N := N) (d := d - 1) M (by omega) p hp)

theorem gradient_some_pos {N d : ℕ} (M : Matroid α) (e : α)
    (he : M.IsNonloop e) (hd : 0 < d) (hdN : d ≤ N)
    (p : Option α → ℝ) (hp : ∀ i, 0 < p i) :
    0 < Polynomial.gradient (independencePoly N d M) p (some e) := by
  rw [Polynomial.gradient,
    pderiv_some_independencePoly M e he hd (hd.trans_le hdN)]
  exact eval_independencePoly_pos (M.contract {e}) (by omega) p hp

theorem gradient_some_eq_zero {N d : ℕ} (M : Matroid α) (e : α)
    (he : ¬M.IsNonloop e) (p : Option α → ℝ) :
    Polynomial.gradient (independencePoly N d M) p (some e) = 0 := by
  rw [Polynomial.gradient, pderiv_some_eq_zero_of_not_isNonloop N d M e he, map_zero]

theorem hessian_none_none_pos {N d : ℕ} (M : Matroid α)
    (hd : 1 < d) (hdN : d ≤ N) (p : Option α → ℝ) (hp : ∀ i, 0 < p i) :
    0 < Polynomial.hessian (independencePoly N d M) p none none := by
  rw [Polynomial.hessian, pderiv_none_independencePoly M (by omega) hdN,
    pderiv_C_mul, pderiv_none_independencePoly M (by omega) (by omega)]
  simp only [map_mul, eval_C]
  exact mul_pos (weightFactor_pos hdN)
    (mul_pos (weightFactor_pos (show d - 1 ≤ N by omega))
      (eval_independencePoly_pos (N := N) (d := d - 1 - 1) M (by omega) p hp))

theorem hessian_none_some_pos {N d : ℕ} (M : Matroid α) (e : α)
    (he : M.IsNonloop e) (hd : 1 < d) (hdN : d ≤ N)
    (p : Option α → ℝ) (hp : ∀ i, 0 < p i) :
    0 < Polynomial.hessian (independencePoly N d M) p none (some e) := by
  rw [Polynomial.hessian,
    pderiv_some_independencePoly M e he (by omega) (by omega),
    pderiv_none_independencePoly (M.contract {e}) (by omega) (by omega)]
  simp only [map_mul, eval_C]
  exact mul_pos (weightFactor_pos (show d - 1 ≤ N - 1 by omega))
    (eval_independencePoly_pos (N := N - 1) (d := d - 1 - 1)
      (M.contract {e}) (by omega) p hp)

end Submission.WeightedIndependence
