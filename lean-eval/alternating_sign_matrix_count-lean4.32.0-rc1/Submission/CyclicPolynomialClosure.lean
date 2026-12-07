import Submission.AllShiftAntisymmetry
import Submission.PolynomialDegree
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.PDeriv

namespace Submission.Helpers

open MvPolynomial

noncomputable def cyclicResidualPolynomial
    (n : ℕ) (s : ℤ) : MvPolynomial (Fin (n + 1)) ℚ :=
  mvSubst (generalizedTrianglePolynomialFin (n + 2))
      (Fin.cases 0 fun i => X i) +
    C (s : ℚ) *
      mvSubst (generalizedTrianglePolynomialFin (n + 2))
        (Fin.lastCases (C (-((n + 2 : ℕ) : ℚ))) fun i => X i)

lemma cyclicResidualPolynomial_eval
    (n : ℕ) (s : ℤ) (tail : Fin (n + 1) → ℤ) :
    MvPolynomial.eval (intCastFun tail) (cyclicResidualPolynomial n s) =
      (cyclicResidualValue n s tail : ℚ) := by
  rw [cyclicResidualPolynomial, MvPolynomial.eval_add,
    MvPolynomial.eval_mul, MvPolynomial.eval_C,
    eval_mvSubst, eval_mvSubst]
  have hcons :
      MvPolynomial.eval (intCastFun tail) ∘
          Fin.cases 0 (fun i => X i) =
        intCastFun (Fin.cons 0 tail) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [intCastFun]
    · simp [intCastFun]
  have hsnoc :
      MvPolynomial.eval (intCastFun tail) ∘
          Fin.lastCases (C (-((n + 2 : ℕ) : ℚ))) (fun i => X i) =
        intCastFun
          (Fin.snoc tail ((0 : ℤ) - (n + 2 : ℕ))) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [intCastFun]
    · simp [intCastFun]
  rw [hcons, hsnoc, generalizedTrianglePolynomialFin_eval,
    generalizedTrianglePolynomialFin_eval]
  simp only [cyclicResidualValue, cyclicDefectValue]
  push_cast
  ring

lemma totalDegree_cyclicResidualPolynomial_le
    (n : ℕ) (s : ℤ) :
    (cyclicResidualPolynomial n s).totalDegree ≤
      Nat.choose (n + 2) 2 := by
  rw [cyclicResidualPolynomial]
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · refine (totalDegree_mvSubst_le _ _ ?_).trans
      (totalDegree_generalizedTrianglePolynomialFin_le (n + 2))
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine (totalDegree_mvSubst_le _ _ ?_).trans
      (totalDegree_generalizedTrianglePolynomialFin_le (n + 2))
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.lastCases_last, MvPolynomial.totalDegree_C]
      omega
    · simp

lemma cyclicResidualPolynomial_addConst
    (n : ℕ) (s : ℤ)
    (hcyclic : ∀ bottom : Fin (n + 1) → ℤ,
      generalizedTriangleCount (n + 1) bottom =
        s * generalizedTriangleCount (n + 1) (rotateBottom bottom))
    (c : ℤ) :
    mvSubst (cyclicResidualPolynomial n s)
        (fun i => X i + C (c : ℚ)) =
      cyclicResidualPolynomial n s := by
  apply mvPolynomial_eq_of_int_eval_eq
  intro tail
  rw [eval_mvSubst]
  have hvalues :
      MvPolynomial.eval (intCastFun tail) ∘
          (fun i => X i + C (c : ℚ)) =
        intCastFun (addConst tail c) := by
    funext i
    simp [intCastFun, addConst]
  rw [hvalues, cyclicResidualPolynomial_eval,
    cyclicResidualPolynomial_eval,
    cyclicResidualValue_addConst n s hcyclic]

noncomputable def scaleAffine
    {σ : Type*} (p : MvPolynomial σ ℚ)
    (v c : σ → ℚ) : Polynomial ℚ :=
  p.eval₂ Polynomial.C
    (fun i => Polynomial.C (v i) * Polynomial.X + Polynomial.C (c i))

lemma natDegree_affine_le (a b : ℚ) :
    (Polynomial.C a * Polynomial.X + Polynomial.C b).natDegree ≤ 1 := by
  exact (Polynomial.natDegree_add_le _ _).trans
    (max_le
      (Polynomial.natDegree_mul_le.trans (by simp))
      (by simp))

lemma coeff_one_affine (a b : ℚ) :
    (Polynomial.C a * Polynomial.X + Polynomial.C b).coeff 1 = a := by
  simp

lemma natDegree_affine_pow_le (a b : ℚ) (k : ℕ) :
    ((Polynomial.C a * Polynomial.X + Polynomial.C b) ^ k).natDegree ≤ k := by
  exact (Polynomial.natDegree_pow_le_of_le k (natDegree_affine_le a b)).trans
    (by simp)

lemma coeff_affine_pow_top (a b : ℚ) (k : ℕ) :
    ((Polynomial.C a * Polynomial.X + Polynomial.C b) ^ k).coeff k =
      a ^ k := by
  simpa using Polynomial.coeff_pow_of_natDegree_le
    (m := k) (n := 1) (natDegree_affine_le a b)

lemma natDegree_affine_finsupp_prod_le
    {σ : Type*} (e : σ →₀ ℕ) (v c : σ → ℚ) :
    (e.prod fun i k =>
        (Polynomial.C (v i) * Polynomial.X +
          Polynomial.C (c i)) ^ k).natDegree ≤ e.degree := by
  classical
  rw [Finsupp.prod, Finsupp.degree_apply]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro i hi
  exact natDegree_affine_pow_le (v i) (c i) (e i)

lemma coeff_affine_finsupp_prod_top
    {σ : Type*} (e : σ →₀ ℕ) (v c : σ → ℚ) :
    (e.prod fun i k =>
        (Polynomial.C (v i) * Polynomial.X +
          Polynomial.C (c i)) ^ k).coeff e.degree =
      e.prod fun i k => (v i) ^ k := by
  classical
  let q : σ → Polynomial ℚ := fun i =>
    (Polynomial.C (v i) * Polynomial.X +
      Polynomial.C (c i)) ^ e i
  have hprod (support : Finset σ) :
      (∏ i ∈ support, q i).coeff (∑ i ∈ support, e i) =
        ∏ i ∈ support, v i ^ e i := by
    induction support using Finset.induction_on with
    | empty => simp
    | @insert i support hi ih =>
        rw [Finset.prod_insert hi, Finset.sum_insert hi,
          Finset.prod_insert hi]
        rw [Polynomial.coeff_mul_add_eq_of_natDegree_le
          (natDegree_affine_pow_le (v i) (c i) (e i))]
        · rw [coeff_affine_pow_top, ih]
        · refine (Polynomial.natDegree_prod_le _ _).trans ?_
          exact Finset.sum_le_sum fun j _ =>
            natDegree_affine_pow_le (v j) (c j) (e j)
  simpa only [Finsupp.prod, Finsupp.degree_apply] using hprod e.support

lemma scaleAffine_coeff_eq_eval_homogeneousComponent
    {σ : Type*} (p : MvPolynomial σ ℚ) (v c : σ → ℚ) (d : ℕ)
    (hp : p.totalDegree ≤ d) :
    (scaleAffine p v c).coeff d =
      MvPolynomial.eval v (MvPolynomial.homogeneousComponent d p) := by
  classical
  have hleft :
      (scaleAffine p v c).coeff d =
        ∑ e ∈ p.support,
          if e.degree = d then
            p.coeff e * e.prod (fun i k => (v i) ^ k)
          else 0 := by
    rw [scaleAffine]
    conv_lhs => rw [← p.support_sum_monomial_coeff]
    rw [MvPolynomial.eval₂_sum, Polynomial.finsetSum_coeff]
    apply Finset.sum_congr rfl
    intro e he
    rw [MvPolynomial.eval₂_monomial]
    by_cases hed : e.degree = d
    · rw [if_pos hed, Polynomial.coeff_C_mul, ← hed,
        coeff_affine_finsupp_prod_top]
    · rw [if_neg hed]
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      have hedeg : e.degree < d := by
        have hle := (MvPolynomial.le_totalDegree he).trans hp
        change e.degree ≤ d at hle
        omega
      refine lt_of_le_of_lt (Polynomial.natDegree_mul_le.trans ?_) hedeg
      rw [Polynomial.natDegree_C, zero_add]
      exact natDegree_affine_finsupp_prod_le e v c
  rw [hleft, MvPolynomial.homogeneousComponent_apply,
    MvPolynomial.eval_sum]
  simp only [MvPolynomial.eval_monomial]
  rw [Finset.sum_filter]

lemma scaleAffine_eval
    {σ : Type*} (p : MvPolynomial σ ℚ)
    (v c : σ → ℚ) (t : ℚ) :
    (scaleAffine p v c).eval t =
      MvPolynomial.eval (fun i => v i * t + c i) p := by
  rw [scaleAffine, MvPolynomial.polynomial_eval_eval₂]
  have hC :
      (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id ℚ := by
    ext a
    simp
  rw [hC]
  apply MvPolynomial.eval₂_congr
  intro i d hi hd
  simp

def firstTwoOnes (n : ℕ) : Fin (n + 2) → ℚ :=
  Fin.cons 1 (Fin.cons 1 (fun _ => 0))

def secondOne (n : ℕ) : Fin (n + 2) → ℚ :=
  Fin.cons 0 (Fin.cons 1 (fun _ => 0))

lemma homogeneousComponent_first_swap_eval
    (n : ℕ) (p : MvPolynomial (Fin (n + 2)) ℚ)
    (f : (Fin (n + 2) → ℤ) → ℤ)
    (hrep : ∀ row,
      MvPolynomial.eval (intCastFun row) p = (f row : ℚ))
    (hanti : IsShiftAntisymmetric n f)
    (d : ℕ) (hdegree : p.totalDegree ≤ d)
    (x y : ℤ) (tail : Fin n → ℤ) :
    MvPolynomial.eval
        (intCastFun (Fin.cons x (Fin.cons y tail)))
        (MvPolynomial.homogeneousComponent d p) =
      -MvPolynomial.eval
        (intCastFun (Fin.cons y (Fin.cons x tail)))
        (MvPolynomial.homogeneousComponent d p) := by
  let v : Fin (n + 2) → ℤ := Fin.cons x (Fin.cons y tail)
  let w : Fin (n + 2) → ℤ := Fin.cons y (Fin.cons x tail)
  let P : Polynomial ℚ :=
    scaleAffine p (intCastFun v) 0 +
        scaleAffine p (intCastFun v) (firstTwoOnes n) -
      scaleAffine p (intCastFun v) (secondOne n) +
      (scaleAffine p (intCastFun w) 0 +
          scaleAffine p (intCastFun w) (firstTwoOnes n) -
        scaleAffine p (intCastFun w) (secondOne n))
  have hP : P = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.Infinite.mono ?_
      (Set.infinite_range_of_injective Int.cast_injective)
    intro t ht
    rcases ht with ⟨t, rfl⟩
    change P.eval (t : ℚ) = 0
    have h := hanti (t * x) (t * y) (fun i => t * tail i)
    simp only [shiftAntisymValue] at h
    have hv0 :
        (fun i => intCastFun v i * (t : ℚ) + (0 : Fin (n + 2) → ℚ) i) =
          intCastFun
            (Fin.cons (t * x) (Fin.cons (t * y) (fun i => t * tail i))) := by
      funext i
      refine Fin.cases ?_ (fun i => ?_) i
      · simp [v, intCastFun, mul_comm]
      · refine Fin.cases ?_ (fun i => ?_) i
        · simp [v, intCastFun, mul_comm]
        · simp [v, intCastFun, mul_comm]
    have hv11 :
        (fun i => intCastFun v i * (t : ℚ) + firstTwoOnes n i) =
          intCastFun
            (Fin.cons (t * x + 1)
              (Fin.cons (t * y + 1) (fun i => t * tail i))) := by
      funext i
      refine Fin.cases ?_ (fun i => ?_) i
      · simp [v, firstTwoOnes, intCastFun, mul_comm]
      · refine Fin.cases ?_ (fun i => ?_) i
        · simp [v, firstTwoOnes, intCastFun, mul_comm]
        · simp [v, firstTwoOnes, intCastFun, mul_comm]
    have hv01 :
        (fun i => intCastFun v i * (t : ℚ) + secondOne n i) =
          intCastFun
            (Fin.cons (t * x)
              (Fin.cons (t * y + 1) (fun i => t * tail i))) := by
      funext i
      refine Fin.cases ?_ (fun i => ?_) i
      · simp [v, secondOne, intCastFun, mul_comm]
      · refine Fin.cases ?_ (fun i => ?_) i
        · simp [v, secondOne, intCastFun, mul_comm]
        · simp [v, secondOne, intCastFun, mul_comm]
    have hw0 :
        (fun i => intCastFun w i * (t : ℚ) + (0 : Fin (n + 2) → ℚ) i) =
          intCastFun
            (Fin.cons (t * y) (Fin.cons (t * x) (fun i => t * tail i))) := by
      funext i
      refine Fin.cases ?_ (fun i => ?_) i
      · simp [w, intCastFun, mul_comm]
      · refine Fin.cases ?_ (fun i => ?_) i
        · simp [w, intCastFun, mul_comm]
        · simp [w, intCastFun, mul_comm]
    have hw11 :
        (fun i => intCastFun w i * (t : ℚ) + firstTwoOnes n i) =
          intCastFun
            (Fin.cons (t * y + 1)
              (Fin.cons (t * x + 1) (fun i => t * tail i))) := by
      funext i
      refine Fin.cases ?_ (fun i => ?_) i
      · simp [w, firstTwoOnes, intCastFun, mul_comm]
      · refine Fin.cases ?_ (fun i => ?_) i
        · simp [w, firstTwoOnes, intCastFun, mul_comm]
        · simp [w, firstTwoOnes, intCastFun, mul_comm]
    have hw01 :
        (fun i => intCastFun w i * (t : ℚ) + secondOne n i) =
          intCastFun
            (Fin.cons (t * y)
              (Fin.cons (t * x + 1) (fun i => t * tail i))) := by
      funext i
      refine Fin.cases ?_ (fun i => ?_) i
      · simp [w, secondOne, intCastFun, mul_comm]
      · refine Fin.cases ?_ (fun i => ?_) i
        · simp [w, secondOne, intCastFun, mul_comm]
        · simp [w, secondOne, intCastFun, mul_comm]
    simp only [P, Polynomial.eval_add, Polynomial.eval_sub,
      scaleAffine_eval]
    rw [hv0, hv11, hv01, hw0, hw11, hw01]
    rw [hrep, hrep, hrep, hrep, hrep, hrep]
    have hz :
        f (Fin.cons (t * x) (Fin.cons (t * y) (fun i => t * tail i))) +
              f (Fin.cons (t * x + 1)
                (Fin.cons (t * y + 1) (fun i => t * tail i))) -
            f (Fin.cons (t * x)
              (Fin.cons (t * y + 1) (fun i => t * tail i))) +
          (f (Fin.cons (t * y)
                (Fin.cons (t * x) (fun i => t * tail i))) +
              f (Fin.cons (t * y + 1)
                (Fin.cons (t * x + 1) (fun i => t * tail i))) -
            f (Fin.cons (t * y)
              (Fin.cons (t * x + 1) (fun i => t * tail i)))) = 0 := by
      linarith
    exact_mod_cast hz
  have hcoeff := congrArg (fun q : Polynomial ℚ => q.coeff d) hP
  simp only [P, Polynomial.coeff_add, Polynomial.coeff_sub,
    Polynomial.coeff_zero] at hcoeff
  rw [scaleAffine_coeff_eq_eval_homogeneousComponent _ _ _ d hdegree,
    scaleAffine_coeff_eq_eval_homogeneousComponent _ _ _ d hdegree,
    scaleAffine_coeff_eq_eval_homogeneousComponent _ _ _ d hdegree,
    scaleAffine_coeff_eq_eval_homogeneousComponent _ _ _ d hdegree,
    scaleAffine_coeff_eq_eval_homogeneousComponent _ _ _ d hdegree,
    scaleAffine_coeff_eq_eval_homogeneousComponent _ _ _ d hdegree] at hcoeff
  dsimp only [v, w] at hcoeff ⊢
  linarith

def adjacentLeft (i n : ℕ) : Fin (n + i + 2) :=
  ⟨i, by omega⟩

def adjacentRight (i n : ℕ) : Fin (n + i + 2) :=
  ⟨i + 1, by omega⟩

def adjacentPerm (i n : ℕ) : Equiv.Perm (Fin (n + i + 2)) :=
  Equiv.swap (adjacentLeft i n) (adjacentRight i n)

def swapAt {α : Type*} : (i n : ℕ) →
    (Fin (n + i + 2) → α) → Fin (n + i + 2) → α
  | 0, _, row =>
      Fin.cons (row 1) (Fin.cons (row 0) (Fin.tail (Fin.tail row)))
  | i + 1, n, row =>
      Fin.cons (row 0) (swapAt i n (Fin.tail row))

def bothAt : (i n : ℕ) → Fin (n + i + 2) → ℤ
  | 0, _ => Fin.cons 1 (Fin.cons 1 (fun _ => 0))
  | i + 1, n => Fin.cons 0 (bothAt i n)

def secondAt : (i n : ℕ) → Fin (n + i + 2) → ℤ
  | 0, _ => Fin.cons 0 (Fin.cons 1 (fun _ => 0))
  | i + 1, n => Fin.cons 0 (secondAt i n)

def addRows {m : ℕ} (row c : Fin m → ℤ) : Fin m → ℤ :=
  fun j => row j + c j

@[simp]
lemma addRows_cons {m : ℕ} (a b : ℤ)
    (row c : Fin m → ℤ) :
    addRows (Fin.cons a row) (Fin.cons b c) =
      Fin.cons (a + b) (addRows row c) := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j <;> rfl

@[simp]
lemma addRows_zero {m : ℕ} (row : Fin m → ℤ) :
    addRows row (fun _ => 0) = row := by
  funext j
  simp [addRows]

@[simp]
lemma swapAt_zero_cons_cons {n : ℕ} {α : Type*}
    (a b : α) (tail : Fin n → α) :
    swapAt 0 n (Fin.cons a (Fin.cons b tail)) =
      Fin.cons b (Fin.cons a tail) := by
  simp [swapAt]

@[simp]
lemma swapAt_succ_cons {i n : ℕ} {α : Type*}
    (a : α) (tail : Fin (n + i + 2) → α) :
    swapAt (i + 1) n (Fin.cons a tail) =
      Fin.cons a (swapAt i n tail) := by
  simp [swapAt]

lemma fullyShiftAntisymmetric_relation_at :
    ∀ (i n : ℕ) (f : (Fin (n + i + 2) → ℤ) → ℤ),
      IsFullyShiftAntisymmetric (n + i + 2) f →
      ∀ row,
        f row + f (addRows row (bothAt i n)) -
              f (addRows row (secondAt i n)) =
            -(f (swapAt i n row) +
                f (addRows (swapAt i n row) (bothAt i n)) -
              f (addRows (swapAt i n row) (secondAt i n)))
  | 0, n, f, hf, row => by
      have hrow :
          Fin.cons (row 0)
              (Fin.cons (row 1) (Fin.tail (Fin.tail row))) =
            row := by
        calc
          _ = Fin.cons (row 0) (Fin.tail row) := by
            congr 1
            exact Fin.cons_self_tail (Fin.tail row)
          _ = row := Fin.cons_self_tail row
      have h := hf.1 (row 0) (row 1) (Fin.tail (Fin.tail row))
      simp only [shiftAntisymValue] at h
      rw [← hrow]
      simpa only [bothAt, secondAt, addRows_cons,
        swapAt_zero_cons_cons, addRows_zero, add_zero]
        using h
  | i + 1, n, f, hf, row => by
      let g : (Fin (n + i + 2) → ℤ) → ℤ := fun tail =>
        f (Fin.cons (row 0) tail)
      have hg : IsFullyShiftAntisymmetric (n + i + 2) g :=
        hf.2 (row 0)
      have h :=
        fullyShiftAntisymmetric_relation_at i n g hg (Fin.tail row)
      have hrow : Fin.cons (row 0) (Fin.tail row) = row :=
        Fin.cons_self_tail row
      rw [← hrow]
      simpa only [g, bothAt, secondAt, addRows_cons,
        swapAt_succ_cons, add_zero] using h

def smulRows {m : ℕ} (t : ℤ) (row : Fin m → ℤ) : Fin m → ℤ :=
  fun j => t * row j

lemma swapAt_smul :
    ∀ (i n : ℕ) (t : ℤ) (row : Fin (n + i + 2) → ℤ),
      swapAt i n (smulRows t row) = smulRows t (swapAt i n row)
  | 0, n, t, row => by
      funext j
      refine Fin.cases ?_ (fun j => ?_) j
      · rfl
      · refine Fin.cases ?_ (fun j => ?_) j <;> rfl
  | i + 1, n, t, row => by
      funext j
      refine Fin.cases ?_ (fun j => ?_) j
      · rfl
      · exact congrFun (swapAt_smul i n t (Fin.tail row)) j

lemma intCastFun_swapAt :
    ∀ (i n : ℕ) (row : Fin (n + i + 2) → ℤ),
      intCastFun (swapAt i n row) = swapAt i n (intCastFun row)
  | 0, n, row => by
      funext j
      refine Fin.cases ?_ (fun j => ?_) j
      · rfl
      · refine Fin.cases ?_ (fun j => ?_) j <;> rfl
  | i + 1, n, row => by
      funext j
      refine Fin.cases ?_ (fun j => ?_) j
      · rfl
      · exact congrFun (intCastFun_swapAt i n (Fin.tail row)) j

lemma homogeneousComponent_swapAt_eval
    (i n : ℕ) (p : MvPolynomial (Fin (n + i + 2)) ℚ)
    (f : (Fin (n + i + 2) → ℤ) → ℤ)
    (hrep : ∀ row,
      MvPolynomial.eval (intCastFun row) p = (f row : ℚ))
    (hfull : IsFullyShiftAntisymmetric (n + i + 2) f)
    (d : ℕ) (hdegree : p.totalDegree ≤ d)
    (row : Fin (n + i + 2) → ℤ) :
    MvPolynomial.eval (intCastFun row)
        (MvPolynomial.homogeneousComponent d p) =
      -MvPolynomial.eval (intCastFun (swapAt i n row))
        (MvPolynomial.homogeneousComponent d p) := by
  let swapped := swapAt i n row
  let bothQ := intCastFun (bothAt i n)
  let secondQ := intCastFun (secondAt i n)
  let P : Polynomial ℚ :=
    scaleAffine p (intCastFun row) 0 +
        scaleAffine p (intCastFun row) bothQ -
      scaleAffine p (intCastFun row) secondQ +
      (scaleAffine p (intCastFun swapped) 0 +
          scaleAffine p (intCastFun swapped) bothQ -
        scaleAffine p (intCastFun swapped) secondQ)
  have hP : P = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.Infinite.mono ?_
      (Set.infinite_range_of_injective Int.cast_injective)
    intro t ht
    rcases ht with ⟨t, rfl⟩
    change P.eval (t : ℚ) = 0
    have h :=
      fullyShiftAntisymmetric_relation_at i n f hfull (smulRows t row)
    rw [swapAt_smul] at h
    have haffine (base offset : Fin (n + i + 2) → ℤ) :
        (fun j => intCastFun base j * (t : ℚ) + intCastFun offset j) =
          intCastFun (addRows (smulRows t base) offset) := by
      funext j
      simp only [intCastFun, addRows, smulRows]
      push_cast
      ring
    have hzero (base : Fin (n + i + 2) → ℤ) :
        (fun j =>
            intCastFun base j * (t : ℚ) +
              (0 : Fin (n + i + 2) → ℚ) j) =
          intCastFun (smulRows t base) := by
      funext j
      simp [intCastFun, smulRows, mul_comm]
    simp only [P, Polynomial.eval_add, Polynomial.eval_sub,
      scaleAffine_eval]
    rw [hzero row, haffine row (bothAt i n),
      haffine row (secondAt i n), hzero swapped,
      haffine swapped (bothAt i n), haffine swapped (secondAt i n)]
    rw [hrep, hrep, hrep, hrep, hrep, hrep]
    dsimp only [swapped] at h ⊢
    have hz :
        f (smulRows t row) +
              f (addRows (smulRows t row) (bothAt i n)) -
            f (addRows (smulRows t row) (secondAt i n)) +
          (f (smulRows t (swapAt i n row)) +
              f (addRows (smulRows t (swapAt i n row)) (bothAt i n)) -
            f (addRows (smulRows t (swapAt i n row)) (secondAt i n))) = 0 := by
      linarith
    exact_mod_cast hz
  have hcoeff := congrArg (fun q : Polynomial ℚ => q.coeff d) hP
  simp only [P, Polynomial.coeff_add, Polynomial.coeff_sub,
    Polynomial.coeff_zero] at hcoeff
  rw [scaleAffine_coeff_eq_eval_homogeneousComponent _ _ _ d hdegree,
    scaleAffine_coeff_eq_eval_homogeneousComponent _ _ _ d hdegree,
    scaleAffine_coeff_eq_eval_homogeneousComponent _ _ _ d hdegree,
    scaleAffine_coeff_eq_eval_homogeneousComponent _ _ _ d hdegree,
    scaleAffine_coeff_eq_eval_homogeneousComponent _ _ _ d hdegree,
    scaleAffine_coeff_eq_eval_homogeneousComponent _ _ _ d hdegree] at hcoeff
  dsimp only [swapped] at hcoeff ⊢
  linarith

lemma swapAt_eq_comp_adjacentPerm :
    ∀ (i n : ℕ) {α : Type*} (row : Fin (n + i + 2) → α),
      swapAt i n row = row ∘ adjacentPerm i n
  | 0, n, α, row => by
      funext j
      refine Fin.cases ?_ (fun j => ?_) j
      · simp [swapAt, adjacentPerm, adjacentLeft, adjacentRight]
      · refine Fin.cases ?_ (fun j => ?_) j
        · simp [swapAt, adjacentPerm, adjacentLeft, adjacentRight]
        · have hzero :
              (j.succ.succ : Fin (n + 2)) ≠ (0 : Fin (n + 2)) := by simp
          have hone :
              (j.succ.succ : Fin (n + 2)) ≠ (1 : Fin (n + 2)) := by
            intro h
            have hv := congrArg Fin.val h
            simp at hv
          simp [swapAt, adjacentPerm, adjacentLeft, adjacentRight,
            Equiv.swap_apply_def, hzero, hone]
          rfl
  | i + 1, n, α, row => by
      funext j
      refine Fin.cases ?_ (fun j => ?_) j
      · have hleft :
            (0 : Fin (n + (i + 1) + 2)) ≠ adjacentLeft (i + 1) n := by
          intro h
          have hv := congrArg Fin.val h
          simp [adjacentLeft] at hv
        have hright :
            (0 : Fin (n + (i + 1) + 2)) ≠ adjacentRight (i + 1) n := by
          intro h
          have hv := congrArg Fin.val h
          simp [adjacentRight] at hv
        simp [swapAt, adjacentPerm, Equiv.swap_apply_def, hleft, hright]
      · have ih :=
          congrFun (swapAt_eq_comp_adjacentPerm i n (Fin.tail row)) j
        change
          swapAt i n (Fin.tail row) j =
            row (adjacentPerm (i + 1) n j.succ)
        rw [ih]
        change
          row ((adjacentPerm i n j).succ) =
            row (adjacentPerm (i + 1) n j.succ)
        apply congrArg row
        apply Fin.ext
        by_cases hleft : j = adjacentLeft i n
        · subst j
          simp [adjacentPerm, adjacentLeft, adjacentRight]
        · by_cases hright : j = adjacentRight i n
          · subst j
            simp [adjacentPerm, adjacentLeft, adjacentRight]
          · have hleftSucc :
                j.succ ≠ adjacentLeft (i + 1) n := by
              intro h
              apply hleft
              apply Fin.ext
              have hv := congrArg Fin.val h
              simp [adjacentLeft] at hv ⊢
              omega
            have hrightSucc :
                j.succ ≠ adjacentRight (i + 1) n := by
              intro h
              apply hright
              apply Fin.ext
              have hv := congrArg Fin.val h
              simp [adjacentRight] at hv ⊢
              omega
            simp [adjacentPerm, Equiv.swap_apply_def, hleft, hright,
              hleftSucc, hrightSucc]

lemma homogeneousComponent_rename_adjacent
    (i n : ℕ) (p : MvPolynomial (Fin (n + i + 2)) ℚ)
    (f : (Fin (n + i + 2) → ℤ) → ℤ)
    (hrep : ∀ row,
      MvPolynomial.eval (intCastFun row) p = (f row : ℚ))
    (hfull : IsFullyShiftAntisymmetric (n + i + 2) f)
    (d : ℕ) (hdegree : p.totalDegree ≤ d) :
    MvPolynomial.rename (adjacentPerm i n)
        (MvPolynomial.homogeneousComponent d p) =
      -MvPolynomial.homogeneousComponent d p := by
  apply mvPolynomial_eq_of_int_eval_eq
  intro row
  rw [MvPolynomial.eval_rename, MvPolynomial.eval_neg]
  rw [← swapAt_eq_comp_adjacentPerm]
  have h :=
    homogeneousComponent_swapAt_eval i n p f hrep hfull d hdegree row
  rw [← intCastFun_swapAt]
  linarith

lemma homogeneousComponent_rename_adjacent_of_size
    (i n m : ℕ) (hsize : n + i + 2 = m)
    (p : MvPolynomial (Fin m) ℚ)
    (f : (Fin m → ℤ) → ℤ)
    (hrep : ∀ row,
      MvPolynomial.eval (intCastFun row) p = (f row : ℚ))
    (hfull : IsFullyShiftAntisymmetric m f)
    (d : ℕ) (hdegree : p.totalDegree ≤ d) :
    MvPolynomial.rename
        (Equiv.swap (⟨i, by omega⟩ : Fin m)
          (⟨i + 1, by omega⟩ : Fin m))
        (MvPolynomial.homogeneousComponent d p) =
      -MvPolynomial.homogeneousComponent d p := by
  subst m
  simpa only [adjacentPerm, adjacentLeft, adjacentRight] using
    homogeneousComponent_rename_adjacent
      i n p f hrep hfull d hdegree

lemma rename_eq_sign_smul_of_adjacent
    (m : ℕ) (H : MvPolynomial (Fin (m + 1)) ℚ)
    (hadj : ∀ j : Fin m,
      MvPolynomial.rename (Equiv.swap j.castSucc j.succ) H = -H)
    (e : Equiv.Perm (Fin (m + 1))) :
    MvPolynomial.rename e H =
      ((Equiv.Perm.sign e : ℤˣ) : ℤ) • H := by
  let S : Submonoid (Equiv.Perm (Fin (m + 1))) :=
    { carrier := {e : Equiv.Perm (Fin (m + 1)) |
        MvPolynomial.rename e H =
          ((Equiv.Perm.sign e : ℤˣ) : ℤ) • H}
      one_mem' := by
        change MvPolynomial.rename (1 : Equiv.Perm (Fin (m + 1))) H =
          (((Equiv.Perm.sign (1 : Equiv.Perm (Fin (m + 1))) : ℤˣ) : ℤ) • H)
        rw [Equiv.Perm.sign_one]
        simp only [Units.val_one, one_zsmul]
        change MvPolynomial.rename id H = H
        exact MvPolynomial.rename_id_apply H
      mul_mem' := by
        intro a b ha hb
        change MvPolynomial.rename a H =
          ((Equiv.Perm.sign a : ℤˣ) : ℤ) • H at ha
        change MvPolynomial.rename b H =
          ((Equiv.Perm.sign b : ℤˣ) : ℤ) • H at hb
        change MvPolynomial.rename (a * b) H =
          ((Equiv.Perm.sign (a * b) : ℤˣ) : ℤ) • H
        rw [Equiv.Perm.sign_mul]
        change MvPolynomial.rename (a * b) H =
          (((Equiv.Perm.sign a : ℤˣ) : ℤ) *
            ((Equiv.Perm.sign b : ℤˣ) : ℤ)) • H
        calc
          MvPolynomial.rename (a * b) H =
              MvPolynomial.rename a (MvPolynomial.rename b H) := by
                rw [MvPolynomial.rename_rename]
                rfl
          _ = MvPolynomial.rename a
              (((Equiv.Perm.sign b : ℤˣ) : ℤ) • H) := by rw [hb]
          _ = ((Equiv.Perm.sign b : ℤˣ) : ℤ) •
              MvPolynomial.rename a H := by rw [map_zsmul]
          _ = ((Equiv.Perm.sign b : ℤˣ) : ℤ) •
              (((Equiv.Perm.sign a : ℤˣ) : ℤ) • H) := by rw [ha]
          _ = (((Equiv.Perm.sign a : ℤˣ) : ℤ) *
                ((Equiv.Perm.sign b : ℤˣ) : ℤ)) • H := by
              rw [← mul_smul, mul_comm] }
  have hgenerators :
      Set.range (fun j : Fin m => Equiv.swap j.castSucc j.succ) ⊆ S := by
    rintro _ ⟨j, rfl⟩
    change
      MvPolynomial.rename (Equiv.swap j.castSucc j.succ) H =
        ((Equiv.Perm.sign (Equiv.swap j.castSucc j.succ) : ℤˣ) : ℤ) • H
    rw [Equiv.Perm.sign_swap (by
      intro h
      have hv := congrArg Fin.val h
      simp at hv)]
    simpa using hadj j
  have hclosure :
      Submonoid.closure
          (Set.range (fun j : Fin m => Equiv.swap j.castSucc j.succ)) ≤ S :=
    Submonoid.closure_le.mpr hgenerators
  have he : e ∈ S := by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ m] at hclosure
    exact hclosure (by simp)
  exact he

lemma homogeneousComponent_rename_perm
    (m : ℕ) (p : MvPolynomial (Fin (m + 1)) ℚ)
    (f : (Fin (m + 1) → ℤ) → ℤ)
    (hrep : ∀ row,
      MvPolynomial.eval (intCastFun row) p = (f row : ℚ))
    (hfull : IsFullyShiftAntisymmetric (m + 1) f)
    (d : ℕ) (hdegree : p.totalDegree ≤ d)
    (e : Equiv.Perm (Fin (m + 1))) :
    MvPolynomial.rename e (MvPolynomial.homogeneousComponent d p) =
      ((Equiv.Perm.sign e : ℤˣ) : ℤ) •
        MvPolynomial.homogeneousComponent d p := by
  apply rename_eq_sign_smul_of_adjacent m
  intro j
  let k := m - j.1 - 1
  have hsize : k + j.1 + 2 = m + 1 := by
    dsimp only [k]
    omega
  have hadj :=
    homogeneousComponent_rename_adjacent_of_size
      j.1 k (m + 1) hsize p f hrep hfull d hdegree
  have hleft :
      (⟨j.1, by omega⟩ : Fin (m + 1)) = j.castSucc := by
    apply Fin.ext
    rfl
  have hright :
      (⟨j.1 + 1, by omega⟩ : Fin (m + 1)) = j.succ := by
    apply Fin.ext
    rfl
  rw [hleft, hright] at hadj
  exact hadj

end Submission.Helpers
