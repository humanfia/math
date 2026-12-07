import Submission.Escalator.OneOneThreeArithmetic

open LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem
open scoped Matrix

namespace Submission.Escalator

private def gramDiagNat (Q change : Matrix (Fin 3) (Fin 3) ℤ) (i : Fin 3) : ℕ :=
  (gram Q change i i).toNat

private theorem gramDiagNat_cast {Q change : Matrix (Fin 3) (Fin 3) ℤ}
    (hQ : Q.PosDef) (hchange : IsUnit change) (i : Fin 3) :
    (gramDiagNat Q change i : ℤ) = gram Q change i i := by
  rw [gramDiagNat, Int.toNat_of_nonneg]
  exact (gram_posDef hQ (Matrix.mulVec_injective_of_isUnit hchange)).diag_pos.le

theorem exists_lexicographically_reduced_gram_basis
    {Q : Matrix (Fin 3) (Fin 3) ℤ} (hQ : Q.PosDef) :
    ∃ change : Matrix (Fin 3) (Fin 3) ℤ,
      IsUnit change ∧
        (∀ other : Matrix (Fin 3) (Fin 3) ℤ, IsUnit other →
          gram Q change 0 0 ≤ gram Q other 0 0) ∧
        (∀ other : Matrix (Fin 3) (Fin 3) ℤ, IsUnit other →
          gram Q other 0 0 = gram Q change 0 0 →
          gram Q change 1 1 ≤ gram Q other 1 1) ∧
        (∀ other : Matrix (Fin 3) (Fin 3) ℤ, IsUnit other →
          gram Q other 0 0 = gram Q change 0 0 →
          gram Q other 1 1 = gram Q change 1 1 →
          gram Q change 2 2 ≤ gram Q other 2 2) := by
  classical
  have hfirstExists : ∃ value : ℕ, ∃ change : Matrix (Fin 3) (Fin 3) ℤ,
      IsUnit change ∧ gramDiagNat Q change 0 = value := by
    refine ⟨gramDiagNat Q 1 0, 1, isUnit_one, rfl⟩
  let first := Nat.find hfirstExists
  obtain ⟨firstChange, hfirstChange, hfirstValue⟩ := Nat.find_spec hfirstExists
  have hsecondExists : ∃ value : ℕ, ∃ change : Matrix (Fin 3) (Fin 3) ℤ,
      IsUnit change ∧ gramDiagNat Q change 0 = first ∧
        gramDiagNat Q change 1 = value := by
    exact ⟨gramDiagNat Q firstChange 1, firstChange, hfirstChange,
      hfirstValue, rfl⟩
  let second := Nat.find hsecondExists
  obtain ⟨secondChange, hsecondChange, hsecondFirst, hsecondValue⟩ :=
    Nat.find_spec hsecondExists
  have hthirdExists : ∃ value : ℕ, ∃ change : Matrix (Fin 3) (Fin 3) ℤ,
      IsUnit change ∧ gramDiagNat Q change 0 = first ∧
        gramDiagNat Q change 1 = second ∧ gramDiagNat Q change 2 = value := by
    exact ⟨gramDiagNat Q secondChange 2, secondChange, hsecondChange,
      hsecondFirst, hsecondValue, rfl⟩
  let third := Nat.find hthirdExists
  obtain ⟨change, hchange, hchangeFirst, hchangeSecond, hchangeThird⟩ :=
    Nat.find_spec hthirdExists
  refine ⟨change, hchange, ?_, ?_, ?_⟩
  · intro other hother
    have hnat : gramDiagNat Q change 0 ≤ gramDiagNat Q other 0 := by
      rw [hchangeFirst]
      exact Nat.find_min' hfirstExists ⟨other, hother, rfl⟩
    rw [← gramDiagNat_cast hQ hchange, ← gramDiagNat_cast hQ hother]
    exact_mod_cast hnat
  · intro other hother hfirst
    have hotherFirst : gramDiagNat Q other 0 = first := by
      rw [gramDiagNat, hfirst, ← gramDiagNat]
      exact hchangeFirst
    have hnat : gramDiagNat Q change 1 ≤ gramDiagNat Q other 1 := by
      rw [hchangeSecond]
      exact Nat.find_min' hsecondExists ⟨other, hother, hotherFirst, rfl⟩
    rw [← gramDiagNat_cast hQ hchange, ← gramDiagNat_cast hQ hother]
    exact_mod_cast hnat
  · intro other hother hfirst hsecond
    have hotherFirst : gramDiagNat Q other 0 = first := by
      rw [gramDiagNat, hfirst, ← gramDiagNat]
      exact hchangeFirst
    have hotherSecond : gramDiagNat Q other 1 = second := by
      rw [gramDiagNat, hsecond, ← gramDiagNat]
      exact hchangeSecond
    have hnat : gramDiagNat Q change 2 ≤ gramDiagNat Q other 2 := by
      rw [hchangeThird]
      exact Nat.find_min' hthirdExists
        ⟨other, hother, hotherFirst, hotherSecond, rfl⟩
    rw [← gramDiagNat_cast hQ hchange, ← gramDiagNat_cast hQ hother]
    exact_mod_cast hnat

private def swapFirstSecond : Matrix (Fin 3) (Fin 3) ℤ :=
  !![0, 1, 0; 1, 0, 0; 0, 0, 1]

private def swapSecondThird : Matrix (Fin 3) (Fin 3) ℤ :=
  !![1, 0, 0; 0, 0, 1; 0, 1, 0]

private def shearSecondByFirst (coefficient : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  !![1, coefficient, 0; 0, 1, 0; 0, 0, 1]

private def shearThirdByFirst (coefficient : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  !![1, 0, coefficient; 0, 1, 0; 0, 0, 1]

private def shearThirdBySecond (coefficient : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  !![1, 0, 0; 0, 1, coefficient; 0, 0, 1]

private def signedSumFirst (second third : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  !![1, 0, 0; second, 1, 0; third, 0, 1]

private theorem swapFirstSecond_isUnit : IsUnit swapFirstSecond := by
  have hdet : swapFirstSecond.det = -1 := by decide
  rw [Matrix.isUnit_iff_isUnit_det, hdet]
  norm_num

private theorem swapSecondThird_isUnit : IsUnit swapSecondThird := by
  have hdet : swapSecondThird.det = -1 := by decide
  rw [Matrix.isUnit_iff_isUnit_det, hdet]
  norm_num

private theorem shearSecondByFirst_isUnit (coefficient : ℤ) :
    IsUnit (shearSecondByFirst coefficient) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  convert isUnit_one
  simp [shearSecondByFirst, Matrix.det_fin_three]

private theorem shearThirdByFirst_isUnit (coefficient : ℤ) :
    IsUnit (shearThirdByFirst coefficient) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  convert isUnit_one
  simp [shearThirdByFirst, Matrix.det_fin_three]

private theorem shearThirdBySecond_isUnit (coefficient : ℤ) :
    IsUnit (shearThirdBySecond coefficient) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  convert isUnit_one
  simp [shearThirdBySecond, Matrix.det_fin_three]

private theorem signedSumFirst_isUnit (second third : ℤ) :
    IsUnit (signedSumFirst second third) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  convert isUnit_one
  simp [signedSumFirst, Matrix.det_fin_three]

def IsMinkowskiReducedTernary (A : Matrix (Fin 3) (Fin 3) ℤ) : Prop :=
  A 0 0 ≤ A 1 1 ∧
    A 1 1 ≤ A 2 2 ∧
    |2 * A 0 1| ≤ A 0 0 ∧
    |2 * A 0 2| ≤ A 0 0 ∧
    |2 * A 1 2| ≤ A 1 1 ∧
    A 0 0 ≤ A 0 0 + A 1 1 + A 2 2 +
      2 * A 0 1 + 2 * A 0 2 + 2 * A 1 2 ∧
    A 0 0 ≤ A 0 0 + A 1 1 + A 2 2 +
      2 * A 0 1 - 2 * A 0 2 - 2 * A 1 2 ∧
    A 0 0 ≤ A 0 0 + A 1 1 + A 2 2 -
      2 * A 0 1 + 2 * A 0 2 - 2 * A 1 2 ∧
    A 0 0 ≤ A 0 0 + A 1 1 + A 2 2 -
      2 * A 0 1 - 2 * A 0 2 + 2 * A 1 2

theorem exists_minkowski_reduced_gram_basis
    {Q : Matrix (Fin 3) (Fin 3) ℤ} (hQ : Q.PosDef) :
    ∃ change : Matrix (Fin 3) (Fin 3) ℤ,
      IsUnit change ∧ IsMinkowskiReducedTernary (gram Q change) := by
  obtain ⟨change, hchange, hfirst, hsecond, hthird⟩ :=
    exists_lexicographically_reduced_gram_basis hQ
  let A := gram Q change
  have hA : A.PosDef := gram_posDef hQ (Matrix.mulVec_injective_of_isUnit hchange)
  have h10 : A 1 0 = A 0 1 := by
    have hentry := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℤ => M 1 0)
      hA.isHermitian
    simpa [A] using hentry.symm
  have h20 : A 2 0 = A 0 2 := by
    have hentry := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℤ => M 2 0)
      hA.isHermitian
    simpa [A] using hentry.symm
  have h21 : A 2 1 = A 1 2 := by
    have hentry := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℤ => M 2 1)
      hA.isHermitian
    simpa [A] using hentry.symm
  have hfirstSecond : A 0 0 ≤ A 1 1 := by
    have h := hfirst (change * swapFirstSecond)
      (hchange.mul swapFirstSecond_isUnit)
    rw [← gram_mul] at h
    simpa [A, gram, swapFirstSecond, Matrix.mul_apply, Fin.sum_univ_three] using h
  have hsecondThird : A 1 1 ≤ A 2 2 := by
    have hfirstEntry : gram Q (change * swapSecondThird) 0 0 = A 0 0 := by
      rw [← gram_mul]
      simp [A, gram, swapSecondThird, Matrix.mul_apply, Fin.sum_univ_three]
    have h := hsecond (change * swapSecondThird)
      (hchange.mul swapSecondThird_isUnit) hfirstEntry
    rw [← gram_mul] at h
    simpa [A, gram, swapSecondThird, Matrix.mul_apply, Fin.sum_univ_three] using h
  have h01lower : -A 0 0 ≤ 2 * A 0 1 := by
    have hfirstEntry : gram Q (change * shearSecondByFirst 1) 0 0 = A 0 0 := by
      rw [← gram_mul]
      simp [A, gram, shearSecondByFirst, Matrix.mul_apply, Fin.sum_univ_three]
    have h := hsecond (change * shearSecondByFirst 1)
      (hchange.mul (shearSecondByFirst_isUnit 1)) hfirstEntry
    rw [← gram_mul] at h
    change A 1 1 ≤ gram A (shearSecondByFirst 1) 1 1 at h
    simp [gram, shearSecondByFirst, Matrix.mul_apply, Fin.sum_univ_three,
      h10] at h
    nlinarith
  have h01upper : 2 * A 0 1 ≤ A 0 0 := by
    have hfirstEntry : gram Q (change * shearSecondByFirst (-1)) 0 0 = A 0 0 := by
      rw [← gram_mul]
      simp [A, gram, shearSecondByFirst, Matrix.mul_apply, Fin.sum_univ_three]
    have h := hsecond (change * shearSecondByFirst (-1))
      (hchange.mul (shearSecondByFirst_isUnit (-1))) hfirstEntry
    rw [← gram_mul] at h
    change A 1 1 ≤ gram A (shearSecondByFirst (-1)) 1 1 at h
    simp [gram, shearSecondByFirst, Matrix.mul_apply, Fin.sum_univ_three,
      h10] at h
    nlinarith
  have h02lower : -A 0 0 ≤ 2 * A 0 2 := by
    have hfirstEntry : gram Q (change * shearThirdByFirst 1) 0 0 = A 0 0 := by
      rw [← gram_mul]
      simp [A, gram, shearThirdByFirst, Matrix.mul_apply, Fin.sum_univ_three]
    have hsecondEntry : gram Q (change * shearThirdByFirst 1) 1 1 = A 1 1 := by
      rw [← gram_mul]
      simp [A, gram, shearThirdByFirst, Matrix.mul_apply, Fin.sum_univ_three]
    have h := hthird (change * shearThirdByFirst 1)
      (hchange.mul (shearThirdByFirst_isUnit 1)) hfirstEntry hsecondEntry
    rw [← gram_mul] at h
    change A 2 2 ≤ gram A (shearThirdByFirst 1) 2 2 at h
    simp [gram, shearThirdByFirst, Matrix.mul_apply, Fin.sum_univ_three,
      h20] at h
    nlinarith
  have h02upper : 2 * A 0 2 ≤ A 0 0 := by
    have hfirstEntry : gram Q (change * shearThirdByFirst (-1)) 0 0 = A 0 0 := by
      rw [← gram_mul]
      simp [A, gram, shearThirdByFirst, Matrix.mul_apply, Fin.sum_univ_three]
    have hsecondEntry : gram Q (change * shearThirdByFirst (-1)) 1 1 = A 1 1 := by
      rw [← gram_mul]
      simp [A, gram, shearThirdByFirst, Matrix.mul_apply, Fin.sum_univ_three]
    have h := hthird (change * shearThirdByFirst (-1))
      (hchange.mul (shearThirdByFirst_isUnit (-1))) hfirstEntry hsecondEntry
    rw [← gram_mul] at h
    change A 2 2 ≤ gram A (shearThirdByFirst (-1)) 2 2 at h
    simp [gram, shearThirdByFirst, Matrix.mul_apply, Fin.sum_univ_three,
      h20] at h
    nlinarith
  have h12lower : -A 1 1 ≤ 2 * A 1 2 := by
    have hfirstEntry : gram Q (change * shearThirdBySecond 1) 0 0 = A 0 0 := by
      rw [← gram_mul]
      simp [A, gram, shearThirdBySecond, Matrix.mul_apply, Fin.sum_univ_three]
    have hsecondEntry : gram Q (change * shearThirdBySecond 1) 1 1 = A 1 1 := by
      rw [← gram_mul]
      simp [A, gram, shearThirdBySecond, Matrix.mul_apply, Fin.sum_univ_three]
    have h := hthird (change * shearThirdBySecond 1)
      (hchange.mul (shearThirdBySecond_isUnit 1)) hfirstEntry hsecondEntry
    rw [← gram_mul] at h
    change A 2 2 ≤ gram A (shearThirdBySecond 1) 2 2 at h
    simp [gram, shearThirdBySecond, Matrix.mul_apply, Fin.sum_univ_three,
      h21] at h
    nlinarith
  have h12upper : 2 * A 1 2 ≤ A 1 1 := by
    have hfirstEntry : gram Q (change * shearThirdBySecond (-1)) 0 0 = A 0 0 := by
      rw [← gram_mul]
      simp [A, gram, shearThirdBySecond, Matrix.mul_apply, Fin.sum_univ_three]
    have hsecondEntry : gram Q (change * shearThirdBySecond (-1)) 1 1 = A 1 1 := by
      rw [← gram_mul]
      simp [A, gram, shearThirdBySecond, Matrix.mul_apply, Fin.sum_univ_three]
    have h := hthird (change * shearThirdBySecond (-1))
      (hchange.mul (shearThirdBySecond_isUnit (-1))) hfirstEntry hsecondEntry
    rw [← gram_mul] at h
    change A 2 2 ≤ gram A (shearThirdBySecond (-1)) 2 2 at h
    simp [gram, shearThirdBySecond, Matrix.mul_apply, Fin.sum_univ_three,
      h21] at h
    nlinarith
  have hsigned (second third : ℤ) :
      A 0 0 ≤ gram A (signedSumFirst second third) 0 0 := by
    have h := hfirst (change * signedSumFirst second third)
      (hchange.mul (signedSumFirst_isUnit second third))
    rwa [← gram_mul] at h
  have hpp := hsigned 1 1
  have hpn := hsigned 1 (-1)
  have hnp := hsigned (-1) 1
  have hnn := hsigned (-1) (-1)
  simp [gram, signedSumFirst, Matrix.mul_apply, Fin.sum_univ_three,
    h10, h20, h21] at hpp hpn hnp hnn
  refine ⟨change, hchange, ?_⟩
  change IsMinkowskiReducedTernary A
  refine ⟨hfirstSecond, hsecondThird, (abs_le.mpr ⟨h01lower, h01upper⟩),
    (abs_le.mpr ⟨h02lower, h02upper⟩),
    (abs_le.mpr ⟨h12lower, h12upper⟩), ?_⟩
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor <;> nlinarith

private def conormTreePolynomial (p q r u v w : ℤ) : ℤ :=
  p * q * r + p * q * v + p * q * w + p * r * u +
    p * r * w + p * u * v + p * u * w + p * v * w +
    q * r * u + q * r * v + q * u * v + q * u * w +
    q * v * w + r * u * v + r * u * w + r * v * w

private theorem le_triple_product_of_one_le (x y z : ℤ)
    (hx : 0 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) : x ≤ x * y * z := by
  have hy0 : 0 ≤ y - 1 := by omega
  have hz0 : 0 ≤ z - 1 := by omega
  have hyz : 1 ≤ y * z := by
    nlinarith [mul_nonneg hy0 hz0]
  have hyz0 : 0 ≤ y * z - 1 := by omega
  nlinarith [mul_nonneg hx hyz0]

set_option maxHeartbeats 2000000 in
private theorem first_conorm_le_three {p q r u v w : ℤ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (htree : conormTreePolynomial p q r u v w = 3) : p ≤ 3 := by
  by_contra hbound
  have hp4 : 4 ≤ p := by omega
  by_cases hq0 : q = 0 <;> by_cases hr0 : r = 0 <;>
    by_cases hu0 : u = 0 <;> by_cases hv0 : v = 0 <;> by_cases hw0 : w = 0
  all_goals simp_all [conormTreePolynomial]
  all_goals
    try have hpqr : p ≤ p * q * r :=
      le_triple_product_of_one_le p q r hp (by omega) (by omega)
    try have hpqv : p ≤ p * q * v :=
      le_triple_product_of_one_le p q v hp (by omega) (by omega)
    try have hpqw : p ≤ p * q * w :=
      le_triple_product_of_one_le p q w hp (by omega) (by omega)
    try have hpru : p ≤ p * r * u :=
      le_triple_product_of_one_le p r u hp (by omega) (by omega)
    try have hprw : p ≤ p * r * w :=
      le_triple_product_of_one_le p r w hp (by omega) (by omega)
    try have hpuv : p ≤ p * u * v :=
      le_triple_product_of_one_le p u v hp (by omega) (by omega)
    try have hpuw : p ≤ p * u * w :=
      le_triple_product_of_one_le p u w hp (by omega) (by omega)
    try have hpvw : p ≤ p * v * w :=
      le_triple_product_of_one_le p v w hp (by omega) (by omega)
  all_goals
    have hpqr0 : 0 ≤ p * q * r := by positivity
    have hpqv0 : 0 ≤ p * q * v := by positivity
    have hpqw0 : 0 ≤ p * q * w := by positivity
    have hpru0 : 0 ≤ p * r * u := by positivity
    have hprw0 : 0 ≤ p * r * w := by positivity
    have hpuv0 : 0 ≤ p * u * v := by positivity
    have hpuw0 : 0 ≤ p * u * w := by positivity
    have hpvw0 : 0 ≤ p * v * w := by positivity
    have hqru0 : 0 ≤ q * r * u := by positivity
    have hqrv0 : 0 ≤ q * r * v := by positivity
    have hquv0 : 0 ≤ q * u * v := by positivity
    have hquw0 : 0 ≤ q * u * w := by positivity
    have hqvw0 : 0 ≤ q * v * w := by positivity
    have hruv0 : 0 ≤ r * u * v := by positivity
    have hruw0 : 0 ≤ r * u * w := by positivity
    have hrvw0 : 0 ≤ r * v * w := by positivity
    nlinarith

private theorem conorms_le_three {p q r u v w : ℤ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (htree : conormTreePolynomial p q r u v w = 3) :
    p ≤ 3 ∧ q ≤ 3 ∧ r ≤ 3 ∧ u ≤ 3 ∧ v ≤ 3 ∧ w ≤ 3 := by
  have hqtree : conormTreePolynomial q p r u w v = 3 := by
    rw [← htree]
    simp only [conormTreePolynomial]
    ring
  have hrtree : conormTreePolynomial r q p w v u = 3 := by
    rw [← htree]
    simp only [conormTreePolynomial]
    ring
  have hutree : conormTreePolynomial u p v q w r = 3 := by
    rw [← htree]
    simp only [conormTreePolynomial]
    ring
  have hvtree : conormTreePolynomial v p u r w q = 3 := by
    rw [← htree]
    simp only [conormTreePolynomial]
    ring
  have hwtree : conormTreePolynomial w q u r v p = 3 := by
    rw [← htree]
    simp only [conormTreePolynomial]
    ring
  exact ⟨first_conorm_le_three hp hq hr hu hv hw htree,
    first_conorm_le_three hq hp hr hu hw hv hqtree,
    first_conorm_le_three hr hq hp hw hv hu hrtree,
    first_conorm_le_three hu hp hv hq hw hr hutree,
    first_conorm_le_three hv hp hu hr hw hq hvtree,
    first_conorm_le_three hw hq hu hr hv hp hwtree⟩

private def conormTreePolynomialNat (p q r u v w : ℕ) : ℕ :=
  p * q * r + p * q * v + p * q * w + p * r * u +
    p * r * w + p * u * v + p * u * w + p * v * w +
    q * r * u + q * r * v + q * u * v + q * u * w +
    q * v * w + r * u * v + r * u * w + r * v * w

private theorem finite_conorm_tree_has_small_degree :
    ∀ p q r u v w : Fin 4,
      conormTreePolynomialNat p q r u v w = 3 →
        p.val + u.val + v.val < 2 ∨ q.val + u.val + w.val < 2 ∨
          r.val + v.val + w.val < 2 ∨ p.val + q.val + r.val < 2 := by
  decide

private theorem conorm_tree_has_small_degree {p q r u v w : ℤ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (htree : conormTreePolynomial p q r u v w = 3) :
    p + u + v < 2 ∨ q + u + w < 2 ∨ r + v + w < 2 ∨ p + q + r < 2 := by
  obtain ⟨hp3, hq3, hr3, hu3, hv3, hw3⟩ :=
    conorms_le_three hp hq hr hu hv hw htree
  let p4 : Fin 4 := ⟨p.toNat, by omega⟩
  let q4 : Fin 4 := ⟨q.toNat, by omega⟩
  let r4 : Fin 4 := ⟨r.toNat, by omega⟩
  let u4 : Fin 4 := ⟨u.toNat, by omega⟩
  let v4 : Fin 4 := ⟨v.toNat, by omega⟩
  let w4 : Fin 4 := ⟨w.toNat, by omega⟩
  have hpcast : (p.toNat : ℤ) = p := Int.toNat_of_nonneg hp
  have hqcast : (q.toNat : ℤ) = q := Int.toNat_of_nonneg hq
  have hrcast : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr
  have hucast : (u.toNat : ℤ) = u := Int.toNat_of_nonneg hu
  have hvcast : (v.toNat : ℤ) = v := Int.toNat_of_nonneg hv
  have hwcast : (w.toNat : ℤ) = w := Int.toNat_of_nonneg hw
  have htreeNat : conormTreePolynomialNat p4 q4 r4 u4 v4 w4 = 3 := by
    change conormTreePolynomialNat p.toNat q.toNat r.toNat u.toNat v.toNat w.toNat = 3
    apply Int.ofNat_injective
    push_cast
    simpa [conormTreePolynomialNat, conormTreePolynomial, hpcast, hqcast,
      hrcast, hucast, hvcast, hwcast] using htree
  have hsmall := finite_conorm_tree_has_small_degree p4 q4 r4 u4 v4 w4 htreeNat
  rcases hsmall with hsmall | hsmall | hsmall | hsmall
  · left
    simp only [p4, u4, v4] at hsmall
    omega
  · right; left
    simp only [q4, u4, w4] at hsmall
    omega
  · right; right; left
    simp only [r4, v4, w4] at hsmall
    omega
  · right; right; right
    simp only [p4, q4, r4] at hsmall
    omega

private theorem det_gram_of_isUnit {Q change : Matrix (Fin 3) (Fin 3) ℤ}
    (hchange : IsUnit change) : (gram Q change).det = Q.det := by
  have hdetUnit : IsUnit change.det := (Matrix.isUnit_iff_isUnit_det change).mp hchange
  rcases Int.isUnit_iff.mp hdetUnit with hdet | hdet
  · simp [gram, Matrix.det_mul, Matrix.det_transpose, hdet]
  · simp [gram, Matrix.det_mul, Matrix.det_transpose, hdet]

set_option maxHeartbeats 2000000 in
private theorem minkowski_reduced_det_three_first_eq_one
    {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : A.PosDef)
    (hreduced : IsMinkowskiReducedTernary A) (hdet : A.det = 3) :
    A 0 0 = 1 := by
  rcases hreduced with ⟨hab, hbc, htBound, hsBound, hrBound,
    hpp, hpn, hnp, hnn⟩
  let a := A 0 0
  let b := A 1 1
  let c := A 2 2
  let t := A 0 1
  let s := A 0 2
  let r := A 1 2
  have ha : 0 < a := hA.diag_pos
  have hb : 0 < b := hA.diag_pos
  have hc : 0 < c := hA.diag_pos
  have h10 : A 1 0 = t := by
    have hentry := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℤ => M 1 0)
      hA.isHermitian
    simpa [t] using hentry.symm
  have h20 : A 2 0 = s := by
    have hentry := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℤ => M 2 0)
      hA.isHermitian
    simpa [s] using hentry.symm
  have h21 : A 2 1 = r := by
    have hentry := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℤ => M 2 1)
      hA.isHermitian
    simpa [r] using hentry.symm
  have hdetFormula :
      a * b * c + 2 * t * s * r - a * r ^ 2 - b * s ^ 2 - c * t ^ 2 = 3 := by
    rw [← hdet]
    simp [Matrix.det_fin_three, a, b, c, t, s, r, h10, h20, h21]
    ring
  have hab' : a ≤ b := hab
  have hbc' : b ≤ c := hbc
  have htAbs : |2 * t| ≤ a := htBound
  have hsAbs : |2 * s| ≤ a := hsBound
  have hrAbs : |2 * r| ≤ b := hrBound
  by_cases hproduct : 0 ≤ t * s * r
  · have htLinear := abs_le.mp htAbs
    have hsLinear := abs_le.mp hsAbs
    have hrLinear := abs_le.mp hrAbs
    have htSq : 4 * t ^ 2 ≤ a ^ 2 := by
      have hminus : 0 ≤ a - 2 * t := by omega
      have hplus : 0 ≤ a + 2 * t := by omega
      nlinarith only [mul_nonneg hminus hplus]
    have hsSq : 4 * s ^ 2 ≤ a ^ 2 := by
      have hminus : 0 ≤ a - 2 * s := by omega
      have hplus : 0 ≤ a + 2 * s := by omega
      nlinarith only [mul_nonneg hminus hplus]
    have hrSq : 4 * r ^ 2 ≤ b ^ 2 := by
      have hminus : 0 ≤ b - 2 * r := by omega
      have hplus : 0 ≤ b + 2 * r := by omega
      nlinarith only [mul_nonneg hminus hplus]
    have htScaled : 4 * c * t ^ 2 ≤ c * a ^ 2 := by
      have hdiff : 0 ≤ a ^ 2 - 4 * t ^ 2 := by nlinarith only [htSq]
      nlinarith only [mul_nonneg hc.le hdiff]
    have hsScaled : 4 * b * s ^ 2 ≤ b * a ^ 2 := by
      have hdiff : 0 ≤ a ^ 2 - 4 * s ^ 2 := by nlinarith only [hsSq]
      nlinarith only [mul_nonneg hb.le hdiff]
    have hrScaled : 4 * a * r ^ 2 ≤ a * b ^ 2 := by
      have hdiff : 0 ≤ b ^ 2 - 4 * r ^ 2 := by nlinarith only [hrSq]
      nlinarith only [mul_nonneg ha.le hdiff]
    have hsos : 0 ≤
        a * (b - a) * (3 * b + a) + a * (c - b) * (4 * b - a) := by
      have hfirst : 0 ≤ a * (b - a) * (3 * b + a) := by positivity
      have hfactor : 0 ≤ 4 * b - a := by nlinarith only [ha, hab']
      have hsecond : 0 ≤ a * (c - b) * (4 * b - a) :=
        mul_nonneg (mul_nonneg ha.le (sub_nonneg.mpr hbc')) hfactor
      exact add_nonneg hfirst hsecond
    have hdetSos :
        a ^ 3 + a * (b - a) * (3 * b + a) +
            a * (c - b) * (4 * b - a) ≤ 12 := by
      nlinarith only [hdetFormula, hproduct, htScaled, hsScaled, hrScaled]
    have haLeTwo : a ≤ 2 := by
      by_contra haNot
      have haThree : 3 ≤ a := by omega
      have hfactor : 0 ≤ a ^ 2 + 3 * a + 9 := by nlinarith [sq_nonneg a]
      have hcubic : 27 ≤ a ^ 3 := by
        nlinarith [mul_nonneg (by omega : 0 ≤ a - 3) hfactor]
      nlinarith
    by_cases haOne : a = 1
    · exact haOne
    have haTwo : a = 2 := by omega
    have hbLeTwo : b ≤ 2 := by
      by_contra hbNot
      have hbThree : 3 ≤ b := by omega
      have hproductLower : 11 ≤ (b - 2) * (3 * b + 2) := by
        have := mul_le_mul (by omega : 1 ≤ b - 2) (by omega : 11 ≤ 3 * b + 2)
          (by norm_num : 0 ≤ (11 : ℤ)) (by omega : 0 ≤ b - 2)
        norm_num at this ⊢
        exact this
      rw [haTwo] at hdetSos
      nlinarith
    have hbTwo : b = 2 := by omega
    have hcLeTwo : c ≤ 2 := by
      rw [haTwo, hbTwo] at hdetSos
      nlinarith
    have hcTwo : c = 2 := by omega
    have htRange : -1 ≤ t ∧ t ≤ 1 := by
      rw [haTwo] at htLinear
      omega
    have hsRange : -1 ≤ s ∧ s ≤ 1 := by
      rw [haTwo] at hsLinear
      omega
    have hrRange : -1 ≤ r ∧ r ≤ 1 := by
      rw [hbTwo] at hrLinear
      omega
    rcases htRange with ⟨htLower, htUpper⟩
    rcases hsRange with ⟨hsLower, hsUpper⟩
    rcases hrRange with ⟨hrLower, hrUpper⟩
    rw [haTwo, hbTwo, hcTwo] at hdetFormula
    interval_cases t <;> interval_cases s <;> interval_cases r
    all_goals norm_num at hdetFormula
  · have hproductNeg : t * s * r < 0 := by omega
    let u := |t|
    let v := |s|
    let w := |r|
    let p := a - u - v
    let q := b - u - w
    let z := c - v - w
    have htSize : 2 * u ≤ a := by simpa [u, abs_mul] using htAbs
    have hsSize : 2 * v ≤ a := by simpa [v, abs_mul] using hsAbs
    have hrSize : 2 * w ≤ b := by simpa [w, abs_mul] using hrAbs
    have hu : 0 ≤ u := abs_nonneg t
    have hv : 0 ≤ v := abs_nonneg s
    have hw : 0 ≤ w := abs_nonneg r
    have hp : 0 ≤ p := by dsimp [p]; nlinarith
    have hq : 0 ≤ q := by dsimp [q]; nlinarith
    have hz : 0 ≤ z := by dsimp [z]; nlinarith
    have hfourth : a ≤ p + q + z := by
      dsimp [p, q, z, u, v, w]
      by_cases ht : 0 ≤ t <;> by_cases hs : 0 ≤ s <;> by_cases hr : 0 ≤ r
      all_goals first
        | rw [abs_of_nonneg (by omega : 0 ≤ t)]
        | rw [abs_of_neg (by omega : t < 0)]
      all_goals first
        | rw [abs_of_nonneg (by omega : 0 ≤ s)]
        | rw [abs_of_neg (by omega : s < 0)]
      all_goals first
        | rw [abs_of_nonneg (by omega : 0 ≤ r)]
        | rw [abs_of_neg (by omega : r < 0)]
      all_goals try
        exfalso
        apply hproduct
        first
          | exact mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
          | have hpair := mul_nonneg_of_nonpos_of_nonpos
              (by omega : s ≤ 0) (by omega : r ≤ 0)
            simpa [mul_assoc] using mul_nonneg (by omega : 0 ≤ t) hpair
          | have hpair := mul_nonneg_of_nonpos_of_nonpos
              (by omega : t ≤ 0) (by omega : r ≤ 0)
            have hnonneg := mul_nonneg (by omega : 0 ≤ s) hpair
            nlinarith only [hnonneg]
          | exact mul_nonneg
              (mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)) (by omega)
      all_goals nlinarith
    have hproductAbs : t * s * r = -(u * v * w) := by
      have habs : |t * s * r| = u * v * w := by
        simp [u, v, w, abs_mul]
      rw [abs_of_neg hproductNeg] at habs
      nlinarith
    have htree : conormTreePolynomial p q z u v w = 3 := by
      rw [← hdetFormula]
      simp only [conormTreePolynomial]
      dsimp [p, q, z]
      rw [show 2 * t * s * r = -2 * (u * v * w) by nlinarith only [hproductAbs]]
      simp only [u, v, w]
      ring_nf
      rw [sq_abs t, sq_abs s, sq_abs r]
      ring
    have hsmall := conorm_tree_has_small_degree hp hq hz hu hv hw htree
    rcases hsmall with hsmall | hsmall | hsmall | hsmall
    · have hdegree : p + u + v = a := by dsimp [p]; ring
      nlinarith
    · have hdegree : q + u + w = b := by dsimp [q]; ring
      nlinarith
    · have hdegree : z + v + w = c := by dsimp [z]; ring
      nlinarith
    · nlinarith

private def negateThird : Matrix (Fin 3) (Fin 3) ℤ :=
  !![1, 0, 0; 0, 1, 0; 0, 0, -1]

private theorem negateThird_isUnit : IsUnit negateThird := by
  have hdet : negateThird.det = -1 := by decide
  rw [Matrix.isUnit_iff_isUnit_det, hdet]
  norm_num

set_option maxHeartbeats 2000000 in
theorem determinantThree_classification : DeterminantThreeClassification := by
  intro Q hQ hdetQ
  obtain ⟨change, hchange, hreduced⟩ := exists_minkowski_reduced_gram_basis hQ
  let A := gram Q change
  have hA : A.PosDef := gram_posDef hQ (Matrix.mulVec_injective_of_isUnit hchange)
  have hdetA : A.det = 3 := (det_gram_of_isUnit hchange).trans hdetQ
  have ha : A 0 0 = 1 :=
    minkowski_reduced_det_three_first_eq_one hA hreduced hdetA
  rcases hreduced with ⟨hab, hbc, htBound, hsBound, hrBound,
    hpp, hpn, hnp, hnn⟩
  change A 0 0 ≤ A 1 1 at hab
  change A 1 1 ≤ A 2 2 at hbc
  change |2 * A 0 1| ≤ A 0 0 at htBound
  change |2 * A 0 2| ≤ A 0 0 at hsBound
  change |2 * A 1 2| ≤ A 1 1 at hrBound
  have h10 : A 1 0 = A 0 1 := by
    have hentry := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℤ => M 1 0)
      hA.isHermitian
    simpa using hentry.symm
  have h20 : A 2 0 = A 0 2 := by
    have hentry := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℤ => M 2 0)
      hA.isHermitian
    simpa using hentry.symm
  have h21 : A 2 1 = A 1 2 := by
    have hentry := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℤ => M 2 1)
      hA.isHermitian
    simpa using hentry.symm
  have htZero : A 0 1 = 0 := by
    have hlinear := abs_le.mp htBound
    rw [ha] at hlinear
    omega
  have hsZero : A 0 2 = 0 := by
    have hlinear := abs_le.mp hsBound
    rw [ha] at hlinear
    omega
  let b := A 1 1
  let c := A 2 2
  let r := A 1 2
  have hb : 0 < b := hA.diag_pos
  have hc : 0 < c := hA.diag_pos
  have hbc' : b ≤ c := hbc
  have hrAbs : |2 * r| ≤ b := hrBound
  have hbinaryDet : b * c - r ^ 2 = 3 := by
    rw [← hdetA]
    simp [Matrix.det_fin_three, b, c, r, ha, htZero, hsZero, h10, h20, h21]
    ring
  have hrLinear := abs_le.mp hrAbs
  have hrSq : 4 * r ^ 2 ≤ b ^ 2 := by
    have hminus : 0 ≤ b - 2 * r := by omega
    have hplus : 0 ≤ b + 2 * r := by omega
    nlinarith only [mul_nonneg hminus hplus]
  have hbcMul : b ^ 2 ≤ b * c := by
    have hdiff : 0 ≤ c - b := by omega
    nlinarith only [mul_nonneg hb.le hdiff]
  have hbSquareBound : 3 * b ^ 2 ≤ 12 := by
    nlinarith only [hbinaryDet, hrSq, hbcMul]
  have hbLeTwo : b ≤ 2 := by
    by_contra hbNot
    have hbThree : 3 ≤ b := by omega
    have hbSquare : 9 ≤ b ^ 2 := by
      nlinarith only [mul_nonneg (by omega : 0 ≤ b - 3) (by omega : 0 ≤ b + 3)]
    nlinarith only [hbSquareBound, hbSquare]
  by_cases hbOne : b = 1
  · have hrZero : r = 0 := by omega
    have hcThree : c = 3 := by nlinarith only [hbinaryDet, hbOne, hrZero]
    have hcanonical : A = oneOneThreeTernaryForm := by
      apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [oneOneThreeTernaryForm, ha, hbOne, hcThree, htZero, hsZero,
          hrZero, h10, h20, h21, b, c, r]
    exact ⟨change, hchange, Or.inl hcanonical⟩
  · have hbTwo : b = 2 := by omega
    have hrSqLeOne : r ^ 2 ≤ 1 := by nlinarith only [hrSq, hbTwo]
    have hcLeTwo : c ≤ 2 := by
      nlinarith only [hbinaryDet, hrSqLeOne, hbTwo]
    have hcTwo : c = 2 := by omega
    have hrSquare : r ^ 2 = 1 := by
      nlinarith only [hbinaryDet, hbTwo, hcTwo]
    by_cases hrOne : r = 1
    · have hcanonical : A = alternateDeterminantThreeForm := by
        apply Matrix.ext
        intro i j
        fin_cases i <;> fin_cases j <;>
          simp [alternateDeterminantThreeForm, ha, hbTwo, hcTwo, htZero, hsZero,
            hrOne, h10, h20, h21, b, c, r]
      exact ⟨change, hchange, Or.inr hcanonical⟩
    · have hrNegOne : r = -1 := (sq_eq_one_iff.mp hrSquare).resolve_left hrOne
      let finalChange := change * negateThird
      have hfinalChange : IsUnit finalChange := hchange.mul negateThird_isUnit
      refine ⟨finalChange, hfinalChange, Or.inr ?_⟩
      change gram Q (change * negateThird) = alternateDeterminantThreeForm
      rw [← gram_mul]
      change gram A negateThird = alternateDeterminantThreeForm
      apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [gram, negateThird, alternateDeterminantThreeForm,
          Matrix.mul_apply, Fin.sum_univ_three, ha, hbTwo, hcTwo, htZero, hsZero,
          hrNegOne, h10, h20, h21, b, c, r]

theorem oneOneThree_regular :
    RegularTernaryKind.oneOneThree.RepresentsNonexceptions :=
  oneOneThree_regular_of_determinantThreeClassification determinantThree_classification

end Submission.Escalator
