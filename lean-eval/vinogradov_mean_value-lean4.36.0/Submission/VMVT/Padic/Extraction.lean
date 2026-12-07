import Submission.VMVT.Padic.Conditioning
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Polynomial.Pochhammer

noncomputable section

open scoped BigOperators ComplexConjugate
open Polynomial

namespace Submission.VMVT.Padic

theorem eval_translate_eq (q ξ y : ℤ) (j : ℕ) :
    (ξ + q * y) ^ j =
      ∑ i ∈ Finset.range (j + 1),
        ξ ^ i * (q * y) ^ (j - i) * (j.choose i : ℤ) := by
  exact add_pow ξ (q * y) j

def translatedMonomial (ξ : ℤ) (d : ℕ) : Polynomial ℤ :=
  positiveTaylor ξ (Polynomial.X ^ d)

def argumentScale (q : ℤ) (f : Polynomial ℤ) : Polynomial ℤ :=
  f.sum fun n a => Polynomial.monomial n (q ^ n * a)

lemma argumentScale_coeff (q : ℤ) (f : Polynomial ℤ) (n : ℕ) :
    (argumentScale q f).coeff n = q ^ n * f.coeff n := by
  classical
  rw [argumentScale, Polynomial.coeff_sum, Polynomial.sum_def]
  simp_rw [Polynomial.coeff_monomial, Finsupp.single_apply]
  rw [show (∑ x ∈ f.support, if x = n then q ^ x * f.coeff x else 0) =
      if n ∈ f.support then q ^ n * f.coeff n else 0 by
    convert Finset.sum_ite_eq f.support n (fun x => q ^ x * f.coeff x) using 1
    all_goals simp [eq_comm]]
  by_cases hn : n ∈ f.support
  · rw [if_pos hn]
  · have hcoeff : f.coeff n = 0 := by
      simpa [Polynomial.mem_support_iff] using hn
    rw [if_neg hn, hcoeff, mul_zero]

lemma argumentScale_eval (q y : ℤ) (f : Polynomial ℤ) :
    Polynomial.eval y (argumentScale q f) = Polynomial.eval (q * y) f := by
  rw [argumentScale, Polynomial.eval_sum, Polynomial.eval_eq_sum,
    Polynomial.sum_def]
  apply Finset.sum_congr rfl
  intro n hn
  rw [Polynomial.eval_monomial]
  ring

def coefficientPowQuotient (p e : ℕ) (f : Polynomial ℤ) : Polynomial ℤ :=
  f.sum fun n a => Polynomial.monomial n (a / (p ^ e : ℤ))

lemma coefficientPowQuotient_coeff (p e : ℕ) (f : Polynomial ℤ) (n : ℕ) :
    (coefficientPowQuotient p e f).coeff n = f.coeff n / (p ^ e : ℤ) := by
  classical
  rw [coefficientPowQuotient, Polynomial.coeff_sum, Polynomial.sum_def]
  simp_rw [Polynomial.coeff_monomial, Finsupp.single_apply]
  rw [show (∑ x ∈ f.support,
      if x = n then f.coeff x / (p ^ e : ℤ) else 0) =
      if n ∈ f.support then f.coeff n / (p ^ e : ℤ) else 0 by
    convert Finset.sum_ite_eq f.support n
      (fun x => f.coeff x / (p ^ e : ℤ)) using 1
    all_goals simp [eq_comm]]
  by_cases hn : n ∈ f.support
  · rw [if_pos hn]
  · have hcoeff : f.coeff n = 0 := by
      simpa [Polynomial.mem_support_iff] using hn
    rw [if_neg hn, hcoeff]
    simp

lemma coefficientPowQuotient_eval_mul
    (p e : ℕ) (f : Polynomial ℤ)
    (hdiv : ∀ n, (p ^ e : ℤ) ∣ f.coeff n) (y : ℤ) :
    (p ^ e : ℤ) * Polynomial.eval y (coefficientPowQuotient p e f) =
      Polynomial.eval y f := by
  rw [coefficientPowQuotient, Polynomial.eval_sum, Polynomial.eval_eq_sum,
    Polynomial.sum_def, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  rw [Polynomial.eval_monomial, ← mul_assoc, Int.mul_ediv_cancel' (hdiv n)]

lemma translatedMonomial_coeff (ξ : ℤ) (d i : ℕ) (hi : 0 < i) :
    (translatedMonomial ξ d).coeff i =
      (d.choose i : ℤ) * ξ ^ (d - i) := by
  rw [translatedMonomial, positiveTaylor_X_pow, Polynomial.coeff_sub,
    Polynomial.coeff_X_add_C_pow]
  simp only [Polynomial.coeff_C, if_neg hi.ne']
  ring

lemma translatedMonomial_eval (ξ y : ℤ) (d : ℕ) :
    Polynomial.eval y (translatedMonomial ξ d) =
      (ξ + y) ^ d - ξ ^ d := by
  simp [translatedMonomial, positiveTaylor_X_pow, add_comm]

lemma translatedMonomial_lowCoeffMatrix (ξ : ℤ) (k r : ℕ) (i j : Fin r) :
    (translatedMonomial ξ (k - r + j.1 + 1)).coeff (i.1 + 1) =
      ((k - r + j.1 + 1).choose (i.1 + 1) : ℤ) *
        ξ ^ (k - r + j.1 - i.1) := by
  rw [translatedMonomial_coeff ξ _ _ (by omega)]
  congr 2
  omega

def powerMatrix (p k r : ℕ) [Fact p.Prime] : Matrix (Fin r) (Fin r) (ZMod p) :=
  Matrix.vandermonde fun i => (k - i.1 : ℕ)

theorem det_powerMatrix (p k r : ℕ) [Fact p.Prime] :
    (powerMatrix p k r).det =
      ∏ i : Fin r, Finset.prod (Finset.Ioi i) fun j =>
        ((k - j.1 : ℕ) : ZMod p) - (k - i.1 : ℕ) := by
  simpa [powerMatrix] using
    (Matrix.det_vandermonde (R := ZMod p)
      (fun i : Fin r => ((k - i.1 : ℕ) : ZMod p)))

theorem det_powerMatrix_isUnit (p k r : ℕ) [Fact p.Prime]
    (hkp : k < p) (hrk : r ≤ k) :
    IsUnit (powerMatrix p k r).det := by
  unfold powerMatrix
  rw [isUnit_iff_ne_zero, Matrix.det_vandermonde_ne_zero_iff]
  intro i j hij
  have hmod : k - i.1 ≡ k - j.1 [MOD p] :=
    (ZMod.natCast_eq_natCast_iff (k - i.1) (k - j.1) p).mp hij
  have hleft : k - i.1 < p := by omega
  have hright : k - j.1 < p := by omega
  have hvalues : k - i.1 = k - j.1 := hmod.eq_of_lt_of_lt hleft hright
  apply Fin.ext
  omega

def fallingFactorialMatrix (p k r : ℕ) : Matrix (Fin r) (Fin r) (ZMod p) :=
  fun i j => ((k - r + j.1 + 1).descFactorial (i.1 + 1) : ℕ)

def fallingFactorialMatrixInt (k r : ℕ) : Matrix (Fin r) (Fin r) ℤ :=
  fun i j => ((k - r + j.1 + 1).descFactorial (i.1 + 1) : ℕ)

def translatedBinomialMatrix (q k r : ℕ) : Matrix (Fin r) (Fin r) (ZMod q) :=
  fun i j => ((k - r + j.1 + 1).choose (i.1 + 1) : ℕ)

def translatedFactorialDiagonal (q r : ℕ) : Matrix (Fin r) (Fin r) (ZMod q) :=
  Matrix.diagonal fun i => ((i.1 + 1).factorial : ℕ)

lemma fallingFactorialMatrix_eq_factorial_mul_binomial (q k r : ℕ) :
    fallingFactorialMatrix q k r =
      translatedFactorialDiagonal q r * translatedBinomialMatrix q k r := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · simp only [fallingFactorialMatrix, translatedFactorialDiagonal,
      translatedBinomialMatrix, Matrix.diagonal_apply_eq]
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    push_cast
    rfl
  · intro x hx hxi
    simp [translatedFactorialDiagonal, Matrix.diagonal, Ne.symm hxi]
  · simp

private def fallingFactorialPoints (R : Type*) [CommRing R] (k r : ℕ) : Fin r → R :=
  fun j => (k - r + j.1 + 1 : ℕ)

private def fallingFactorialPolynomials (R : Type*) [CommRing R]
    (r : ℕ) : Fin r → R[X] :=
  fun i => descPochhammer R i.1

private lemma fallingFactorialMatrix_eq (R : Type*) [CommRing R] (k r : ℕ) :
    (fun i j : Fin r =>
      ((k - r + j.1 + 1).descFactorial (i.1 + 1) : ℕ) : Matrix (Fin r) (Fin r) R) =
      (Matrix.of fun j i =>
        (fallingFactorialPolynomials R r i).eval
          (fallingFactorialPoints R k r j - 1)).transpose *
        Matrix.diagonal (fallingFactorialPoints R k r) := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · simp only [Matrix.transpose_apply, Matrix.of_apply, Matrix.diagonal_apply_eq]
    simp only [fallingFactorialPolynomials, fallingFactorialPoints]
    rw [show ((k - r + j.1 + 1 : ℕ) : R) - 1 =
        ((k - r + j.1 : ℕ) : R) by push_cast; ring]
    rw [descPochhammer_eval_eq_descFactorial]
    rw [show k - r + j.1 + 1 = (k - r + j.1) + 1 by omega]
    rw [Nat.succ_descFactorial_succ]
    push_cast
    ring
  · intro x _ hx
    simp [Matrix.diagonal, hx]
  · simp

private lemma fallingFactorialPolynomials_degree
    (R : Type*) [CommRing R] [Nontrivial R] [NoZeroDivisors R]
    (r : ℕ) (i : Fin r) :
    (fallingFactorialPolynomials R r i).natDegree = i := by
  exact descPochhammer_natDegree R i.1

private lemma fallingFactorialPolynomials_monic
    (R : Type*) [CommRing R] [Nontrivial R] [NoZeroDivisors R]
    (r : ℕ) (i : Fin r) :
    (fallingFactorialPolynomials R r i).Monic := by
  exact monic_descPochhammer R i.1

theorem det_fallingFactorialMatrix_integer (k r : ℕ) :
    (fallingFactorialMatrixInt k r).det =
      (∏ j : Fin r, ((k - r + j.1 + 1 : ℕ) : ℤ)) *
        ∏ i : Fin r, ∏ j ∈ Finset.Ioi i,
          (((k - r + j.1 + 1 : ℕ) : ℤ) -
            ((k - r + i.1 + 1 : ℕ) : ℤ)) := by
  unfold fallingFactorialMatrixInt
  rw [fallingFactorialMatrix_eq,
    Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal]
  rw [← Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde
    (fun j => fallingFactorialPoints ℤ k r j - 1)
    (fallingFactorialPolynomials ℤ r)
    (fallingFactorialPolynomials_degree ℤ r)
    (fallingFactorialPolynomials_monic ℤ r)]
  rw [Matrix.det_vandermonde_sub, Matrix.det_vandermonde]
  simp only [fallingFactorialPoints]
  ring

theorem det_fallingFactorialMatrix (p k r : ℕ) [Fact p.Prime] :
    (fallingFactorialMatrix p k r).det =
      (∏ j : Fin r, ((k - r + j.1 + 1 : ℕ) : ZMod p)) *
        ∏ i : Fin r, ∏ j ∈ Finset.Ioi i,
          (((k - r + j.1 + 1 : ℕ) : ZMod p) -
            ((k - r + i.1 + 1 : ℕ) : ZMod p)) := by
  unfold fallingFactorialMatrix
  rw [fallingFactorialMatrix_eq,
    Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal]
  rw [← Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde
    (fun j => fallingFactorialPoints (ZMod p) k r j - 1)
    (fallingFactorialPolynomials (ZMod p) r)
    (fallingFactorialPolynomials_degree (ZMod p) r)
    (fallingFactorialPolynomials_monic (ZMod p) r)]
  rw [Matrix.det_vandermonde_sub, Matrix.det_vandermonde]
  simp only [fallingFactorialPoints]
  ring

theorem det_fallingFactorialMatrix_isUnit (p k r : ℕ) [Fact p.Prime]
    (hr : 1 ≤ r) (hrk : r ≤ k - 1) (hkp : k < p) :
    IsUnit (fallingFactorialMatrix p k r).det := by
  rw [isUnit_iff_ne_zero, det_fallingFactorialMatrix]
  apply mul_ne_zero
  · apply Finset.prod_ne_zero_iff.mpr
    intro j _
    simp only [ne_eq, ZMod.natCast_eq_zero_iff]
    apply Nat.not_dvd_of_pos_of_lt
    · omega
    · omega
  · rw [← Matrix.det_vandermonde]
    apply Matrix.det_vandermonde_ne_zero_iff.mpr
    intro i j hij
    have hmod : k - r + i.1 + 1 ≡ k - r + j.1 + 1 [MOD p] :=
      (ZMod.natCast_eq_natCast_iff _ _ p).mp hij
    have heq : k - r + i.1 + 1 = k - r + j.1 + 1 :=
      hmod.eq_of_lt_of_lt (by omega) (by omega)
    apply Fin.ext
    omega

theorem det_translatedBinomialMatrix_isUnit (p k r : ℕ) [Fact p.Prime]
    (hr : 1 ≤ r) (hrk : r ≤ k - 1) (hkp : k < p) :
    IsUnit (translatedBinomialMatrix p k r).det := by
  have hdiag : IsUnit (translatedFactorialDiagonal p r).det := by
    rw [translatedFactorialDiagonal, Matrix.det_diagonal]
    apply Finset.prod_induction (fun i : Fin r => (((i.1 + 1).factorial : ℕ) : ZMod p))
      IsUnit (fun _ _ => IsUnit.mul) isUnit_one
    intro i hi
    rw [isUnit_iff_ne_zero]
    simp only [ne_eq, ZMod.natCast_eq_zero_iff]
    rw [(Fact.out : p.Prime).dvd_factorial]
    omega
  have hproduct : IsUnit
      ((translatedFactorialDiagonal p r * translatedBinomialMatrix p k r).det) := by
    rw [← fallingFactorialMatrix_eq_factorial_mul_binomial]
    exact det_fallingFactorialMatrix_isUnit p k r hr hrk hkp
  rw [Matrix.det_mul] at hproduct
  exact (IsUnit.mul_iff.mp hproduct).2

lemma zmod_primePower_isUnit_of_cast_isUnit
    (p L : ℕ) [Fact p.Prime] (hL : 0 < L) (x : ZMod (p ^ L))
    (hx : IsUnit (x.cast : ZMod p)) : IsUnit x := by
  have hpval : ¬ p ∣ x.val := by
    intro hp
    have hcastzero : (x.cast : ZMod p) = 0 := by
      calc
        x.cast = ((x.val : ZMod (p ^ L)).cast : ZMod p) := by
          congr 1
          exact_mod_cast (ZMod.natCast_zmod_val x).symm
        _ = (x.val : ZMod p) := ZMod.cast_natCast
          (by simpa using (pow_dvd_pow p hL : p ^ 1 ∣ p ^ L)) x.val
        _ = 0 := (ZMod.natCast_eq_zero_iff x.val p).2 hp
    rw [hcastzero] at hx
    exact not_isUnit_zero hx
  have hunit : IsUnit (x.val : ZMod (p ^ L)) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow (Fact.out : p.Prime) hL).2 hpval
  simpa only [ZMod.natCast_zmod_val] using hunit

lemma det_translatedBinomialMatrix_primePower_isUnit
    (p L k r : ℕ) [Fact p.Prime]
    (hL : 0 < L) (hr : 1 ≤ r) (hrk : r ≤ k - 1) (hkp : k < p) :
    IsUnit (translatedBinomialMatrix (p ^ L) k r).det := by
  let cast : ZMod (p ^ L) →+* ZMod p :=
    ZMod.castHom (by simpa using (pow_dvd_pow p hL : p ^ 1 ∣ p ^ L)) (ZMod p)
  apply zmod_primePower_isUnit_of_cast_isUnit p L hL
  have hmatrix : cast.mapMatrix (translatedBinomialMatrix (p ^ L) k r) =
      translatedBinomialMatrix p k r := by
    ext i j
    simp [cast, translatedBinomialMatrix]
  rw [show ((translatedBinomialMatrix (p ^ L) k r).det.cast : ZMod p) =
      cast (translatedBinomialMatrix (p ^ L) k r).det by rfl]
  rw [RingHom.map_det, hmatrix]
  exact det_translatedBinomialMatrix_isUnit p k r hr hrk hkp

def translatedBinomialRowInverse (p L k r : ℕ) [Fact p.Prime] :
    Matrix (Fin r) (Fin r) ℤ := by
  letI : NeZero (p ^ L) := ⟨pow_ne_zero L (Fact.out : p.Prime).ne_zero⟩
  exact liftZModMatrix (p ^ L)
    (translatedBinomialMatrix (p ^ L) k r).transpose⁻¹

lemma translatedBinomialRowInverse_mul
    (p L k r : ℕ) [Fact p.Prime]
    (hL : 0 < L) (hr : 1 ≤ r) (hrk : r ≤ k - 1) (hkp : k < p) :
    (translatedBinomialRowInverse p L k r).map
        (Int.castRingHom (ZMod (p ^ L))) *
      (translatedBinomialMatrix (p ^ L) k r).transpose = 1 := by
  letI : NeZero (p ^ L) := ⟨pow_ne_zero L (Fact.out : p.Prime).ne_zero⟩
  rw [show (translatedBinomialRowInverse p L k r).map
      (Int.castRingHom (ZMod (p ^ L))) =
        (translatedBinomialMatrix (p ^ L) k r).transpose⁻¹ by
    exact liftZModMatrix_cast (p ^ L)
      (translatedBinomialMatrix (p ^ L) k r).transpose⁻¹]
  exact Matrix.nonsing_inv_mul _ (by
    rw [Matrix.det_transpose]
    exact det_translatedBinomialMatrix_primePower_isUnit
      p L k r hL hr hrk hkp)

abbrev nestedRefinementFiber (p a b R : ℕ) [Fact p.Prime] (hab : a ≤ b)
    (ξ : ZMod (p ^ a)) :=
  Fin R → refinementFiber p a b hab ξ

theorem nestedRefinementFiber_card (p a b R : ℕ) [Fact p.Prime]
    (hab : a ≤ b) (ξ : ZMod (p ^ a)) :
    Fintype.card (nestedRefinementFiber p a b R hab ξ) =
      (p ^ (b - a)) ^ R := by
  simp [nestedRefinementFiber, refinementFiber_card]

theorem nonsingular_fiber_card_le (p a b k r ν : ℕ) [Fact p.Prime]
    (hab : a ≤ b) (ξ : ZMod (p ^ a))
    (hr : 1 ≤ r) (hrk : r ≤ k - 1) (hν : 0 < ν)
    (hgap : b - a ≤ 1 + k * ν / r) :
    Fintype.card (nestedRefinementFiber p a b (triangular r) hab ξ) ≤
      p ^ (k ^ 2 * ν) := by
  let q := k * ν / r
  have hrk' : r + 1 ≤ k := by omega
  have hrknu : r ≤ k * ν := by nlinarith
  have hqr : q * r ≤ k * ν := by
    dsimp [q]
    exact Nat.div_mul_le_self _ _
  have htriangular : 2 * triangular r ≤ r * (r + 1) := by
    unfold triangular
    omega
  have h₁ : 2 * ((b - a) * triangular r) ≤ (b - a) * (r * (r + 1)) := by
    nlinarith
  have h₂ : (b - a) * (r * (r + 1)) ≤ (1 + q) * (r * (r + 1)) :=
    Nat.mul_le_mul_right _ hgap
  have hqsum : (1 + q) * r ≤ 2 * (k * ν) := by
    calc
      (1 + q) * r = r + q * r := by ring
      _ ≤ k * ν + k * ν := Nat.add_le_add hrknu hqr
      _ = 2 * (k * ν) := by ring
  have h₃ : (1 + q) * (r * (r + 1)) ≤ 2 * (k * ν) * k := by
    calc
      (1 + q) * (r * (r + 1)) = ((1 + q) * r) * (r + 1) := by ring
      _ ≤ (2 * (k * ν)) * k := Nat.mul_le_mul hqsum hrk'
  have hexponent : (b - a) * triangular r ≤ k ^ 2 * ν := by
    have : 2 * ((b - a) * triangular r) ≤ 2 * (k ^ 2 * ν) := by
      calc
        2 * ((b - a) * triangular r) ≤ (b - a) * (r * (r + 1)) := h₁
        _ ≤ (1 + q) * (r * (r + 1)) := h₂
        _ ≤ 2 * (k * ν) * k := h₃
        _ = 2 * (k ^ 2 * ν) := by ring
    omega
  rw [nestedRefinementFiber_card, ← pow_mul]
  exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos hexponent

theorem nonsingular_short_refinementFiber_card_le
    (p a b k r ν : ℕ) [Fact p.Prime]
    (hab : a ≤ Nat.ceil (((((k - r + 1) * b : ℕ) : ℝ)) / r))
    (ξ : ZMod (p ^ a))
    (hr : 1 ≤ r) (hrk : r ≤ k - 1) (hν : 0 < ν)
    (hgap : Nat.ceil (((((k - r + 1) * b : ℕ) : ℝ)) / r) - a ≤
      1 + k * ν / r) :
    Fintype.card (nestedRefinementFiber p a
      (Nat.ceil (((((k - r + 1) * b : ℕ) : ℝ)) / r))
      (triangular r) hab ξ) ≤ p ^ (k ^ 2 * ν) := by
  exact nonsingular_fiber_card_le p a
    (Nat.ceil (((((k - r + 1) * b : ℕ) : ℝ)) / r)) k r ν
    hab ξ hr hrk hν hgap

def nestedScale (k r b : ℕ) : ℕ :=
  Nat.ceil (((((k - r + 1) * b : ℕ) : ℝ)) / r)

def nestedReducedDepth (k r a b γ : ℕ) : ℕ :=
  ((k - r + 1) * b - r * a) - (k - r) * γ

def CriticalConcentrationFor (p d : ℕ) [Fact p.Prime] : Prop :=
  ∀ ε τ : ℝ, 0 < ε → 0 < τ →
    ∃ C : ℝ, ∃ B₀ : ℕ, 0 ≤ C ∧
      ∀ (B c : ℕ) (γ : Coeff) (φ : Fin d → Polynomial ℤ),
        B₀ ≤ B → Nat.ceil (τ * B) ≤ c →
        BaseAdmissible p c d γ φ →
        U p B (Submission.VMVT.criticalIndex d) d γ φ ≤
          C * (p : ℝ) ^ (B * ε) *
            Ures p B (Nat.ceil (B / (d : ℝ)))
              (Submission.VMVT.criticalIndex d) d γ φ

def splitTupleCongruent (p B s t k : ℕ) [Fact p.Prime]
    (φ : Fin k → Polynomial ℤ)
    (x y : Fin s → ℤ) (v w : Fin t → ℤ) : Prop :=
  ∀ j, (∑ i, polyEvalMod (p ^ B) (φ j) (x i)) +
      ∑ i, polyEvalMod (p ^ B) (φ j) (v i) =
    (∑ i, polyEvalMod (p ^ B) (φ j) (y i)) +
      ∑ i, polyEvalMod (p ^ B) (φ j) (w i)

lemma splitTupleCongruent_iff_append
    (p B s t k : ℕ) [Fact p.Prime] (φ : Fin k → Polynomial ℤ)
    (x y : Fin s → ℤ) (v w : Fin t → ℤ) :
    splitTupleCongruent p B s t k φ x y v w ↔
      tupleCongruent p B (s + t) k φ (Fin.append x v) (Fin.append y w) := by
  constructor <;> intro h j
  · rw [Fin.sum_univ_add, Fin.sum_univ_add]
    simpa using h j
  · simpa [Fin.sum_univ_add] using h j

lemma tupleCongruent_positiveTaylor_add
    (p B s k : ℕ) [Fact p.Prime]
    (ξ : ℤ) (φ : Fin k → Polynomial ℤ) (x y : Fin s → ℤ)
    (hcongr : tupleCongruent p B s k φ
      (fun i => x i + ξ) (fun i => y i + ξ)) :
    tupleCongruent p B s k (positiveTaylorSystem ξ φ) x y := by
  intro j
  simp_rw [positiveTaylorSystem, polyEvalMod_positiveTaylor]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hcongr j]

lemma splitTupleCongruent_twiceNormalized_add
    (p B c L s t k N : ℕ) [Fact p.Prime]
    (φ : Fin k → Polynomial ℤ) (ξ : ℤ)
    (x y : Fin s → ℤ) (v w : Fin t → ℤ)
    (hcongr : splitTupleCongruent p B s t k φ
      (fun i => x i + ξ) (fun i => y i + ξ)
      (fun i => v i + ξ) (fun i => w i + ξ)) :
    splitTupleCongruent p B s t k (twiceNormalizedSystem p c L k N φ ξ)
      x y v w := by
  rw [splitTupleCongruent_iff_append] at hcongr ⊢
  apply tupleCongruent_firstNormalized
  apply tupleCongruent_undoTaylorSystem
  apply tupleCongruent_positiveTaylor_add
  apply tupleCongruent_firstNormalized
  have hx : Fin.append (fun i => x i + ξ) (fun i => v i + ξ) =
      fun i => Fin.append x v i + ξ := by
    funext i
    exact Fin.addCases (fun i => by simp) (fun i => by simp) i
  have hy : Fin.append (fun i => y i + ξ) (fun i => w i + ξ) =
      fun i => Fin.append y w i + ξ := by
    funext i
    exact Fin.addCases (fun i => by simp) (fun i => by simp) i
  rwa [hx, hy] at hcongr

lemma positiveTaylor_coeff_of_pos (q : ℤ) (f : Polynomial ℤ)
    (i : ℕ) (hi : 0 < i) :
    (positiveTaylor q f).coeff i =
      ∑ n ∈ f.support, (n.choose i : ℤ) * f.coeff n * q ^ (n - i) := by
  rw [positiveTaylor, Polynomial.coeff_sub, Polynomial.coeff_C]
  rw [if_neg hi.ne']
  rw [Polynomial.taylor_coeff, Polynomial.hasseDeriv_apply,
    Polynomial.eval_sum, Polynomial.sum_def, sub_zero]
  apply Finset.sum_congr rfl
  intro n hn
  rw [Polynomial.eval_monomial]

lemma weighted_positiveTaylor_coeff_dvd
    (p c L γval k r j i d : ℕ) [Fact p.Prime]
    (hj : j < r) (_hi : i < r) (hrk : r ≤ k - 1)
    (hd : d = k - r + j + 1) (hbaseL : γval * (k - 1 - i) ≤ L)
    (ω q : ℤ) (hq : q = ω * (p ^ γval : ℕ))
    (f : Polynomial ℤ)
    (hlow : ∀ n, 0 < n → n ≤ k →
      (p ^ L : ℤ) ∣ f.coeff n - if n = d then 1 else 0)
    (hhigh : ∀ n, k < n → (p ^ c : ℤ) ∣ f.coeff n) :
    (p ^ (γval * (k - 1 - i)) : ℤ) ∣
      (p ^ (γval * (r - 1 - j)) : ℤ) *
        (positiveTaylor q f).coeff (i + 1) := by
  rw [positiveTaylor_coeff_of_pos q f (i + 1) (by omega),
    Finset.mul_sum]
  apply Finset.dvd_sum
  intro n hn
  by_cases hni : n < i + 1
  · rw [Nat.choose_eq_zero_of_lt hni]
    simp
  have hin : i + 1 ≤ n := by omega
  by_cases hnk : n ≤ k
  · by_cases hnd : n = d
    · subst n
      have hid : i + 1 ≤ d := hin
      have hindex : k - 1 - i = (r - 1 - j) + (d - (i + 1)) := by
        omega
      have hexp :
          γval * (k - 1 - i) =
            γval * (r - 1 - j) + γval * (d - (i + 1)) := by
        rw [hindex, Nat.mul_add]
      have hpow : (p ^ (γval * (k - 1 - i)) : ℤ) ∣
          (p ^ (γval * (r - 1 - j)) : ℤ) * q ^ (d - (i + 1)) := by
        rw [hq, mul_pow]
        push_cast
        rw [← pow_mul]
        rw [hexp, pow_add]
        ring_nf
        exact dvd_mul_right _ _
      have hmul := dvd_mul_of_dvd_left hpow
        ((d.choose (i + 1) : ℤ) * f.coeff d)
      simpa [mul_assoc, mul_comm, mul_left_comm] using hmul
    · have hnpos : 0 < n := by omega
      have hcoeff := hlow n hnpos hnk
      rw [if_neg hnd] at hcoeff
      have hpowL : (p ^ (γval * (k - 1 - i)) : ℤ) ∣ (p ^ L : ℤ) := by
        exact_mod_cast pow_dvd_pow p hbaseL
      have hcoeff' : (p ^ (γval * (k - 1 - i)) : ℤ) ∣ f.coeff n := by
        simpa using dvd_trans hpowL hcoeff
      have hmul := dvd_mul_of_dvd_right hcoeff'
        ((p ^ (γval * (r - 1 - j)) : ℤ) *
          (n.choose (i + 1) : ℤ) * q ^ (n - (i + 1)))
      simpa [mul_assoc, mul_comm, mul_left_comm] using hmul
  · have hkn : k < n := by omega
    have hcoeff := hhigh n hkn
    have hindex : k - 1 - i ≤ (r - 1 - j) + (n - (i + 1)) := by
      omega
    have hexp : γval * (k - 1 - i) ≤
        γval * (r - 1 - j) + γval * (n - (i + 1)) := by
      simpa [Nat.mul_add] using Nat.mul_le_mul_left γval hindex
    have hpow : (p ^ (γval * (k - 1 - i)) : ℤ) ∣
        (p ^ (γval * (r - 1 - j)) : ℤ) * q ^ (n - (i + 1)) := by
      rw [hq, mul_pow]
      push_cast
      rw [← pow_mul]
      have hp : (p ^ (γval * (k - 1 - i)) : ℤ) ∣
          (p ^ (γval * (r - 1 - j) + γval * (n - (i + 1))) : ℤ) := by
        exact_mod_cast pow_dvd_pow p hexp
      have hmul := dvd_mul_of_dvd_left hp (ω ^ (n - (i + 1)))
      simpa [pow_add, mul_assoc, mul_left_comm, mul_comm] using hmul
    have hmul := dvd_mul_of_dvd_left hpow
      ((n.choose (i + 1) : ℤ) * f.coeff n)
    simpa [mul_assoc, mul_comm, mul_left_comm] using hmul

lemma weighted_positiveTaylor_error_dvd
    (p c L γval k r j i : ℕ) [Fact p.Prime]
    (hj : j < r) (_hi : i < r) (_hrk : r ≤ k - 1)
    (hc : 0 < c) (hbaseL : γval * (k - 1 - i) + 1 ≤ L)
    (ω q : ℤ) (hq : q = ω * (p ^ γval : ℕ))
    (f : Polynomial ℤ)
    (hlow : ∀ n, n ≤ k → (p ^ L : ℤ) ∣ f.coeff n)
    (hhigh : ∀ n, k < n → (p ^ c : ℤ) ∣ f.coeff n) :
    (p ^ (γval * (k - 1 - i) + 1) : ℤ) ∣
      (p ^ (γval * (r - 1 - j)) : ℤ) *
        (positiveTaylor q f).coeff (i + 1) := by
  rw [positiveTaylor_coeff_of_pos q f (i + 1) (by omega),
    Finset.mul_sum]
  apply Finset.dvd_sum
  intro n hn
  by_cases hni : n < i + 1
  · rw [Nat.choose_eq_zero_of_lt hni]
    simp
  have hin : i + 1 ≤ n := by omega
  by_cases hnk : n ≤ k
  · have hpowL : (p ^ (γval * (k - 1 - i) + 1) : ℤ) ∣ (p ^ L : ℤ) := by
      exact_mod_cast pow_dvd_pow p hbaseL
    have hcoeff := dvd_trans hpowL (hlow n hnk)
    have hmul := dvd_mul_of_dvd_right hcoeff
      ((p ^ (γval * (r - 1 - j)) : ℤ) *
        (n.choose (i + 1) : ℤ) * q ^ (n - (i + 1)))
    simpa [mul_assoc, mul_comm, mul_left_comm] using hmul
  · have hkn : k < n := by omega
    have hindex : k - 1 - i ≤ (r - 1 - j) + (n - (i + 1)) := by
      omega
    have hscale : γval * (k - 1 - i) ≤
        γval * (r - 1 - j) + γval * (n - (i + 1)) := by
      simpa [Nat.mul_add] using Nat.mul_le_mul_left γval hindex
    have hexp : γval * (k - 1 - i) + 1 ≤
        γval * (r - 1 - j) + γval * (n - (i + 1)) + c := by
      omega
    have hpow : (p ^ (γval * (k - 1 - i) + 1) : ℤ) ∣
        (p ^ (γval * (r - 1 - j)) : ℤ) *
          q ^ (n - (i + 1)) * f.coeff n := by
      rw [hq, mul_pow]
      push_cast
      rw [← pow_mul]
      have hp : (p ^ (γval * (k - 1 - i) + 1) : ℤ) ∣
          (p ^ (γval * (r - 1 - j) + γval * (n - (i + 1)) + c) : ℤ) := by
        exact_mod_cast pow_dvd_pow p hexp
      rcases hhigh n hkn with ⟨z, hz⟩
      rcases hp with ⟨t, ht⟩
      refine ⟨t * ω ^ (n - (i + 1)) * z, ?_⟩
      rw [hz]
      calc
        (p ^ (γval * (r - 1 - j)) : ℤ) *
            (ω ^ (n - (i + 1)) * (p : ℤ) ^ (γval * (n - (i + 1)))) *
              ((p : ℤ) ^ c * z) =
          (p : ℤ) ^ (γval * (r - 1 - j) +
              γval * (n - (i + 1)) + c) *
            (ω ^ (n - (i + 1)) * z) := by rw [pow_add, pow_add]; ring
        _ = (p : ℤ) ^ (γval * (k - 1 - i) + 1) *
            (t * ω ^ (n - (i + 1)) * z) := by rw [ht]; ring
    have hmul := dvd_mul_of_dvd_right hpow (n.choose (i + 1) : ℤ)
    simpa [mul_assoc, mul_comm, mul_left_comm] using hmul

lemma positiveTaylor_sub (q : ℤ) (f g : Polynomial ℤ) :
    positiveTaylor q (f - g) = positiveTaylor q f - positiveTaylor q g := by
  simp [positiveTaylor]
  ring

lemma weighted_positiveTaylor_coeff_mod
    (p c L γval k r j i d : ℕ) [Fact p.Prime]
    (hj : j < r) (hi : i < r) (hrk : r ≤ k - 1)
    (hd : d = k - r + j + 1) (hc : 0 < c)
    (hbaseL : γval * (k - 1 - i) + 1 ≤ L)
    (ω q : ℤ) (hq : q = ω * (p ^ γval : ℕ))
    (f : Polynomial ℤ)
    (hlow : ∀ n, 0 < n → n ≤ k →
      (p ^ L : ℤ) ∣ f.coeff n - if n = d then 1 else 0)
    (hzero : f.coeff 0 = 0)
    (hhigh : ∀ n, k < n → (p ^ c : ℤ) ∣ f.coeff n) :
    (p ^ (γval * (k - 1 - i) + 1) : ℤ) ∣
      (p ^ (γval * (r - 1 - j)) : ℤ) *
          (positiveTaylor q f).coeff (i + 1) -
        (p ^ (γval * (k - 1 - i)) : ℤ) *
          ((d.choose (i + 1) : ℤ) * ω ^ (d - (i + 1))) := by
  let error := f - Polynomial.X ^ d
  have hlowError : ∀ n, n ≤ k → (p ^ L : ℤ) ∣ error.coeff n := by
    intro n hnk
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [show error = f - Polynomial.X ^ d by rfl,
        Polynomial.coeff_sub, Polynomial.coeff_X_pow, hzero, if_neg (by omega)]
      simp
    · simpa [error, Polynomial.coeff_sub, Polynomial.coeff_X_pow] using
        hlow n hn hnk
  have hhighError : ∀ n, k < n → (p ^ c : ℤ) ∣ error.coeff n := by
    intro n hkn
    have hnd : n ≠ d := by omega
    simpa [error, Polynomial.coeff_sub, Polynomial.coeff_X_pow, hnd] using
      hhigh n hkn
  have herr := weighted_positiveTaylor_error_dvd p c L γval k r j i
    hj hi hrk hc hbaseL ω q hq error hlowError hhighError
  have hmono :
      (p ^ (γval * (r - 1 - j)) : ℤ) *
          (positiveTaylor q (Polynomial.X ^ d)).coeff (i + 1) =
        (p ^ (γval * (k - 1 - i)) : ℤ) *
          ((d.choose (i + 1) : ℤ) * ω ^ (d - (i + 1))) := by
    by_cases hid : d < i + 1
    · rw [show (positiveTaylor q (Polynomial.X ^ d)).coeff (i + 1) = 0 by
          rw [show positiveTaylor q (Polynomial.X ^ d) = translatedMonomial q d by rfl]
          rw [translatedMonomial_coeff q d (i + 1) (by omega),
            Nat.choose_eq_zero_of_lt hid]
          simp]
      rw [Nat.choose_eq_zero_of_lt hid]
      simp
    · have hid' : i + 1 ≤ d := by omega
      rw [show positiveTaylor q (Polynomial.X ^ d) = translatedMonomial q d by rfl]
      rw [translatedMonomial_coeff q d (i + 1) (by omega), hq, mul_pow]
      push_cast
      rw [← pow_mul]
      have hindex : k - 1 - i = (r - 1 - j) + (d - (i + 1)) := by
        omega
      rw [hindex, Nat.mul_add, pow_add]
      ring
  rw [← hmono]
  have herrorEq : positiveTaylor q error =
      positiveTaylor q f - positiveTaylor q (Polynomial.X ^ d) := by
    exact positiveTaylor_sub q f (Polynomial.X ^ d)
  rw [herrorEq, Polynomial.coeff_sub] at herr
  simpa [mul_sub] using herr

lemma qWeighted_positiveTaylor_coeff_dvd
    (p c L γval k r j i d : ℕ) [Fact p.Prime]
    (hj : j < r) (hi : i < r) (hrk : r ≤ k - 1)
    (hd : d = k - r + j + 1) (hbaseL : γval * (k - 1 - i) ≤ L)
    (ω q : ℤ) (hq : q = ω * (p ^ γval : ℕ))
    (f : Polynomial ℤ)
    (hlow : ∀ n, 0 < n → n ≤ k →
      (p ^ L : ℤ) ∣ f.coeff n - if n = d then 1 else 0)
    (hhigh : ∀ n, k < n → (p ^ c : ℤ) ∣ f.coeff n) :
    (p ^ (γval * (k - 1 - i)) : ℤ) ∣
      q ^ (r - 1 - j) * (positiveTaylor q f).coeff (i + 1) := by
  have h := weighted_positiveTaylor_coeff_dvd p c L γval k r j i d
    hj hi hrk hd hbaseL ω q hq f hlow hhigh
  have hqpow : q ^ (r - 1 - j) =
      ω ^ (r - 1 - j) * (p : ℤ) ^ (γval * (r - 1 - j)) := by
    rw [hq, mul_pow]
    push_cast
    rw [← pow_mul]
  rw [hqpow]
  have hmul := dvd_mul_of_dvd_right h (ω ^ (r - 1 - j))
  simpa [mul_assoc, mul_comm, mul_left_comm] using hmul

lemma qWeighted_positiveTaylor_coeff_mod
    (p c L γval k r j i d : ℕ) [Fact p.Prime]
    (hj : j < r) (hi : i < r) (hrk : r ≤ k - 1)
    (hd : d = k - r + j + 1) (hc : 0 < c)
    (hbaseL : γval * (k - 1 - i) + 1 ≤ L)
    (ω q : ℤ) (hq : q = ω * (p ^ γval : ℕ))
    (f : Polynomial ℤ)
    (hlow : ∀ n, 0 < n → n ≤ k →
      (p ^ L : ℤ) ∣ f.coeff n - if n = d then 1 else 0)
    (hzero : f.coeff 0 = 0)
    (hhigh : ∀ n, k < n → (p ^ c : ℤ) ∣ f.coeff n) :
    (p ^ (γval * (k - 1 - i) + 1) : ℤ) ∣
      q ^ (r - 1 - j) * (positiveTaylor q f).coeff (i + 1) -
        (p ^ (γval * (k - 1 - i)) : ℤ) *
          ((d.choose (i + 1) : ℤ) * ω ^ (k - 1 - i)) := by
  have h := weighted_positiveTaylor_coeff_mod p c L γval k r j i d
    hj hi hrk hd hc hbaseL ω q hq f hlow hzero hhigh
  have hmul := dvd_mul_of_dvd_right h (ω ^ (r - 1 - j))
  have hqpow : q ^ (r - 1 - j) =
      ω ^ (r - 1 - j) * (p : ℤ) ^ (γval * (r - 1 - j)) := by
    rw [hq, mul_pow]
    push_cast
    rw [← pow_mul]
  rw [hqpow]
  by_cases hid : d < i + 1
  · rw [Nat.choose_eq_zero_of_lt hid] at hmul ⊢
    simpa [mul_assoc, mul_comm, mul_left_comm] using hmul
  · have hid' : i + 1 ≤ d := by omega
    have hindex : k - 1 - i = (r - 1 - j) + (d - (i + 1)) := by
      omega
    have homega : ω ^ (k - 1 - i) =
        ω ^ (r - 1 - j) * ω ^ (d - (i + 1)) := by
      rw [hindex, pow_add]
    rw [homega]
    simpa [mul_assoc, mul_comm, mul_left_comm, mul_sub] using hmul


lemma powQuotient_cast_eq
    (p e : ℕ) [Fact p.Prime] (A T : ℤ)
    (hdiv : (p ^ e : ℤ) ∣ A)
    (hmod : (p ^ (e + 1) : ℤ) ∣ A - (p ^ e : ℤ) * T) :
    (((A / (p ^ e : ℤ) : ℤ)) : ZMod p) = (T : ZMod p) := by
  rcases hdiv with ⟨u, rfl⟩
  have hcancel : (p : ℤ) ∣ u - T := by
    have hfactor : (p ^ (e + 1) : ℤ) ∣ (p ^ e : ℤ) * (u - T) := by
      convert hmod using 1
      all_goals ring
    have := int_pow_sub_dvd_of_pow_mul_dvd p (e + 1) e
      (Fact.out : p.Prime).pos hfactor
    simpa using this
  rw [Int.mul_ediv_cancel_left _ (by
    exact pow_ne_zero e (by exact_mod_cast (Fact.out : p.Prime).ne_zero))]
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
  simpa [neg_sub] using hcancel.neg_right

def extractionHighIndex (k r : ℕ) (hrk : r ≤ k) (j : Fin r) : Fin k :=
  ⟨k - r + j.1, by omega⟩

def translatedCoefficientMatrix
    (p γval k r : ℕ) [Fact p.Prime] (hrk : r ≤ k - 1)
    (ω : ℤ) (Φ : Fin k → Polynomial ℤ) : Matrix (Fin r) (Fin r) ℤ :=
  let q := ω * (p ^ γval : ℕ)
  fun i j =>
    (q ^ (r - 1 - j.1) *
      (positiveTaylor q (Φ (extractionHighIndex k r (by omega) j))).coeff (i.1 + 1)) /
        (p ^ (γval * (k - 1 - i.1)) : ℤ)

def translatedUnitDiagonal (p k r : ℕ) (ω : ℤ) :
    Matrix (Fin r) (Fin r) (ZMod p) :=
  Matrix.diagonal fun i => (ω : ZMod p) ^ (k - 1 - i.1)

lemma translatedCoefficientMatrix_mod_prime
    (p c L γval k r : ℕ) [Fact p.Prime]
    (hr : 1 ≤ r) (hrk : r ≤ k - 1) (hc : 0 < c)
    (hprecision : γval * k + 1 ≤ L)
    (ω : ℤ) (Φ : Fin k → Polynomial ℤ)
    (hlow : ∀ (j i : Fin k), (p ^ L : ℤ) ∣
      (lowCoeffMatrix k Φ j i - if i = j then 1 else 0))
    (hzero : ∀ j, (Φ j).coeff 0 = 0)
    (hhigh : ∀ (j : Fin k) (n : ℕ), k < n →
      (p ^ c : ℤ) ∣ (Φ j).coeff n) :
    (translatedCoefficientMatrix p γval k r hrk ω Φ).map
        (Int.castRingHom (ZMod p)) =
      translatedUnitDiagonal p k r ω * translatedBinomialMatrix p k r := by
  ext i j
  let d := k - r + j.1 + 1
  let fullj := extractionHighIndex k r (by omega : r ≤ k) j
  let q : ℤ := ω * (p ^ γval : ℕ)
  have hlow' : ∀ n, 0 < n → n ≤ k →
      (p ^ L : ℤ) ∣ (Φ fullj).coeff n - if n = d then 1 else 0 := by
    intro n hn hnk
    let fulli : Fin k := ⟨n - 1, by omega⟩
    have hin : fulli.1 + 1 = n := by simp [fulli]; omega
    have hid : (fulli = fullj) ↔ n = d := by
      simp only [Fin.ext_iff, fulli, fullj, extractionHighIndex, d]
      omega
    simpa [lowCoeffMatrix, hin, hid] using hlow fullj fulli
  have hbase : γval * (k - 1 - i.1) + 1 ≤ L := by
    have : k - 1 - i.1 ≤ k := by omega
    exact le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left γval this) 1) hprecision
  have hdiv := qWeighted_positiveTaylor_coeff_dvd
    p c L γval k r j.1 i.1 d j.2 i.2 hrk rfl (by omega) ω q rfl
      (Φ fullj) hlow' (hhigh fullj)
  have hmod := qWeighted_positiveTaylor_coeff_mod
    p c L γval k r j.1 i.1 d j.2 i.2 hrk rfl hc hbase ω q rfl
      (Φ fullj) hlow' (hzero fullj) (hhigh fullj)
  have hcast := powQuotient_cast_eq p (γval * (k - 1 - i.1))
    (q ^ (r - 1 - j.1) *
      (positiveTaylor q (Φ fullj)).coeff (i.1 + 1))
    ((d.choose (i.1 + 1) : ℤ) * ω ^ (k - 1 - i.1)) hdiv hmod
  rw [Matrix.map_apply, translatedCoefficientMatrix]
  change (((q ^ (r - 1 - j.1) *
      (positiveTaylor q (Φ fullj)).coeff (i.1 + 1)) /
        (p ^ (γval * (k - 1 - i.1)) : ℤ) : ℤ) : ZMod p) = _
  rw [hcast]
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · simp [translatedUnitDiagonal, translatedBinomialMatrix, d]
    ring
  · intro x hx hxi
    simp [translatedUnitDiagonal, Matrix.diagonal, Ne.symm hxi]
  · simp

def translatedCoefficientRowInverse
    (p L γval k r : ℕ) [Fact p.Prime] (hrk : r ≤ k - 1)
    (ω : ℤ) (Φ : Fin k → Polynomial ℤ) : Matrix (Fin r) (Fin r) ℤ := by
  letI : NeZero (p ^ L) := ⟨pow_ne_zero L (Fact.out : p.Prime).ne_zero⟩
  exact liftZModMatrix (p ^ L)
    (((translatedCoefficientMatrix p γval k r hrk ω Φ).map
      (Int.castRingHom (ZMod (p ^ L)))).transpose⁻¹)

lemma integerMatrix_det_primePower_isUnit_of_modPrime
    (p L r : ℕ) [Fact p.Prime] (hL : 0 < L)
    (M : Matrix (Fin r) (Fin r) ℤ)
    (hM : IsUnit (M.map (Int.castRingHom (ZMod p))).det) :
    IsUnit (M.map (Int.castRingHom (ZMod (p ^ L)))).det := by
  let cast : ZMod (p ^ L) →+* ZMod p :=
    ZMod.castHom (by simpa using (pow_dvd_pow p hL : p ^ 1 ∣ p ^ L)) (ZMod p)
  apply zmod_primePower_isUnit_of_cast_isUnit p L hL
  rw [show ((M.map (Int.castRingHom (ZMod (p ^ L)))).det.cast : ZMod p) =
      cast (M.map (Int.castRingHom (ZMod (p ^ L)))).det by rfl]
  rw [RingHom.map_det]
  have hmatrix : cast.mapMatrix (M.map (Int.castRingHom (ZMod (p ^ L)))) =
      M.map (Int.castRingHom (ZMod p)) := by
    ext i j
    simp [cast]
  rw [hmatrix]
  exact hM

lemma translatedUnitDiagonal_det_isUnit
    (p k r : ℕ) [Fact p.Prime] (ω : ℤ) (hω : ¬ (p : ℤ) ∣ ω) :
    IsUnit (translatedUnitDiagonal p k r ω).det := by
  rw [translatedUnitDiagonal, Matrix.det_diagonal]
  apply Finset.prod_induction (fun i : Fin r => (ω : ZMod p) ^ (k - 1 - i.1))
    IsUnit (fun _ _ => IsUnit.mul) isUnit_one
  intro i hi
  apply IsUnit.pow
  rw [isUnit_iff_ne_zero]
  intro hzero
  apply hω
  have hz : ((0 : ℤ) : ZMod p) = (ω : ZMod p) := by simpa using hzero.symm
  have hdiv := (ZMod.intCast_eq_intCast_iff_dvd_sub 0 ω p).1 hz
  simpa using hdiv

lemma translatedCoefficientRowInverse_mul
    (p c L γval k r : ℕ) [Fact p.Prime]
    (hr : 1 ≤ r) (hrk : r ≤ k - 1) (hkp : k < p) (hc : 0 < c)
    (hprecision : γval * k + 1 ≤ L)
    (ω : ℤ) (hω : ¬ (p : ℤ) ∣ ω) (Φ : Fin k → Polynomial ℤ)
    (hlow : ∀ (j i : Fin k), (p ^ L : ℤ) ∣
      (lowCoeffMatrix k Φ j i - if i = j then 1 else 0))
    (hzero : ∀ j, (Φ j).coeff 0 = 0)
    (hhigh : ∀ (j : Fin k) (n : ℕ), k < n →
      (p ^ c : ℤ) ∣ (Φ j).coeff n) :
    (translatedCoefficientRowInverse p L γval k r hrk ω Φ).map
        (Int.castRingHom (ZMod (p ^ L))) *
      (translatedCoefficientMatrix p γval k r hrk ω Φ).transpose.map
        (Int.castRingHom (ZMod (p ^ L))) = 1 := by
  let M := (translatedCoefficientMatrix p γval k r hrk ω Φ).map
      (Int.castRingHom (ZMod (p ^ L)))
  have hL : 0 < L := by omega
  have hunitPrime : IsUnit
      ((translatedCoefficientMatrix p γval k r hrk ω Φ).map
        (Int.castRingHom (ZMod p))).det := by
    rw [translatedCoefficientMatrix_mod_prime p c L γval k r hr hrk hc
      hprecision ω Φ hlow hzero hhigh, Matrix.det_mul]
    exact IsUnit.mul (translatedUnitDiagonal_det_isUnit p k r ω hω)
      (det_translatedBinomialMatrix_isUnit p k r hr hrk hkp)
  have hunitM : IsUnit M.det :=
    integerMatrix_det_primePower_isUnit_of_modPrime p L r hL _ hunitPrime
  have hunitTranspose : IsUnit M.transpose.det := by
    rw [Matrix.det_transpose]
    exact hunitM
  letI : NeZero (p ^ L) := ⟨pow_ne_zero L (Fact.out : p.Prime).ne_zero⟩
  rw [show (translatedCoefficientRowInverse p L γval k r hrk ω Φ).map
      (Int.castRingHom (ZMod (p ^ L))) = M.transpose⁻¹ by
    exact liftZModMatrix_cast (p ^ L) M.transpose⁻¹]
  change M.transpose⁻¹ * M.transpose = 1
  exact Matrix.nonsing_inv_mul _ hunitTranspose

structure TranslatedSystemData
    (p B a b k r γval : ℕ) [Fact p.Prime]
    (φ : Fin k → Polynomial ℤ) (ξ η ω : ℤ) where
  difference_eq : ξ - η = ω * (p ^ γval : ℕ)
  unit_part : ¬ (p : ℤ) ∣ ω
  system : Fin r → Polynomial ℤ
  spaced : SpacedSystem p (a - (k - r) * γval) r system
  congruence_imp : ∀ (s : ℕ) (u z : Fin (triangular r) → ℤ)
      (v w : Fin s → ℤ),
    splitTupleCongruent p B (triangular r) s k φ
        (fun i => (p ^ a : ℤ) * u i + ξ)
        (fun i => (p ^ a : ℤ) * z i + ξ)
        (fun i => (p ^ b : ℤ) * v i + η)
        (fun i => (p ^ b : ℤ) * w i + η) →
      tupleCongruent p (nestedReducedDepth k r a b γval)
        (triangular r) r system u z

def translatedRawSystem
    (p c L a γval k r : ℕ) [Fact p.Prime] (hrk : r ≤ k - 1)
    (ω : ℤ) (φ : Fin k → Polynomial ℤ) (η : ℤ) : Fin r → Polynomial ℤ :=
  let q : ℤ := ω * (p ^ γval : ℕ)
  let Φ := twiceNormalizedSystem p c L k L φ η
  fun j => q ^ (r - 1 - j.1) •
    argumentScale (p ^ a : ℤ)
      (positiveTaylor q (Φ (extractionHighIndex k r (by omega) j)))

def translatedReducedRows
    (p c L a γval k r : ℕ) [Fact p.Prime] (hrk : r ≤ k - 1)
    (ω : ℤ) (φ : Fin k → Polynomial ℤ) (η : ℤ) : Fin r → Polynomial ℤ :=
  let Φ := twiceNormalizedSystem p c L k L φ η
  rowTransform (translatedCoefficientRowInverse p L γval k r hrk ω Φ)
    (translatedRawSystem p c L a γval k r hrk ω φ η)

def translatedRowExponent (a γval k : ℕ) (j : ℕ) : ℕ :=
  γval * (k - 1 - j) + a * (j + 1)

def translatedReducedSystem
    (p c L a γval k r : ℕ) [Fact p.Prime] (hrk : r ≤ k - 1)
    (ω : ℤ) (φ : Fin k → Polynomial ℤ) (η : ℤ) : Fin r → Polynomial ℤ :=
  fun j => coefficientPowQuotient p (translatedRowExponent a γval k j.1)
    (translatedReducedRows p c L a γval k r hrk ω φ η j)

lemma twiceNormalized_spaced
    (p c L k N : ℕ) [Fact p.Prime]
    (φ : Fin k → Polynomial ℤ) (η : ℤ) (hφ : SpacedSystem p c k φ)
    (hcL : c ≤ L) (hLN : L ≤ c * N) :
    SpacedSystem p c k (twiceNormalizedSystem p c L k N φ η) :=
  firstNormalized_spaced p c L k N _
    (translatedPreparedSystem_spaced p c L k N φ η hφ hcL hLN) hcL hLN

lemma translatedRawSystem_lowCoeffMatrix
    (p c L a γval k r : ℕ) [Fact p.Prime]
    (_hr : 1 ≤ r) (hrk : r ≤ k - 1) (hc : 0 < c) (hcL : c ≤ L)
    (hprecision : γval * k + 1 ≤ L)
    (φ : Fin k → Polynomial ℤ) (hφ : SpacedSystem p c k φ)
    (ω : ℤ) (η : ℤ) :
    lowCoeffMatrix r (translatedRawSystem p c L a γval k r hrk ω φ η) =
      (translatedCoefficientMatrix p γval k r hrk ω
        (twiceNormalizedSystem p c L k L φ η)).transpose *
        Matrix.diagonal (fun i : Fin r =>
          (p ^ translatedRowExponent a γval k i.1 : ℤ)) := by
  let Φ := twiceNormalizedSystem p c L k L φ η
  have hLN : L ≤ c * L := Nat.le_mul_of_pos_left L hc
  ext j i
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · rw [lowCoeffMatrix, Matrix.transpose_apply, Matrix.diagonal_apply_eq]
    simp only [translatedRawSystem, Polynomial.coeff_smul, smul_eq_mul,
      argumentScale_coeff]
    let d := k - r + j.1 + 1
    let fullj := extractionHighIndex k r (by omega : r ≤ k) j
    let q : ℤ := ω * (p ^ γval : ℕ)
    have hlow' : ∀ n, 0 < n → n ≤ k →
        (p ^ L : ℤ) ∣ (Φ fullj).coeff n - if n = d then 1 else 0 := by
      intro n hn hnk
      let fulli : Fin k := ⟨n - 1, by omega⟩
      have hin : fulli.1 + 1 = n := by simp [fulli]; omega
      have hid : (fulli = fullj) ↔ n = d := by
        simp only [Fin.ext_iff, fulli, fullj, extractionHighIndex, d]
        omega
      simpa [lowCoeffMatrix, hin, hid] using
        twiceNormalized_lowCoeff_sub_dvd p c L k L φ η hφ hcL hLN fullj fulli
    have hbase : γval * (k - 1 - i.1) ≤ L := by
      calc
        γval * (k - 1 - i.1) ≤ γval * k :=
          Nat.mul_le_mul_left γval (by omega)
        _ ≤ L := le_trans (Nat.le_add_right _ 1) hprecision
    have hdiv := qWeighted_positiveTaylor_coeff_dvd
      p c L γval k r j.1 i.1 d j.2 i.2 hrk rfl hbase ω q rfl
        (Φ fullj) hlow'
        (twiceNormalized_highCoeff_dvd p c L k L φ η hφ hcL hLN fullj)
    simp only [translatedCoefficientMatrix]
    rw [show ((p ^ a : ℤ) ^ (i.1 + 1)) =
        (p : ℤ) ^ (a * (i.1 + 1)) by rw [pow_mul]]
    rw [translatedRowExponent, pow_add]
    have hcancel := Int.ediv_mul_cancel hdiv
    calc
      q ^ (r - 1 - j.1) *
          ((p : ℤ) ^ (a * (i.1 + 1)) *
            (positiveTaylor q (Φ fullj)).coeff (i.1 + 1)) =
        (p : ℤ) ^ (a * (i.1 + 1)) *
          (q ^ (r - 1 - j.1) *
            (positiveTaylor q (Φ fullj)).coeff (i.1 + 1)) := by ring
      _ = (p : ℤ) ^ (a * (i.1 + 1)) *
          ((q ^ (r - 1 - j.1) *
              (positiveTaylor q (Φ fullj)).coeff (i.1 + 1) /
                (p ^ (γval * (k - 1 - i.1)) : ℤ)) *
            (p : ℤ) ^ (γval * (k - 1 - i.1))) := by rw [hcancel]
      _ = (q ^ (r - 1 - j.1) *
            (positiveTaylor q (Φ fullj)).coeff (i.1 + 1) /
              (p ^ (γval * (k - 1 - i.1)) : ℤ)) *
          ((p : ℤ) ^ (γval * (k - 1 - i.1)) *
            (p : ℤ) ^ (a * (i.1 + 1))) := by ring
  · intro x hx hxi
    simp [Matrix.diagonal, hxi]
  · simp

lemma translatedReducedRows_lowCoeff_cast
    (p c L a γval k r : ℕ) [Fact p.Prime]
    (hr : 1 ≤ r) (hrk : r ≤ k - 1) (hkp : k < p)
    (hc : 0 < c) (hcL : c ≤ L)
    (hprecision : γval * k + 1 ≤ L)
    (φ : Fin k → Polynomial ℤ) (hφ : SpacedSystem p c k φ)
    (ω : ℤ) (hω : ¬ (p : ℤ) ∣ ω) (η : ℤ) :
    (lowCoeffMatrix r
      (translatedReducedRows p c L a γval k r hrk ω φ η)).map
        (Int.castRingHom (ZMod (p ^ L))) =
      Matrix.diagonal (fun i : Fin r =>
        ((p ^ translatedRowExponent a γval k i.1 : ℕ) : ZMod (p ^ L))) := by
  let Φ := twiceNormalizedSystem p c L k L φ η
  have hLN : L ≤ c * L := Nat.le_mul_of_pos_left L hc
  rw [translatedReducedRows, lowCoeffMatrix_rowTransform, Matrix.map_mul]
  rw [translatedRawSystem_lowCoeffMatrix p c L a γval k r hr hrk hc hcL
    hprecision φ hφ ω η, Matrix.map_mul]
  rw [← Matrix.mul_assoc]
  rw [translatedCoefficientRowInverse_mul p c L γval k r hr hrk hkp hc
    hprecision ω hω Φ
    (twiceNormalized_lowCoeff_sub_dvd p c L k L φ η hφ hcL hLN)
    (twiceNormalized_constantCoeff_eq_zero p c L k L φ η)
    (twiceNormalized_highCoeff_dvd p c L k L φ η hφ hcL hLN)]
  rw [Matrix.one_mul]
  ext i j
  by_cases hij : i = j
  · subst j
    simp
  · simp [Matrix.diagonal, hij]

lemma powQuotient_cast_eq_power
    (p e h : ℕ) [Fact p.Prime] (A T : ℤ)
    (hdiv : (p ^ e : ℤ) ∣ A)
    (hmod : (p ^ (e + h) : ℤ) ∣ A - (p ^ e : ℤ) * T) :
    (((A / (p ^ e : ℤ) : ℤ)) : ZMod (p ^ h)) = (T : ZMod (p ^ h)) := by
  rcases hdiv with ⟨u, rfl⟩
  have hcancel : (p ^ h : ℤ) ∣ u - T := by
    have hfactor : (p ^ (e + h) : ℤ) ∣ (p ^ e : ℤ) * (u - T) := by
      convert hmod using 1
      all_goals ring
    have hsub := int_pow_sub_dvd_of_pow_mul_dvd p (e + h) e
      (Fact.out : p.Prime).pos hfactor
    simpa [Nat.add_sub_cancel_left] using hsub
  rw [Int.mul_ediv_cancel_left _ (by
    exact pow_ne_zero e (by exact_mod_cast (Fact.out : p.Prime).ne_zero))]
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
  simpa [neg_sub] using hcancel.neg_right

lemma rowTransform_coeff {k : ℕ} (V : Matrix (Fin k) (Fin k) ℤ)
    (φ : Fin k → Polynomial ℤ) (j : Fin k) (n : ℕ) :
    (rowTransform V φ j).coeff n = ∑ i, V j i * (φ i).coeff n := by
  simp [rowTransform]

lemma translatedRawSystem_coeff_dvd_scale
    (p c L a γval k r : ℕ) [Fact p.Prime] (hrk : r ≤ k - 1)
    (ω : ℤ) (φ : Fin k → Polynomial ℤ) (η : ℤ)
    (j : Fin r) (n : ℕ) :
    (p ^ (a * n) : ℤ) ∣
      (translatedRawSystem p c L a γval k r hrk ω φ η j).coeff n := by
  simp only [translatedRawSystem, Polynomial.coeff_smul, smul_eq_mul,
    argumentScale_coeff]
  rw [show ((p ^ a : ℤ) ^ n) = (p : ℤ) ^ (a * n) by rw [pow_mul]]
  exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

lemma translatedReducedRows_coeff_dvd_scale
    (p c L a γval k r : ℕ) [Fact p.Prime] (hrk : r ≤ k - 1)
    (ω : ℤ) (φ : Fin k → Polynomial ℤ) (η : ℤ)
    (j : Fin r) (n : ℕ) :
    (p ^ (a * n) : ℤ) ∣
      (translatedReducedRows p c L a γval k r hrk ω φ η j).coeff n := by
  rw [translatedReducedRows, rowTransform_coeff]
  apply Finset.dvd_sum
  intro i hi
  exact dvd_mul_of_dvd_right
    (translatedRawSystem_coeff_dvd_scale p c L a γval k r hrk ω φ η i n) _

lemma translatedReducedRows_coeff_zero
    (p c L a γval k r : ℕ) [Fact p.Prime] (hrk : r ≤ k - 1)
    (ω : ℤ) (φ : Fin k → Polynomial ℤ) (η : ℤ) (j : Fin r) :
    (translatedReducedRows p c L a γval k r hrk ω φ η j).coeff 0 = 0 := by
  rw [translatedReducedRows, rowTransform_coeff]
  apply Finset.sum_eq_zero
  intro i hi
  have hraw : (translatedRawSystem p c L a γval k r hrk ω φ η i).coeff 0 = 0 := by
    simp [translatedRawSystem, argumentScale_coeff, positiveTaylor_coeff_zero]
  rw [hraw, mul_zero]

lemma translatedReducedRows_lowCoeff_sub_dvd
    (p c L a γval k r : ℕ) [Fact p.Prime]
    (hr : 1 ≤ r) (hrk : r ≤ k - 1) (hkp : k < p)
    (hc : 0 < c) (hcL : c ≤ L)
    (hprecision : γval * k + 1 ≤ L)
    (φ : Fin k → Polynomial ℤ) (hφ : SpacedSystem p c k φ)
    (ω : ℤ) (hω : ¬ (p : ℤ) ∣ ω) (η : ℤ) (j i : Fin r) :
    (p ^ L : ℤ) ∣
      lowCoeffMatrix r
          (translatedReducedRows p c L a γval k r hrk ω φ η) j i -
        if i = j then (p ^ translatedRowExponent a γval k i.1 : ℤ) else 0 := by
  have hmatrix := translatedReducedRows_lowCoeff_cast p c L a γval k r
    hr hrk hkp hc hcL hprecision φ hφ ω hω η
  have hentry := congrArg
    (fun M : Matrix (Fin r) (Fin r) (ZMod (p ^ L)) => M j i) hmatrix
  change (((p ^ L : ℕ) : ℤ)) ∣ _
  rw [← ZMod.intCast_eq_intCast_iff_dvd_sub
    (if i = j then (p ^ translatedRowExponent a γval k i.1 : ℤ) else 0)
    (lowCoeffMatrix r
      (translatedReducedRows p c L a γval k r hrk ω φ η) j i) (p ^ L)]
  by_cases hij : i = j
  · subst i
    simpa using hentry.symm
  · simp [Matrix.diagonal, Ne.symm hij] at hentry
    simpa [hij] using hentry.symm

lemma translatedRowExponent_le_scale
    (a γval k r n : ℕ) (hrk : r ≤ k - 1)
    (hspace : (k - r) * γval ≤ a) (j : Fin r) (hrn : r < n) :
    translatedRowExponent a γval k j.1 ≤ a * n := by
  have hrle : r ≤ k := le_trans hrk (Nat.sub_le k 1)
  have hrpos : 0 < r := Nat.zero_lt_of_lt j.isLt
  have hkpos : 0 < k := lt_of_lt_of_le hrpos hrle
  have hrklt : r < k := lt_of_le_of_lt hrk (Nat.sub_lt hkpos Nat.one_pos)
  have hkr : 1 ≤ k - r := Nat.sub_pos_iff_lt.mpr hrklt
  have hγa : γval ≤ a :=
    le_trans (Nat.le_mul_of_pos_left γval hkr) hspace
  have hfirst : γval * (k - 1 - j.1) ≤ a * (r - j.1) := by
    calc
      γval * (k - 1 - j.1) =
          (k - r) * γval + γval * (r - 1 - j.1) := by
            rw [show k - 1 - j.1 = (k - r) + (r - 1 - j.1) by omega,
              Nat.mul_add, Nat.mul_comm γval (k - r)]
      _ ≤ a + a * (r - 1 - j.1) :=
        Nat.add_le_add hspace (Nat.mul_le_mul_right _ hγa)
      _ = a * (r - j.1) := by
        rw [show r - j.1 = 1 + (r - 1 - j.1) by omega,
          Nat.mul_add, Nat.mul_one]
  rw [translatedRowExponent]
  calc
    γval * (k - 1 - j.1) + a * (j.1 + 1) ≤
        a * (r - j.1) + a * (j.1 + 1) := Nat.add_le_add_right hfirst _
    _ = a * (r + 1) := by
      rw [← Nat.mul_add]
      congr 1
      omega
    _ ≤ a * n := Nat.mul_le_mul_left a (by omega)

lemma translatedRowExponent_add_space_le_scale
    (a γval k r n : ℕ) (hrk : r ≤ k - 1)
    (hspace : (k - r) * γval ≤ a) (j : Fin r) (hrn : r < n) :
    translatedRowExponent a γval k j.1 + (a - (k - r) * γval) ≤ a * n := by
  have hrle : r ≤ k := le_trans hrk (Nat.sub_le k 1)
  have hrpos : 0 < r := Nat.zero_lt_of_lt j.isLt
  have hkpos : 0 < k := lt_of_lt_of_le hrpos hrle
  have hrklt : r < k := lt_of_le_of_lt hrk (Nat.sub_lt hkpos Nat.one_pos)
  have hkr : 1 ≤ k - r := Nat.sub_pos_iff_lt.mpr hrklt
  have hγa : γval ≤ a :=
    le_trans (Nat.le_mul_of_pos_left γval hkr) hspace
  have hfirst : γval * (k - 1 - j.1) + (a - (k - r) * γval) ≤
      a * (r - j.1) := by
    have hsplit : γval * (k - 1 - j.1) =
        (k - r) * γval + γval * (r - 1 - j.1) := by
      rw [show k - 1 - j.1 = (k - r) + (r - 1 - j.1) by omega,
        Nat.mul_add, Nat.mul_comm γval (k - r)]
    rw [hsplit]
    have hcancel : (k - r) * γval + (a - (k - r) * γval) = a :=
      Nat.add_sub_of_le hspace
    calc
      (k - r) * γval + γval * (r - 1 - j.1) +
          (a - (k - r) * γval) =
        a + γval * (r - 1 - j.1) := by
          rw [Nat.add_assoc, Nat.add_comm (γval * (r - 1 - j.1)),
            ← Nat.add_assoc, hcancel]
      _ ≤ a + a * (r - 1 - j.1) :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ hγa) a
      _ = a * (r - j.1) := by
        rw [show r - j.1 = 1 + (r - 1 - j.1) by omega,
          Nat.mul_add, Nat.mul_one]
  rw [translatedRowExponent]
  calc
    γval * (k - 1 - j.1) + a * (j.1 + 1) +
        (a - (k - r) * γval) =
      (γval * (k - 1 - j.1) + (a - (k - r) * γval)) +
        a * (j.1 + 1) := by omega
    _ ≤ a * (r - j.1) + a * (j.1 + 1) := Nat.add_le_add_right hfirst _
    _ = a * (r + 1) := by
      rw [← Nat.mul_add]
      congr 1
      omega
    _ ≤ a * n := Nat.mul_le_mul_left a (by omega)

lemma translatedReducedRows_coeff_dvd_rowExponent
    (p c L a γval k r : ℕ) [Fact p.Prime]
    (hr : 1 ≤ r) (hrk : r ≤ k - 1) (hkp : k < p)
    (hc : 0 < c) (hcL : c ≤ L)
    (hprecision : γval * k + 1 ≤ L)
    (hspace : (k - r) * γval ≤ a)
    (hrowL : ∀ j : Fin r, translatedRowExponent a γval k j.1 ≤ L)
    (φ : Fin k → Polynomial ℤ) (hφ : SpacedSystem p c k φ)
    (ω : ℤ) (hω : ¬ (p : ℤ) ∣ ω) (η : ℤ) (j : Fin r) (n : ℕ) :
    (p ^ translatedRowExponent a γval k j.1 : ℤ) ∣
      (translatedReducedRows p c L a γval k r hrk ω φ η j).coeff n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [translatedReducedRows_coeff_zero]
    exact dvd_zero _
  by_cases hnr : n ≤ r
  · let i : Fin r := ⟨n - 1, by omega⟩
    have hin : i.1 + 1 = n := by simp [i]; omega
    have hsub := translatedReducedRows_lowCoeff_sub_dvd p c L a γval k r
      hr hrk hkp hc hcL hprecision φ hφ ω hω η j i
    have hpow : (p ^ translatedRowExponent a γval k j.1 : ℤ) ∣
        (p ^ L : ℤ) := by exact_mod_cast pow_dvd_pow p (hrowL j)
    by_cases hij : i = j
    · have hnj : n = j.1 + 1 := by rw [← hin, hij]
      have hsub' : (p ^ L : ℤ) ∣
          (translatedReducedRows p c L a γval k r hrk ω φ η j).coeff n -
            (p ^ translatedRowExponent a γval k j.1 : ℤ) := by
        rw [hnj]
        simpa [lowCoeffMatrix, hij] using hsub
      have hdiff := dvd_trans hpow hsub'
      have hself : (p ^ translatedRowExponent a γval k j.1 : ℤ) ∣
          (p ^ translatedRowExponent a γval k j.1 : ℤ) := dvd_refl _
      have hadd := dvd_add hdiff hself
      simpa only [sub_add_cancel] using hadd
    · rw [if_neg hij] at hsub
      simpa [lowCoeffMatrix, hin] using dvd_trans hpow hsub
  · have hrn : r < n := by omega
    have hexp := translatedRowExponent_le_scale a γval k r n hrk hspace j hrn
    exact dvd_trans (by exact_mod_cast pow_dvd_pow p hexp)
      (translatedReducedRows_coeff_dvd_scale
        p c L a γval k r hrk ω φ η j n)

lemma translatedReducedSystem_spaced
    (p c L a γval k r : ℕ) [Fact p.Prime]
    (hr : 1 ≤ r) (hrk : r ≤ k - 1) (hkp : k < p)
    (hc : 0 < c) (hcL : c ≤ L)
    (hprecision : γval * k + 1 ≤ L)
    (hspace : (k - r) * γval ≤ a)
    (hrowL : ∀ j : Fin r,
      translatedRowExponent a γval k j.1 + (a - (k - r) * γval) ≤ L)
    (φ : Fin k → Polynomial ℤ) (hφ : SpacedSystem p c k φ)
    (ω : ℤ) (hω : ¬ (p : ℤ) ∣ ω) (η : ℤ) :
    SpacedSystem p (a - (k - r) * γval) r
      (translatedReducedSystem p c L a γval k r hrk ω φ η) := by
  let h := a - (k - r) * γval
  intro j
  ext n
  simp only [Polynomial.coeff_map, translatedReducedSystem,
    coefficientPowQuotient_coeff]
  have hdiv := translatedReducedRows_coeff_dvd_rowExponent
    p c L a γval k r hr hrk hkp hc hcL hprecision hspace
    (fun j => le_trans (Nat.le_add_right _ h) (hrowL j))
    φ hφ ω hω η j n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [translatedReducedRows_coeff_zero]
    simp [Polynomial.coeff_X_pow]
  by_cases hnr : n ≤ r
  · let i : Fin r := ⟨n - 1, by omega⟩
    have hin : i.1 + 1 = n := by simp [i]; omega
    have hsub := translatedReducedRows_lowCoeff_sub_dvd p c L a γval k r
      hr hrk hkp hc hcL hprecision φ hφ ω hω η j i
    have hpow : (p ^ (translatedRowExponent a γval k j.1 + h) : ℤ) ∣
        (p ^ L : ℤ) := by exact_mod_cast pow_dvd_pow p (hrowL j)
    by_cases hij : i = j
    · have hnj : n = j.1 + 1 := by rw [← hin, hij]
      have hsub' : (p ^ L : ℤ) ∣
          (translatedReducedRows p c L a γval k r hrk ω φ η j).coeff n -
            (p ^ translatedRowExponent a γval k j.1 : ℤ) := by
        rw [hnj]
        simpa [lowCoeffMatrix, hij] using hsub
      have hmod := dvd_trans hpow hsub'
      have hcast := powQuotient_cast_eq_power p
        (translatedRowExponent a γval k j.1) h
        ((translatedReducedRows p c L a γval k r hrk ω φ η j).coeff n)
        1 hdiv (by simpa using hmod)
      change (((((translatedReducedRows p c L a γval k r hrk ω φ η j).coeff n /
        (p ^ translatedRowExponent a γval k j.1 : ℤ)) : ℤ)) : ZMod (p ^ h)) = _
      rw [hcast]
      simp [Polynomial.coeff_X_pow, hnj]
    · have hsub' : (p ^ L : ℤ) ∣
          (translatedReducedRows p c L a γval k r hrk ω φ η j).coeff n := by
        simpa [lowCoeffMatrix, hin, hij] using hsub
      have hmod : (p ^ (translatedRowExponent a γval k j.1 + h) : ℤ) ∣
          (translatedReducedRows p c L a γval k r hrk ω φ η j).coeff n -
            (p ^ translatedRowExponent a γval k j.1 : ℤ) * 0 := by
        simpa using dvd_trans hpow hsub'
      have hcast := powQuotient_cast_eq_power p
        (translatedRowExponent a γval k j.1) h
        ((translatedReducedRows p c L a γval k r hrk ω φ η j).coeff n)
        0 hdiv hmod
      change (((((translatedReducedRows p c L a γval k r hrk ω φ η j).coeff n /
        (p ^ translatedRowExponent a γval k j.1 : ℤ)) : ℤ)) : ZMod (p ^ h)) = _
      rw [hcast]
      have hnj : n ≠ j.1 + 1 := by
        intro heq
        apply hij
        apply Fin.ext
        omega
      simp [Polynomial.coeff_X_pow, hnj]
  · have hrn : r < n := by omega
    have hexp := translatedRowExponent_add_space_le_scale
      a γval k r n hrk hspace j hrn
    have hscale := translatedReducedRows_coeff_dvd_scale
      p c L a γval k r hrk ω φ η j n
    have hmod : (p ^ (translatedRowExponent a γval k j.1 + h) : ℤ) ∣
        (translatedReducedRows p c L a γval k r hrk ω φ η j).coeff n -
          (p ^ translatedRowExponent a γval k j.1 : ℤ) * 0 := by
      simpa [h] using dvd_trans (by exact_mod_cast pow_dvd_pow p hexp) hscale
    have hcast := powQuotient_cast_eq_power p
      (translatedRowExponent a γval k j.1) h
      ((translatedReducedRows p c L a γval k r hrk ω φ η j).coeff n)
      0 hdiv hmod
    change (((((translatedReducedRows p c L a γval k r hrk ω φ η j).coeff n /
      (p ^ translatedRowExponent a γval k j.1 : ℤ)) : ℤ)) : ZMod (p ^ h)) = _
    rw [hcast]
    have hne : n ≠ j.1 + 1 := by omega
    simp [Polynomial.coeff_X_pow, hne]

lemma splitTupleCongruent_iff_eval_sub_dvd
    (p B s t k : ℕ) [Fact p.Prime] (φ : Fin k → Polynomial ℤ)
    (x y : Fin s → ℤ) (v w : Fin t → ℤ) :
    splitTupleCongruent p B s t k φ x y v w ↔
      ∀ j, (p ^ B : ℤ) ∣
        ((∑ i, Polynomial.eval (x i) (φ j)) +
          ∑ i, Polynomial.eval (v i) (φ j)) -
        ((∑ i, Polynomial.eval (y i) (φ j)) +
          ∑ i, Polynomial.eval (w i) (φ j)) := by
  rw [splitTupleCongruent_iff_append,
    tupleCongruent_iff_eval_sub_dvd]
  constructor <;> intro h j
  · simpa [Fin.sum_univ_add] using h j
  · simpa [Fin.sum_univ_add] using h j

lemma twiceNormalized_high_eval_dvd
    (p c L b k r : ℕ) [Fact p.Prime]
    (hrk : r ≤ k - 1) (hc : 0 < c) (hcL : c ≤ L)
    (hML : (k - r + 1) * b ≤ L)
    (φ : Fin k → Polynomial ℤ) (hφ : SpacedSystem p c k φ)
    (η y : ℤ) (j : Fin r) :
    (p ^ ((k - r + 1) * b) : ℤ) ∣
      Polynomial.eval ((p ^ b : ℤ) * y)
        (twiceNormalizedSystem p c L k L φ η
          (extractionHighIndex k r (by omega) j)) := by
  let Φ := twiceNormalizedSystem p c L k L φ η
  let fullj := extractionHighIndex k r (by omega : r ≤ k) j
  have hLN : L ≤ c * L := Nat.le_mul_of_pos_left L hc
  rw [Polynomial.eval_eq_sum]
  apply Finset.dvd_sum
  intro n hn
  rcases Nat.eq_zero_or_pos n with rfl | hnpos
  · rw [twiceNormalized_constantCoeff_eq_zero]
    simp
  by_cases hdegree : k - r + 1 ≤ n
  · have hexp : (k - r + 1) * b ≤ b * n := by
      simpa [Nat.mul_comm] using Nat.mul_le_mul_right b hdegree
    have hpow : (p ^ ((k - r + 1) * b) : ℤ) ∣
        (((p ^ b : ℤ) * y) ^ n) := by
      rw [mul_pow]
      have hp : (p ^ ((k - r + 1) * b) : ℤ) ∣ (p : ℤ) ^ (b * n) := by
        exact_mod_cast pow_dvd_pow p hexp
      simpa [pow_mul, Nat.mul_comm] using dvd_mul_of_dvd_left hp (y ^ n)
    exact dvd_mul_of_dvd_right hpow _
  · have hnsmall : n < k - r + 1 := by omega
    have hnk : n ≤ k := by omega
    let i : Fin k := ⟨n - 1, by omega⟩
    have hin : i.1 + 1 = n := by simp [i]; omega
    have hne : i ≠ fullj := by
      intro heq
      have := congrArg Fin.val heq
      simp only [i, fullj, extractionHighIndex] at this
      omega
    have hcoeffL := twiceNormalized_lowCoeff_sub_dvd p c L k L φ η
      hφ hcL hLN fullj i
    rw [if_neg hne] at hcoeffL
    have hcoeff : (p ^ L : ℤ) ∣ (Φ fullj).coeff n := by
      simpa [lowCoeffMatrix, hin] using hcoeffL
    have hpow : (p ^ ((k - r + 1) * b) : ℤ) ∣ (p ^ L : ℤ) := by
      exact_mod_cast pow_dvd_pow p hML
    exact dvd_mul_of_dvd_left (dvd_trans hpow hcoeff) _

lemma translatedReducedSystem_congruence_imp
    (p B c L a b k r γval : ℕ) [Fact p.Prime]
    (hr : 1 ≤ r) (hrk : r ≤ k - 1) (hkp : k < p)
    (hc : 0 < c) (hcL : c ≤ L)
    (hprecision : γval * k + 1 ≤ L)
    (hspace : (k - r) * γval ≤ a)
    (hrowL : ∀ j : Fin r,
      translatedRowExponent a γval k j.1 + (a - (k - r) * γval) ≤ L)
    (hMB : (k - r + 1) * b ≤ B)
    (hML : (k - r + 1) * b ≤ L)
    (_hE : (k - r) * γval + r * a ≤ (k - r + 1) * b)
    (φ : Fin k → Polynomial ℤ) (hφ : SpacedSystem p c k φ)
    (ξ η ω : ℤ) (hdiff : ξ - η = ω * (p ^ γval : ℕ))
    (hω : ¬ (p : ℤ) ∣ ω)
    (s : ℕ) (u z : Fin (triangular r) → ℤ) (v w : Fin s → ℤ)
    (hcongr : splitTupleCongruent p B (triangular r) s k φ
      (fun i => (p ^ a : ℤ) * u i + ξ)
      (fun i => (p ^ a : ℤ) * z i + ξ)
      (fun i => (p ^ b : ℤ) * v i + η)
      (fun i => (p ^ b : ℤ) * w i + η)) :
    tupleCongruent p (nestedReducedDepth k r a b γval)
      (triangular r) r
      (translatedReducedSystem p c L a γval k r hrk ω φ η) u z := by
  let M := (k - r + 1) * b
  let Q := nestedReducedDepth k r a b γval
  let q : ℤ := ω * (p ^ γval : ℕ)
  let Φ := twiceNormalizedSystem p c L k L φ η
  have hx : (fun i => (p ^ a : ℤ) * u i + ξ) =
      (fun i => ((p ^ a : ℤ) * u i + q) + η) := by
    funext i
    have hξη : ξ = q + η := by
      calc
        ξ = (ξ - η) + η := by ring
        _ = q + η := by rw [hdiff]
    rw [hξη]
    ring
  have hy : (fun i => (p ^ a : ℤ) * z i + ξ) =
      (fun i => ((p ^ a : ℤ) * z i + q) + η) := by
    funext i
    have hξη : ξ = q + η := by
      calc
        ξ = (ξ - η) + η := by ring
        _ = q + η := by rw [hdiff]
    rw [hξη]
    ring
  rw [hx, hy] at hcongr
  have hnormalized := splitTupleCongruent_twiceNormalized_add
    p B c L (triangular r) s k L φ η
    (fun i => (p ^ a : ℤ) * u i + q)
    (fun i => (p ^ a : ℤ) * z i + q)
    (fun i => (p ^ b : ℤ) * v i)
    (fun i => (p ^ b : ℤ) * w i) hcongr
  rw [splitTupleCongruent_iff_eval_sub_dvd] at hnormalized
  have hhigh : tupleCongruent p M (triangular r) r
      (translatedRawSystem p c L a γval k r hrk ω φ η) u z := by
    rw [tupleCongruent_iff_eval_sub_dvd]
    intro j
    let fullj := extractionHighIndex k r (by omega : r ≤ k) j
    have htotalB := hnormalized fullj
    have hpowMB : (p ^ M : ℤ) ∣ (p ^ B : ℤ) := by
      exact_mod_cast pow_dvd_pow p hMB
    have htotalM := dvd_trans hpowMB htotalB
    have hv : (p ^ M : ℤ) ∣
        ∑ i, Polynomial.eval ((p ^ b : ℤ) * v i) (Φ fullj) := by
      apply Finset.dvd_sum
      intro i hi
      exact twiceNormalized_high_eval_dvd p c L b k r hrk hc hcL hML
        φ hφ η (v i) j
    have hw : (p ^ M : ℤ) ∣
        ∑ i, Polynomial.eval ((p ^ b : ℤ) * w i) (Φ fullj) := by
      apply Finset.dvd_sum
      intro i hi
      exact twiceNormalized_high_eval_dvd p c L b k r hrk hc hcL hML
        φ hφ η (w i) j
    have hright := dvd_sub hv hw
    have hleft : (p ^ M : ℤ) ∣
        (∑ i, Polynomial.eval ((p ^ a : ℤ) * u i + q) (Φ fullj)) -
          ∑ i, Polynomial.eval ((p ^ a : ℤ) * z i + q) (Φ fullj) := by
      have hdecomp :
          ((∑ i, Polynomial.eval ((p ^ a : ℤ) * u i + q) (Φ fullj)) +
              ∑ i, Polynomial.eval ((p ^ b : ℤ) * v i) (Φ fullj)) -
            ((∑ i, Polynomial.eval ((p ^ a : ℤ) * z i + q) (Φ fullj)) +
              ∑ i, Polynomial.eval ((p ^ b : ℤ) * w i) (Φ fullj)) =
          ((∑ i, Polynomial.eval ((p ^ a : ℤ) * u i + q) (Φ fullj)) -
            ∑ i, Polynomial.eval ((p ^ a : ℤ) * z i + q) (Φ fullj)) +
          ((∑ i, Polynomial.eval ((p ^ b : ℤ) * v i) (Φ fullj)) -
            ∑ i, Polynomial.eval ((p ^ b : ℤ) * w i) (Φ fullj)) := by ring
      rw [hdecomp] at htotalM
      have hsub := dvd_sub htotalM hright
      simpa only [add_sub_cancel_right] using hsub
    have hbase : (p ^ M : ℤ) ∣
        (∑ i, Polynomial.eval (u i)
          (argumentScale (p ^ a : ℤ) (positiveTaylor q (Φ fullj)))) -
        ∑ i, Polynomial.eval (z i)
          (argumentScale (p ^ a : ℤ) (positiveTaylor q (Φ fullj))) := by
      simp_rw [argumentScale_eval]
      simp_rw [show ∀ x : ℤ,
          Polynomial.eval ((p ^ a : ℤ) * x) (positiveTaylor q (Φ fullj)) =
            Polynomial.eval ((p ^ a : ℤ) * x + q) (Φ fullj) -
              Polynomial.eval q (Φ fullj) by
        intro x
        simp [positiveTaylor, Polynomial.taylor_apply, Polynomial.eval_comp]]
      have hsumU :
          (∑ i, (Polynomial.eval ((p ^ a : ℤ) * u i + q) (Φ fullj) -
            Polynomial.eval q (Φ fullj))) =
          (∑ i, Polynomial.eval ((p ^ a : ℤ) * u i + q) (Φ fullj)) -
            (Fintype.card (Fin (triangular r)) : ℤ) * Polynomial.eval q (Φ fullj) := by
        rw [Finset.sum_sub_distrib]
        simp
      have hsumZ :
          (∑ i, (Polynomial.eval ((p ^ a : ℤ) * z i + q) (Φ fullj) -
            Polynomial.eval q (Φ fullj))) =
          (∑ i, Polynomial.eval ((p ^ a : ℤ) * z i + q) (Φ fullj)) -
            (Fintype.card (Fin (triangular r)) : ℤ) * Polynomial.eval q (Φ fullj) := by
        rw [Finset.sum_sub_distrib]
        simp
      rw [hsumU, hsumZ]
      convert hleft using 1
      all_goals ring
    have hmul := dvd_mul_of_dvd_right hbase (q ^ (r - 1 - j.1))
    simp only [translatedRawSystem, Polynomial.eval_smul, smul_eq_mul]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    change (p ^ M : ℤ) ∣ q ^ (r - 1 - j.1) *
      (∑ i, Polynomial.eval (u i)
          (argumentScale (p ^ a : ℤ) (positiveTaylor q (Φ fullj)))) -
      q ^ (r - 1 - j.1) *
      (∑ i, Polynomial.eval (z i)
          (argumentScale (p ^ a : ℤ) (positiveTaylor q (Φ fullj))))
    rw [← mul_sub]
    exact hmul
  have hreduced : tupleCongruent p M (triangular r) r
      (translatedReducedRows p c L a γval k r hrk ω φ η) u z := by
    exact tupleCongruent_rowTransform p M (triangular r) r
      (translatedCoefficientRowInverse p L γval k r hrk ω Φ)
      (translatedRawSystem p c L a γval k r hrk ω φ η) u z hhigh
  rw [tupleCongruent_iff_eval_sub_dvd] at hreduced ⊢
  intro j
  have hrow := hreduced j
  have hcoeffDiv := translatedReducedRows_coeff_dvd_rowExponent
    p c L a γval k r hr hrk hkp hc hcL hprecision hspace
    (fun j => le_trans (Nat.le_add_right _ (a - (k - r) * γval)) (hrowL j))
    φ hφ ω hω η j
  have hevalU (x : Fin (triangular r) → ℤ) :
      (p ^ translatedRowExponent a γval k j.1 : ℤ) *
          ∑ i, Polynomial.eval (x i)
            (translatedReducedSystem p c L a γval k r hrk ω φ η j) =
        ∑ i, Polynomial.eval (x i)
          (translatedReducedRows p c L a γval k r hrk ω φ η j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    exact coefficientPowQuotient_eval_mul p
      (translatedRowExponent a γval k j.1) _ (hcoeffDiv) (x i)
  have hfactor : (p ^ M : ℤ) ∣
      (p ^ translatedRowExponent a γval k j.1 : ℤ) *
        ((∑ i, Polynomial.eval (u i)
            (translatedReducedSystem p c L a γval k r hrk ω φ η j)) -
          ∑ i, Polynomial.eval (z i)
            (translatedReducedSystem p c L a γval k r hrk ω φ η j)) := by
    rw [mul_sub, hevalU u, hevalU z]
    exact hrow
  have hcancel := int_pow_sub_dvd_of_pow_mul_dvd p M
    (translatedRowExponent a γval k j.1) (Fact.out : p.Prime).pos hfactor
  have hγa : γval ≤ a := by
    have hkr : 1 ≤ k - r := by omega
    exact le_trans (Nat.le_mul_of_pos_left γval hkr) hspace
  have heE : translatedRowExponent a γval k j.1 ≤
      (k - r) * γval + r * a := by
    rw [translatedRowExponent]
    have hsplit : γval * (k - 1 - j.1) =
        (k - r) * γval + γval * (r - 1 - j.1) := by
      rw [show k - 1 - j.1 = (k - r) + (r - 1 - j.1) by omega,
        Nat.mul_add, Nat.mul_comm γval (k - r)]
    rw [hsplit]
    have hsecond : γval * (r - 1 - j.1) + a * (j.1 + 1) ≤ a * r := by
      calc
        γval * (r - 1 - j.1) + a * (j.1 + 1) ≤
            a * (r - 1 - j.1) + a * (j.1 + 1) :=
          Nat.add_le_add_right (Nat.mul_le_mul_right _ hγa) _
        _ = a * r := by
          rw [← Nat.mul_add]
          congr 1
          omega
    have hadd := Nat.add_le_add_left hsecond ((k - r) * γval)
    simpa [hsplit, Nat.add_assoc, Nat.mul_comm a r] using hadd
  have hQ : Q ≤ M - translatedRowExponent a γval k j.1 := by
    calc
      Q = M - ((k - r) * γval + r * a) := by
        dsimp [Q, M, nestedReducedDepth]
        rw [Nat.sub_sub]
        congr 1
        exact Nat.add_comm _ _
      _ ≤ M - translatedRowExponent a γval k j.1 :=
        Nat.sub_le_sub_left heE M
  exact dvd_trans (by exact_mod_cast pow_dvd_pow p hQ) hcancel

def translated_system
    (p B a b c k r γval : ℕ) [Fact p.Prime]
    (hr : 1 ≤ r) (hrk : r ≤ k - 1) (hkp : k < p)
    (hc : 0 < c) (hMB : (k - r + 1) * b ≤ B)
    (hspace : (k - r) * γval ≤ a)
    (hE : (k - r) * γval + r * a ≤ (k - r + 1) * b)
    (γ : Coeff) (φ : Fin k → Polynomial ℤ)
    (hφ : BaseAdmissible p c k γ φ)
    (ξ η ω : ℤ) (hdiff : ξ - η = ω * (p ^ γval : ℕ))
    (hω : ¬ (p : ℤ) ∣ ω) :
    TranslatedSystemData p B a b k r γval φ ξ η ω := by
  let L := c + B + γval * k + a * (r + 1) + 1
  have hcL : c ≤ L := by dsimp [L]; omega
  have hprecision : γval * k + 1 ≤ L := by simp [L]; omega
  have hML : (k - r + 1) * b ≤ L := by
    exact le_trans hMB (by dsimp [L]; omega)
  have hrowL : ∀ j : Fin r,
      translatedRowExponent a γval k j.1 + (a - (k - r) * γval) ≤ L := by
    intro j
    have hfirst : γval * (k - 1 - j.1) ≤ γval * k :=
      Nat.mul_le_mul_left γval (by omega)
    have hsecond : a * (j.1 + 1) ≤ a * r :=
      Nat.mul_le_mul_left a (by omega)
    rw [translatedRowExponent]
    calc
      γval * (k - 1 - j.1) + a * (j.1 + 1) +
          (a - (k - r) * γval) ≤
        γval * k + a * r + a := by omega
      _ = γval * k + a * (r + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
      _ ≤ L := by dsimp [L]; omega
  let ψ := translatedReducedSystem p c L a γval k r hrk ω φ η
  refine {
    difference_eq := hdiff
    unit_part := hω
    system := ψ
    spaced := ?_
    congruence_imp := ?_ }
  · exact translatedReducedSystem_spaced p c L a γval k r hr hrk hkp hc
      hcL hprecision hspace hrowL φ hφ.spaced ω hω η
  · intro s u z v w hcongr
    exact translatedReducedSystem_congruence_imp p B c L a b k r γval
      hr hrk hkp hc hcL hprecision hspace hrowL hMB hML hE
      φ hφ.spaced ξ η ω hdiff hω s u z v w hcongr

lemma exists_exact_padic_order (p ν : ℕ) [Fact p.Prime]
    (x y : ℤ) (hxy : (x : ZMod (p ^ ν)) ≠ (y : ZMod (p ^ ν))) :
    ∃ γval : ℕ, ∃ ω : ℤ, γval < ν ∧ ¬ (p : ℤ) ∣ ω ∧
      x - y = ω * (p ^ γval : ℕ) := by
  let D := x - y
  let n := D.natAbs
  have hD : D ≠ 0 := by
    intro hzero
    apply hxy
    have heq : x = y := sub_eq_zero.mp (by simpa [D] using hzero)
    rw [heq]
  have hn : n ≠ 0 := by simpa [n, Int.natAbs_ne_zero] using hD
  let γval := multiplicity p n
  have hpow : p ^ γval ∣ n := by
    simpa [γval] using (pow_padicValNat_dvd (p := p) (n := n))
  let q := n / p ^ γval
  have hfactor : p ^ γval * q = n := by
    exact Nat.mul_div_cancel' hpow
  have hq : ¬ p ∣ q := by
    intro hpq
    rcases hpq with ⟨t, ht⟩
    apply pow_succ_padicValNat_not_dvd (p := p) hn
    refine ⟨t, ?_⟩
    rw [ht] at hfactor
    simpa [pow_succ, Nat.mul_assoc] using hfactor.symm
  have hνnot : ¬ p ^ ν ∣ n := by
    intro hdiv
    apply hxy
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub x y (p ^ ν)).2
    have hdD : ((p ^ ν : ℕ) : ℤ) ∣ D := by
      apply Int.dvd_natAbs.mp
      exact_mod_cast hdiv
    simpa [D] using hdD.neg_right
  have hγν : γval < ν := by
    by_contra hnot
    push Not at hnot
    apply hνnot
    exact (padicValNat_dvd_iff_le hn).2 hnot
  rcases Int.natAbs_eq D with hpos | hneg
  · refine ⟨γval, q, hγν, ?_, ?_⟩
    · intro hp
      apply hq
      exact_mod_cast (Int.dvd_natAbs.mpr hp)
    · calc
        x - y = D := rfl
        _ = (n : ℤ) := by simpa [n] using hpos
        _ = ((p ^ γval * q : ℕ) : ℤ) := by rw [hfactor]
        _ = (q : ℤ) * (p ^ γval : ℕ) := by push_cast; ring
  · refine ⟨γval, -q, hγν, ?_, ?_⟩
    · intro hp
      apply hq
      have hp' : (p : ℤ) ∣ (q : ℤ) := by simpa using (Int.dvd_neg.mp hp)
      exact_mod_cast hp'
    · calc
        x - y = D := rfl
        _ = -(n : ℤ) := by simpa [n] using hneg
        _ = -((p ^ γval * q : ℕ) : ℤ) := by rw [hfactor]
        _ = (-q : ℤ) * (p ^ γval : ℕ) := by push_cast; ring

lemma normalizedResidueSum_twisted_zero_between
    (p B Q h k d : ℕ) [Fact p.Prime]
    (γ : Coeff) (φ : Fin k → Polynomial ℤ) (ψ : Fin d → Polynomial ℤ)
    (ξ : ℤ) (α : Fin k → ZMod (p ^ B)) :
    normalizedResidueSum p Q 0 d
        (phaseTwistedTranslatedCoeff p B h k γ φ ξ α) ψ 0 0 =
      normalizedResidueSum p B h k γ φ α ξ := by
  rw [normalizedResidueSum, normalizedResidueSum, residueMassSq_zero,
    phaseTwistedTranslatedCoeff_massSq]
  split
  · rfl
  · refine congrArg (· / _) ?_
    rw [residueNumerator_zero]
    simpa [phaseChar] using
      phaseTwistedTranslatedCoeff_sum p B h k γ φ ξ α

lemma normalizedResidueSum_phaseTwisted_refined_between
    (p B Q h t k d : ℕ) [Fact p.Prime]
    (γ : Coeff) (φ : Fin k → Polynomial ℤ) (ψ : Fin d → Polynomial ℤ)
    (ξ : ℤ) (η : ZMod (p ^ t))
    (α : Fin k → ZMod (p ^ B)) (β : Fin d → ZMod (p ^ Q)) :
    normalizedResidueSum p Q t d
        (phaseTwistedTranslatedCoeff p B h k γ φ ξ α) ψ β η =
      normalizedResidueSum p Q 0 d
        (phaseTwistedTranslatedCoeff p B h k
          (residueSlice p (h + t) γ (refinedResidue p h t ξ η)) φ ξ α)
        ψ β 0 := by
  rw [← normalizedResidueSum_residueSlice_zero]
  rw [phaseTwistedTranslatedCoeff_residueSlice]

lemma normalizedResidueSum_phaseTwisted_refined_zero_between
    (p B Q h t k d : ℕ) [Fact p.Prime]
    (γ : Coeff) (φ : Fin k → Polynomial ℤ) (ψ : Fin d → Polynomial ℤ)
    (ξ : ℤ) (η : ZMod (p ^ t)) (α : Fin k → ZMod (p ^ B)) :
    normalizedResidueSum p Q t d
        (phaseTwistedTranslatedCoeff p B h k γ φ ξ α) ψ 0 η =
      normalizedResidueSum p B (h + t) k γ φ α
        (refinedResidue p h t ξ η) := by
  rw [normalizedResidueSum_phaseTwisted_refined_between]
  rw [normalizedResidueSum_twisted_zero_between]
  exact normalizedResidueSum_residueSlice_of_refines p B h (h + t) k
    (Nat.le_add_right h t) γ φ α (ξ : ZMod (p ^ h))
      (refinedResidue p h t ξ η) (refinedResidue_reduces p h t ξ η)

lemma padicAverage_comm_between
    (p B Q k d : ℕ) [Fact p.Prime] {𝕜 : Type*} [Field 𝕜]
    (F : (Fin k → ZMod (p ^ B)) → (Fin d → ZMod (p ^ Q)) → 𝕜) :
    padicAverage p B k (fun α => padicAverage p Q d (F α)) =
      padicAverage p Q d (fun β => padicAverage p B k (fun α => F α β)) := by
  unfold padicAverage
  simp_rw [Finset.sum_div]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro β hβ
  apply Finset.sum_congr rfl
  intro α hα
  ring

lemma phaseTwisted_moment_pointwise
    (p B Q h s k d : ℕ) [Fact p.Prime]
    (γ : Coeff) (φ : Fin k → Polynomial ℤ) (ψ : Fin d → Polynomial ℤ)
    (ξ : ℤ) (α : Fin k → ZMod (p ^ B)) (β : Fin d → ZMod (p ^ Q))
    (hm : residueMassSq p h γ ξ ≠ 0) :
    ((‖normalizedResidueSum p Q 0 d
        (phaseTwistedTranslatedCoeff p B h k γ φ ξ α) ψ β 0‖ ^
          (2 * s) : ℝ) : ℂ) =
      (((residueMassSq p h γ ξ)⁻¹ ^ s : ℝ) : ℂ) *
        ∑ x : Fin s → (translatedCoeff p h γ ξ).support,
          ∑ y : Fin s → (translatedCoeff p h γ ξ).support,
            (∏ i, translatedCoeff p h γ ξ (x i).1) *
              conj (∏ i, translatedCoeff p h γ ξ (y i).1) *
              ZMod.stdAddChar
                (∑ j, α j * (modularFrequency p B s k
                  (translatedCoeff p h γ ξ) (affineSystem p h k φ ξ) x y) j) *
              ZMod.stdAddChar
                (∑ j, β j * (modularFrequency p Q s d
                  (translatedCoeff p h γ ξ) ψ x y) j) := by
  have ht := normalizedResidueSum_zero_moment p Q s d
    (phaseTwistedTranslatedCoeff p B h k γ φ ξ α) ψ β
    (by rw [phaseTwistedTranslatedCoeff_massSq]; exact hm)
  rw [phaseTwistedTranslatedCoeff_massSq] at ht
  calc
    _ = (((residueMassSq p h γ ξ)⁻¹ ^ s : ℝ) : ℂ) *
        ∑ x : Fin s → (translatedCoeff p h γ ξ).support,
          ∑ y : Fin s → (translatedCoeff p h γ ξ).support,
            (∏ i, phaseTwistedTranslatedCoeff p B h k γ φ ξ α (x i).1) *
              conj (∏ i, phaseTwistedTranslatedCoeff p B h k γ φ ξ α (y i).1) *
              ZMod.stdAddChar
                (∑ j, β j * (modularFrequency p Q s d
                  (translatedCoeff p h γ ξ) ψ x y) j) := by
      rw [ht]
      apply congrArg
      let e := phaseTwistedSupportEquiv p B h k γ φ ξ α
      let E := Equiv.arrowCongr (Equiv.refl (Fin s)) e
      apply Fintype.sum_equiv E
      intro x
      apply Fintype.sum_equiv E
      intro y
      simp only [E, e, Equiv.arrowCongr_apply]
      rfl
    _ = _ := by
      apply congrArg
      apply Finset.sum_congr rfl
      intro x hx
      apply Finset.sum_congr rfl
      intro y hy
      rw [phaseTwistedTranslatedCoeff_product]

lemma padicAverage_two_phase_eq_zero
    (p B Q k d : ℕ) [Fact p.Prime]
    (f g : Fin k → ZMod (p ^ B)) (t : Fin d → ZMod (p ^ Q))
    (β : Fin d → ZMod (p ^ Q))
    (himp : f + g = 0 → t = 0) :
    padicAverage p B k (fun α =>
        ZMod.stdAddChar (∑ j, α j * f j) *
          ZMod.stdAddChar (∑ j, α j * g j) *
            ZMod.stdAddChar (∑ j, β j * t j)) =
      padicAverage p B k (fun α =>
        ZMod.stdAddChar (∑ j, α j * f j) *
          ZMod.stdAddChar (∑ j, α j * g j)) := by
  have hcombine (α : Fin k → ZMod (p ^ B)) :
      ZMod.stdAddChar (∑ j, α j * f j) *
          ZMod.stdAddChar (∑ j, α j * g j) =
        ZMod.stdAddChar (∑ j, α j * (f + g) j) := by
    rw [← ZMod.stdAddChar.map_add_eq_mul]
    apply congrArg
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  simp_rw [hcombine]
  calc
    padicAverage p B k (fun α =>
        ZMod.stdAddChar (∑ j, α j * (f + g) j) *
          ZMod.stdAddChar (∑ j, β j * t j)) =
      ZMod.stdAddChar (∑ j, β j * t j) *
        padicAverage p B k (fun α =>
          ZMod.stdAddChar (∑ j, α j * (f + g) j)) := by
        rw [← padicAverage_smul]
        apply congrArg
        funext α
        ring
    _ = ZMod.stdAddChar (∑ j, β j * t j) *
        (if f + g = 0 then 1 else 0) := by rw [padicAverage_phaseChar]
    _ = if f + g = 0 then 1 else 0 := by
      by_cases hfg : f + g = 0
      · rw [if_pos hfg, himp hfg]
        simp
      · simp [hfg]
    _ = padicAverage p B k (fun α =>
        ZMod.stdAddChar (∑ j, α j * (f + g) j)) := by
      rw [padicAverage_phaseChar]

lemma splitTupleCongruent_of_frequency_add_eq_zero
    (p B a b s t k : ℕ) [Fact p.Prime]
    (γ₁ γ₂ : Coeff) (φ : Fin k → Polynomial ℤ) (ξ η : ℤ)
    (x y : Fin s → (translatedCoeff p a γ₁ ξ).support)
    (v w : Fin t → (translatedCoeff p b γ₂ η).support)
    (hfrequency :
      modularFrequency p B s k (translatedCoeff p a γ₁ ξ)
          (affineSystem p a k φ ξ) x y +
        modularFrequency p B t k (translatedCoeff p b γ₂ η)
          (affineSystem p b k φ η) v w = 0) :
    splitTupleCongruent p B s t k φ
      (fun i => (p ^ a : ℤ) * (x i).1 + ξ)
      (fun i => (p ^ a : ℤ) * (y i).1 + ξ)
      (fun i => (p ^ b : ℤ) * (v i).1 + η)
      (fun i => (p ^ b : ℤ) * (w i).1 + η) := by
  intro j
  have hj := congrFun hfrequency j
  simp only [Pi.add_apply, Pi.zero_apply, modularFrequency] at hj
  simp_rw [polyEvalMod_affineSystem] at hj
  linear_combination hj


lemma padicAverage_phaseTwisted_mixed_eq_zero (p B Q a b R S k d : ℕ) [Fact p.Prime]
    (γ₁ γ₂ : Coeff) (φ : Fin k → Polynomial ℤ) (ψ : Fin d → Polynomial ℤ)
    (ξ η : ℤ) (β : Fin d → ZMod (p ^ Q))
    (hmξ : residueMassSq p a γ₁ ξ ≠ 0)
    (hmη : residueMassSq p b γ₂ η ≠ 0)
    (himp : ∀ (x y : Fin R → ℤ) (v w : Fin S → ℤ),
      splitTupleCongruent p B R S k φ
          (fun i => (p ^ a : ℤ) * x i + ξ)
          (fun i => (p ^ a : ℤ) * y i + ξ)
          (fun i => (p ^ b : ℤ) * v i + η)
          (fun i => (p ^ b : ℤ) * w i + η) →
        tupleCongruent p Q R d ψ x y) :
    padicAverage p B k (fun α =>
        ‖normalizedResidueSum p Q 0 d
          (phaseTwistedTranslatedCoeff p B a k γ₁ φ ξ α) ψ β 0‖ ^ (2 * R) *
        ‖normalizedResidueSum p B 0 k
          (phaseTwistedTranslatedCoeff p B b k γ₂ φ η α) φ 0 0‖ ^ (2 * S)) =
      padicAverage p B k (fun α =>
        ‖normalizedResidueSum p Q 0 d
          (phaseTwistedTranslatedCoeff p B a k γ₁ φ ξ α) ψ 0 0‖ ^ (2 * R) *
        ‖normalizedResidueSum p B 0 k
          (phaseTwistedTranslatedCoeff p B b k γ₂ φ η α) φ 0 0‖ ^ (2 * S)) := by
  apply Complex.ofReal_injective
  rw [ofReal_padicAverage, ofReal_padicAverage]
  simp only [Complex.ofReal_mul]
  simp_rw [phaseTwisted_moment_pointwise p B Q a R k d γ₁ φ ψ ξ _ β hmξ]
  simp_rw [phaseTwisted_moment_pointwise p B Q a R k d γ₁ φ ψ ξ _ 0 hmξ]
  simp_rw [phaseTwisted_moment_pointwise p B B b S k k γ₂ φ φ η _ 0 hmη]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, AddChar.map_zero_eq_one, mul_one]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  simp_rw [padicAverage_sum]
  apply Finset.sum_congr rfl
  intro v hv
  apply Finset.sum_congr rfl
  intro w hw
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  let f := modularFrequency p B R k (translatedCoeff p a γ₁ ξ)
    (affineSystem p a k φ ξ) x y
  let g := modularFrequency p B S k (translatedCoeff p b γ₂ η)
    (affineSystem p b k φ η) v w
  let t := modularFrequency p Q R d (translatedCoeff p a γ₁ ξ) ψ x y
  let C : ℂ :=
    ↑((residueMassSq p a γ₁ ξ)⁻¹ ^ R) *
      ((∏ i, translatedCoeff p a γ₁ ξ (x i).1) *
        conj (∏ i, translatedCoeff p a γ₁ ξ (y i).1)) *
    (↑((residueMassSq p b γ₂ η)⁻¹ ^ S) *
      ((∏ i, translatedCoeff p b γ₂ η (v i).1) *
        conj (∏ i, translatedCoeff p b γ₂ η (w i).1)))
  have hfrequency : f + g = 0 → t = 0 := by
    intro hzero
    rw [modularFrequency_eq_zero_iff_tupleCongruent]
    apply himp
    exact splitTupleCongruent_of_frequency_add_eq_zero
      p B a b R S k γ₁ γ₂ φ ξ η x y v w hzero
  have hleft :
      (fun α : Fin k → ZMod (p ^ B) =>
        ↑((residueMassSq p a γ₁ ξ)⁻¹ ^ R) *
            ((∏ i, translatedCoeff p a γ₁ ξ (x i).1) *
                  conj (∏ i, translatedCoeff p a γ₁ ξ (y i).1) *
                ZMod.stdAddChar (∑ j, α j * f j) *
              ZMod.stdAddChar (∑ j, β j * t j)) *
          (↑((residueMassSq p b γ₂ η)⁻¹ ^ S) *
            ((∏ i, translatedCoeff p b γ₂ η (v i).1) *
                conj (∏ i, translatedCoeff p b γ₂ η (w i).1) *
              ZMod.stdAddChar (∑ j, α j * g j)))) =
        (fun α => C * (ZMod.stdAddChar (∑ j, α j * f j) *
          ZMod.stdAddChar (∑ j, α j * g j) *
          ZMod.stdAddChar (∑ j, β j * t j))) := by
    funext α
    dsimp [C]
    ring
  have hright :
      (fun α : Fin k → ZMod (p ^ B) =>
        ↑((residueMassSq p a γ₁ ξ)⁻¹ ^ R) *
            ((∏ i, translatedCoeff p a γ₁ ξ (x i).1) *
                conj (∏ i, translatedCoeff p a γ₁ ξ (y i).1) *
              ZMod.stdAddChar (∑ j, α j * f j)) *
          (↑((residueMassSq p b γ₂ η)⁻¹ ^ S) *
            ((∏ i, translatedCoeff p b γ₂ η (v i).1) *
                conj (∏ i, translatedCoeff p b γ₂ η (w i).1) *
              ZMod.stdAddChar (∑ j, α j * g j)))) =
        (fun α => C * (ZMod.stdAddChar (∑ j, α j * f j) *
          ZMod.stdAddChar (∑ j, α j * g j))) := by
    funext α
    dsimp [C]
    ring
  rw [hleft, hright, padicAverage_smul, padicAverage_smul]
  apply congrArg
  exact padicAverage_two_phase_eq_zero p B Q k d f g t β hfrequency

lemma weighted_padicAverage_phaseTwisted_mixed_refined (p B Q a t b R S k d : ℕ) [Fact p.Prime]
    (γ₁ γ₂ : Coeff) (φ : Fin k → Polynomial ℤ) (ψ : Fin d → Polynomial ℤ)
    (ξ η : ℤ) (ζ : ZMod (p ^ t)) (hS : 0 < S)
    (himp : ∀ (x y : Fin R → ℤ) (v w : Fin S → ℤ),
      splitTupleCongruent p B R S k φ
          (fun i => (p ^ a : ℤ) * x i + ξ)
          (fun i => (p ^ a : ℤ) * y i + ξ)
          (fun i => (p ^ b : ℤ) * v i + η)
          (fun i => (p ^ b : ℤ) * w i + η) →
        tupleCongruent p Q R d ψ x y) :
    residueMassSq p (a + t) γ₁ (refinedResidue p a t ξ ζ) *
        padicAverage p B k (fun α =>
          localFiberMean p Q t R d
              (phaseTwistedTranslatedCoeff p B a k γ₁ φ ξ α) ψ ζ *
            ‖normalizedResidueSum p B b k γ₂ φ α η‖ ^ (2 * S)) =
      residueMassSq p (a + t) γ₁ (refinedResidue p a t ξ ζ) *
        padicAverage p B k (fun α =>
          ‖normalizedResidueSum p B (a + t) k γ₁ φ α
              (refinedResidue p a t ξ ζ)‖ ^ (2 * R) *
            ‖normalizedResidueSum p B b k γ₂ φ α η‖ ^ (2 * S)) := by
  let weight := residueMassSq p (a + t) γ₁ (refinedResidue p a t ξ ζ)
  by_cases hweight : weight = 0
  · simp [weight, hweight]
  by_cases hmη : residueMassSq p b γ₂ η = 0
  · simp [normalizedResidueSum, hmη, hS.ne']
  let γslice := residueSlice p (a + t) γ₁ (refinedResidue p a t ξ ζ)
  have hslice : residueMassSq p a γslice ξ = weight := by
    exact residueMassSq_residueSlice_of_refines p a (a + t)
      (Nat.le_add_right a t) γ₁ (ξ : ZMod (p ^ a))
        (refinedResidue p a t ξ ζ) (refinedResidue_reduces p a t ξ ζ)
  have hslice_ne : residueMassSq p a γslice ξ ≠ 0 := by
    rw [hslice]
    exact hweight
  have hmη_ne : residueMassSq p b γ₂ η ≠ 0 := hmη
  change weight * _ = weight * _
  apply congrArg
  simp only [localFiberMean]
  calc
    padicAverage p B k (fun α =>
        padicAverage p Q d (fun β =>
          ‖normalizedResidueSum p Q t d
            (phaseTwistedTranslatedCoeff p B a k γ₁ φ ξ α) ψ β ζ‖ ^ (2 * R)) *
          ‖normalizedResidueSum p B b k γ₂ φ α η‖ ^ (2 * S)) =
      padicAverage p Q d (fun β => padicAverage p B k (fun α =>
          ‖normalizedResidueSum p Q t d
            (phaseTwistedTranslatedCoeff p B a k γ₁ φ ξ α) ψ β ζ‖ ^ (2 * R) *
          ‖normalizedResidueSum p B b k γ₂ φ α η‖ ^ (2 * S))) := by
        rw [show (fun α =>
            padicAverage p Q d (fun β =>
              ‖normalizedResidueSum p Q t d
                (phaseTwistedTranslatedCoeff p B a k γ₁ φ ξ α) ψ β ζ‖ ^ (2 * R)) *
              ‖normalizedResidueSum p B b k γ₂ φ α η‖ ^ (2 * S)) =
          (fun α => padicAverage p Q d (fun β =>
              ‖normalizedResidueSum p Q t d
                (phaseTwistedTranslatedCoeff p B a k γ₁ φ ξ α) ψ β ζ‖ ^ (2 * R) *
              ‖normalizedResidueSum p B b k γ₂ φ α η‖ ^ (2 * S))) by
            funext α
            calc
              padicAverage p Q d (fun β =>
                  ‖normalizedResidueSum p Q t d
                    (phaseTwistedTranslatedCoeff p B a k γ₁ φ ξ α) ψ β ζ‖ ^
                      (2 * R)) *
                  ‖normalizedResidueSum p B b k γ₂ φ α η‖ ^ (2 * S) =
                ‖normalizedResidueSum p B b k γ₂ φ α η‖ ^ (2 * S) *
                  padicAverage p Q d (fun β =>
                    ‖normalizedResidueSum p Q t d
                      (phaseTwistedTranslatedCoeff p B a k γ₁ φ ξ α) ψ β ζ‖ ^
                        (2 * R)) := by ring
              _ = padicAverage p Q d (fun β =>
                  ‖normalizedResidueSum p B b k γ₂ φ α η‖ ^ (2 * S) *
                    ‖normalizedResidueSum p Q t d
                      (phaseTwistedTranslatedCoeff p B a k γ₁ φ ξ α) ψ β ζ‖ ^
                        (2 * R)) := by rw [padicAverage_smul]
              _ = _ := by apply congrArg; funext β; ring]
        exact padicAverage_comm_between p B Q k d _
    _ = padicAverage p Q d (fun _β => padicAverage p B k (fun α =>
          ‖normalizedResidueSum p Q t d
            (phaseTwistedTranslatedCoeff p B a k γ₁ φ ξ α) ψ 0 ζ‖ ^ (2 * R) *
          ‖normalizedResidueSum p B b k γ₂ φ α η‖ ^ (2 * S))) := by
      apply congrArg
      funext β
      convert padicAverage_phaseTwisted_mixed_eq_zero p B Q a b R S k d
        γslice γ₂ φ ψ ξ η β hslice_ne hmη_ne himp using 1
      · apply congrArg
        funext α
        rw [normalizedResidueSum_phaseTwisted_refined_between,
          normalizedResidueSum_twisted_zero_between]
      · apply congrArg
        funext α
        rw [normalizedResidueSum_phaseTwisted_refined_between,
          normalizedResidueSum_twisted_zero_between]
        rw [normalizedResidueSum_twisted_zero_between]
    _ = padicAverage p B k (fun α =>
          ‖normalizedResidueSum p Q t d
            (phaseTwistedTranslatedCoeff p B a k γ₁ φ ξ α) ψ 0 ζ‖ ^ (2 * R) *
          ‖normalizedResidueSum p B b k γ₂ φ α η‖ ^ (2 * S)) := by
      rw [padicAverage_const]
    _ = padicAverage p B k (fun α =>
          ‖normalizedResidueSum p B (a + t) k γ₁ φ α
              (refinedResidue p a t ξ ζ)‖ ^ (2 * R) *
            ‖normalizedResidueSum p B b k γ₂ φ α η‖ ^ (2 * S)) := by
      apply congrArg
      funext α
      rw [normalizedResidueSum_phaseTwisted_refined_zero_between]

lemma le_nestedScale (k r a b : ℕ) (hr : 1 ≤ r)
    (hab : r * a ≤ (k - r + 1) * b) :
    a ≤ nestedScale k r b := by
  apply_mod_cast (show (a : ℝ) ≤ (nestedScale k r b : ℕ) from ?_)
  apply (le_trans ?_ (Nat.le_ceil _))
  apply (le_div_iff₀ (show (0 : ℝ) < r by positivity)).2
  exact_mod_cast (show a * r ≤ (k - r + 1) * b by simpa [Nat.mul_comm] using hab)

lemma nestedScale_sub_le_of_reducedDepth_le
    (k r a b γ ν : ℕ) (hr : 1 ≤ r) (hrk : r ≤ k)
    (hab : r * a ≤ (k - r + 1) * b) (hγ : γ < ν)
    (hdepth : nestedReducedDepth k r a b γ ≤ ν) :
    nestedScale k r b - a ≤ 1 + k * ν / r := by
  let n := (k - r + 1) * b
  let d := n - r * a
  have hda : d + r * a = n := Nat.sub_add_cancel hab
  have hd : d ≤ k * ν := by
    by_cases hγd : (k - r) * γ ≤ d
    · have hcancel : d - (k - r) * γ + (k - r) * γ = d :=
        Nat.sub_add_cancel hγd
      have hsmall : d - (k - r) * γ ≤ ν := by
        simpa [nestedReducedDepth, n, d] using hdepth
      have hmul : (k - r) * γ ≤ (k - r) * ν :=
        Nat.mul_le_mul_left (k - r) hγ.le
      calc
        d = (d - (k - r) * γ) + (k - r) * γ := hcancel.symm
        _ ≤ ν + (k - r) * ν := Nat.add_le_add hsmall hmul
        _ = (k - r + 1) * ν := by ring
        _ ≤ k * ν := Nat.mul_le_mul_right ν (by omega)
    · have hdγ : d < (k - r) * γ := Nat.lt_of_not_ge hγd
      have hmul : (k - r) * γ ≤ (k - r) * ν :=
        Nat.mul_le_mul_left (k - r) hγ.le
      have hkr : k - r ≤ k := Nat.sub_le _ _
      exact hdγ.le.trans (hmul.trans (Nat.mul_le_mul_right ν hkr))
  have hdivmod := Nat.div_add_mod (k * ν) r
  have hmod := Nat.mod_lt (k * ν) (by omega : 0 < r)
  have hstrict : k * ν < (1 + k * ν / r) * r := by
    calc
      k * ν = r * (k * ν / r) + (k * ν) % r := hdivmod.symm
      _ < r * (k * ν / r) + r := Nat.add_lt_add_left hmod _
      _ = (1 + k * ν / r) * r := by ring
  have hn : n ≤ (1 + k * ν / r + a) * r := by
    rw [← hda]
    nlinarith
  rw [Nat.sub_le_iff_le_add]
  apply Nat.ceil_le.mpr
  apply (div_le_iff₀ (show (0 : ℝ) < r by positivity)).2
  exact_mod_cast hn

private lemma extraction_reduceResidue_trans (p ν a b : ℕ) [Fact p.Prime]
    (hνa : ν ≤ a) (hab : a ≤ b) (ζ : ZMod (p ^ b)) :
    reduceResidue p ν b (hνa.trans hab) ζ =
      reduceResidue p ν a hνa (reduceResidue p a b hab ζ) := by
  unfold reduceResidue
  rw [← RingHom.comp_apply, ZMod.castHom_comp]

private lemma extraction_reduceResidue_eq_val (p ν a : ℕ) [Fact p.Prime]
    (hνa : ν ≤ a) (ξ : ZMod (p ^ a)) :
    reduceResidue p ν a hνa ξ = ((ξ.val : ℕ) : ZMod (p ^ ν)) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val ξ]
  simp [reduceResidue]

lemma sum_refinementFiber_trans
    (p a b c : ℕ) [Fact p.Prime] (hab : a ≤ b) (hbc : b ≤ c)
    (ξ : ZMod (p ^ a)) (F : ZMod (p ^ c) → ℝ) :
    ∑ ζ ∈ refinementFiber p a b hab ξ,
        ∑ ω ∈ refinementFiber p b c hbc ζ, F ω =
      ∑ ω ∈ refinementFiber p a c (hab.trans hbc) ξ, F ω := by
  unfold refinementFiber
  simp_rw [Finset.sum_filter]
  calc
    (∑ ζ, if reduceResidue p a b hab ζ = ξ then
        ∑ ω, if reduceResidue p b c hbc ω = ζ then F ω else 0 else 0) =
      ∑ ζ, ∑ ω, if reduceResidue p a b hab ζ = ξ then
        if reduceResidue p b c hbc ω = ζ then F ω else 0 else 0 := by
          apply Finset.sum_congr rfl
          intro ζ hζ
          split <;> simp_all
    _ = ∑ ω, if reduceResidue p a c (hab.trans hbc) ω = ξ then F ω else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro ω hω
      by_cases hreduce : reduceResidue p a c (hab.trans hbc) ω = ξ
      · rw [if_pos hreduce]
        have htrans : reduceResidue p a b hab (reduceResidue p b c hbc ω) = ξ := by
          rw [← extraction_reduceResidue_trans p a b c hab hbc]
          exact hreduce
        calc
          (∑ ζ, if reduceResidue p a b hab ζ = ξ then
              if reduceResidue p b c hbc ω = ζ then F ω else 0 else 0) =
            ∑ ζ, if reduceResidue p b c hbc ω = ζ then
              if reduceResidue p a b hab ζ = ξ then F ω else 0 else 0 := by
                apply Finset.sum_congr rfl
                intro ζ hζ
                split_ifs <;> simp_all
          _ = F ω := by simp [htrans]
      · rw [if_neg hreduce]
        apply Finset.sum_eq_zero
        intro ζ hζ
        split
        · rename_i hζξ
          split
          · rename_i hωζ
            exfalso
            apply hreduce
            calc
              reduceResidue p a c (hab.trans hbc) ω =
                  reduceResidue p a b hab (reduceResidue p b c hbc ω) :=
                extraction_reduceResidue_trans p a b c hab hbc ω
              _ = reduceResidue p a b hab ζ := by rw [hωζ]
              _ = ξ := hζξ
          · rfl
        · rfl

lemma extraction_refinement_separated (p ν a a' b : ℕ) [Fact p.Prime]
    (hνa : ν ≤ a) (haa' : a ≤ a')
    (ξ : ZMod (p ^ a)) (η : ZMod (p ^ b))
    (hξη : ((ξ.val : ℕ) : ZMod (p ^ ν)) ≠
      ((η.val : ℕ) : ZMod (p ^ ν)))
    (ζ : ZMod (p ^ a')) (hζ : ζ ∈ refinementFiber p a a' haa' ξ) :
    ((ζ.val : ℕ) : ZMod (p ^ ν)) ≠
      ((η.val : ℕ) : ZMod (p ^ ν)) := by
  intro hζη
  have hζred : reduceResidue p a a' haa' ζ = ξ := (Finset.mem_filter.mp hζ).2
  apply hξη
  rw [← extraction_reduceResidue_eq_val p ν a hνa ξ, ← hζred,
    ← extraction_reduceResidue_trans p ν a a' hνa haa',
    extraction_reduceResidue_eq_val p ν a' (hνa.trans haa')]
  exact hζη

private lemma extraction_padicAverage_finset_sum
    (p B k : ℕ) [Fact p.Prime] {ι : Type*} (s : Finset ι)
    (F : ι → (Fin k → ZMod (p ^ B)) → ℝ) :
    padicAverage p B k (fun α => ∑ i ∈ s, F i α) =
      ∑ i ∈ s, padicAverage p B k (F i) := by
  unfold padicAverage
  rw [Finset.sum_comm, Finset.sum_div]

private lemma mixed_first_integrand_refine
    (p B a a' b R E k : ℕ) [Fact p.Prime] (haa' : a ≤ a')
    (γ : Coeff) (φ : Fin k → Polynomial ℤ)
    (α : Fin k → ZMod (p ^ B)) (ξ : ZMod (p ^ a)) (η : ZMod (p ^ b)) :
    residueMassSq p a γ ξ * residueMassSq p b γ η *
        (‖normalizedResidueSum p B a k γ φ α ξ‖ ^ (2 * R) *
          ‖normalizedResidueSum p B b k γ φ α η‖ ^
            E) ≤
      ((p : ℝ) ^ (a' - a)) ^ R *
        ∑ ζ ∈ refinementFiber p a a' haa' ξ,
          residueMassSq p a' γ ζ * residueMassSq p b γ η *
            (‖normalizedResidueSum p B a' k γ φ α ζ‖ ^ (2 * R) *
              ‖normalizedResidueSum p B b k γ φ α η‖ ^
                E) := by
  let first : ℝ := residueMassSq p a γ ξ *
    ‖normalizedResidueSum p B a k γ φ α ξ‖ ^ (2 * R)
  let second : ℝ := residueMassSq p b γ η *
    ‖normalizedResidueSum p B b k γ φ α η‖ ^
      E
  let refined : ZMod (p ^ a') → ℝ := fun ζ =>
    residueMassSq p a' γ ζ *
      ‖normalizedResidueSum p B a' k γ φ α ζ‖ ^ (2 * R)
  have hfirst : first ≤ ((p : ℝ) ^ (a' - a)) ^ R *
      ∑ ζ ∈ refinementFiber p a a' haa' ξ, refined ζ := by
    simpa [first, refined] using
      normalizedResidueSum_refine p B a a' R k haa' γ φ α ξ
  have hsecond : 0 ≤ second := mul_nonneg (residueMassSq_nonneg p b γ η)
    (pow_nonneg (norm_nonneg _) _)
  have hmul := mul_le_mul_of_nonneg_right hfirst hsecond
  calc
    _ = first * second := by dsimp [first, second]; ring
    _ ≤ (((p : ℝ) ^ (a' - a)) ^ R *
        ∑ ζ ∈ refinementFiber p a a' haa' ξ, refined ζ) * second := hmul
    _ = _ := by
      rw [mul_assoc, Finset.sum_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro ζ hζ
      dsimp [refined, second]
      ring

lemma mixed_first_average_refine
    (p B a a' b R E k : ℕ) [Fact p.Prime] (haa' : a ≤ a')
    (γ : Coeff) (φ : Fin k → Polynomial ℤ)
    (ξ : ZMod (p ^ a)) (η : ZMod (p ^ b)) :
    residueMassSq p a γ ξ * residueMassSq p b γ η *
        padicAverage p B k (fun α =>
          ‖normalizedResidueSum p B a k γ φ α ξ‖ ^ (2 * R) *
            ‖normalizedResidueSum p B b k γ φ α η‖ ^
              E) ≤
      ((p : ℝ) ^ (a' - a)) ^ R *
        ∑ ζ ∈ refinementFiber p a a' haa' ξ,
          residueMassSq p a' γ ζ * residueMassSq p b γ η *
            padicAverage p B k (fun α =>
              ‖normalizedResidueSum p B a' k γ φ α ζ‖ ^
                  (2 * R) *
                ‖normalizedResidueSum p B b k γ φ α η‖ ^
                  E) := by
  calc
    _ = padicAverage p B k (fun α =>
        residueMassSq p a γ ξ * residueMassSq p b γ η *
          (‖normalizedResidueSum p B a k γ φ α ξ‖ ^ (2 * R) *
            ‖normalizedResidueSum p B b k γ φ α η‖ ^
              E)) := by rw [padicAverage_smul]
    _ ≤ padicAverage p B k (fun α =>
        ((p : ℝ) ^ (a' - a)) ^ R *
          ∑ ζ ∈ refinementFiber p a a' haa' ξ,
            residueMassSq p a' γ ζ * residueMassSq p b γ η *
              (‖normalizedResidueSum p B a' k γ φ α ζ‖ ^
                  (2 * R) *
                ‖normalizedResidueSum p B b k γ φ α η‖ ^
                  E)) := by
      apply padicAverage_mono
      intro α
      exact mixed_first_integrand_refine p B a a' b R E k haa' γ φ α ξ η
    _ = _ := by
      rw [padicAverage_smul]
      congr 1
      rw [extraction_padicAverage_finset_sum]
      apply Finset.sum_congr rfl
      intro ζ hζ
      rw [show (fun α =>
          residueMassSq p a' γ ζ * residueMassSq p b γ η *
            (‖normalizedResidueSum p B a' k γ φ α ζ‖ ^
                (2 * R) *
              ‖normalizedResidueSum p B b k γ φ α η‖ ^
                E)) =
          (fun α => (residueMassSq p a' γ ζ * residueMassSq p b γ η) *
            (‖normalizedResidueSum p B a' k γ φ α ζ‖ ^
                (2 * R) *
              ‖normalizedResidueSum p B b k γ φ α η‖ ^
                E)) by rfl]
      rw [padicAverage_smul]

lemma translated_pair_long_extraction (p B Q a H a' b R S k d : ℕ) [Fact p.Prime]
    (γ : Coeff) (φ : Fin k → Polynomial ℤ) (ψ : Fin d → Polynomial ℤ)
    (ξ η : ℤ) (A : ℝ) (hA : 0 ≤ A) (hS : 0 < S)
    (haaH : a + H ≤ a')
    (himp : ∀ (x y : Fin R → ℤ) (v w : Fin S → ℤ),
      splitTupleCongruent p B R S k φ
          (fun i => (p ^ a : ℤ) * x i + ξ)
          (fun i => (p ^ a : ℤ) * y i + ξ)
          (fun i => (p ^ b : ℤ) * v i + η)
          (fun i => (p ^ b : ℤ) * w i + η) →
        tupleCongruent p Q R d ψ x y)
    (hpoint : ∀ α : Fin k → ZMod (p ^ B),
      U p Q R d (phaseTwistedTranslatedCoeff p B a k γ φ ξ α) ψ ≤
        A * Ures p Q H R d
          (phaseTwistedTranslatedCoeff p B a k γ φ ξ α) ψ) :
    residueMassSq p a γ ξ * residueMassSq p b γ η *
        padicAverage p B k (fun α =>
          ‖normalizedResidueSum p B a k γ φ α ξ‖ ^ (2 * R) *
            ‖normalizedResidueSum p B b k γ φ α η‖ ^ (2 * S)) ≤
      A * ((p : ℝ) ^ (a' - (a + H))) ^ R *
        ∑ ζ ∈ refinementFiber p a a' (Nat.le_trans (Nat.le_add_right a H) haaH)
            (ξ : ZMod (p ^ a)),
          residueMassSq p a' γ ζ * residueMassSq p b γ η *
            padicAverage p B k (fun α =>
              ‖normalizedResidueSum p B a' k γ φ α ζ‖ ^ (2 * R) *
                ‖normalizedResidueSum p B b k γ φ α η‖ ^ (2 * S)) := by
  by_cases hmξ : residueMassSq p a γ ξ = 0
  · simp only [hmξ, zero_mul]
    exact mul_nonneg
      (mul_nonneg hA (pow_nonneg (pow_nonneg (Nat.cast_nonneg p) _) _))
      (Finset.sum_nonneg fun ζ _ =>
        mul_nonneg
          (mul_nonneg (residueMassSq_nonneg p a' γ ζ)
            (residueMassSq_nonneg p b γ η))
          (padicAverage_nonneg p B k
            (fun α =>
              ‖normalizedResidueSum p B a' k γ φ α ζ‖ ^ (2 * R) *
                ‖normalizedResidueSum p B b k γ φ α η‖ ^ (2 * S))
            (fun α => mul_nonneg (pow_nonneg (norm_nonneg _) _)
              (pow_nonneg (norm_nonneg _) _))))
  by_cases hmη : residueMassSq p b γ η = 0
  · simp [normalizedResidueSum, hmη, hS.ne']
  have hphase :
      padicAverage p B k (fun α =>
          ‖normalizedResidueSum p B a k γ φ α ξ‖ ^ (2 * R) *
            ‖normalizedResidueSum p B b k γ φ α η‖ ^ (2 * S)) =
        padicAverage p B k (fun α =>
          U p Q R d (phaseTwistedTranslatedCoeff p B a k γ φ ξ α) ψ *
            ‖normalizedResidueSum p B b k γ φ α η‖ ^ (2 * S)) := by
    calc
      _ = padicAverage p B k (fun α =>
          ‖normalizedResidueSum p Q 0 d
            (phaseTwistedTranslatedCoeff p B a k γ φ ξ α) ψ 0 0‖ ^ (2 * R) *
          ‖normalizedResidueSum p B 0 k
            (phaseTwistedTranslatedCoeff p B b k γ φ η α) φ 0 0‖ ^ (2 * S)) := by
          apply congrArg
          funext α
          rw [normalizedResidueSum_twisted_zero_between,
            normalizedResidueSum_twisted_zero_between]
      _ = padicAverage p Q d (fun _β => padicAverage p B k (fun α =>
          ‖normalizedResidueSum p Q 0 d
            (phaseTwistedTranslatedCoeff p B a k γ φ ξ α) ψ 0 0‖ ^ (2 * R) *
          ‖normalizedResidueSum p B 0 k
            (phaseTwistedTranslatedCoeff p B b k γ φ η α) φ 0 0‖ ^ (2 * S))) := by
          rw [padicAverage_const]
      _ = padicAverage p Q d (fun β => padicAverage p B k (fun α =>
          ‖normalizedResidueSum p Q 0 d
            (phaseTwistedTranslatedCoeff p B a k γ φ ξ α) ψ β 0‖ ^ (2 * R) *
          ‖normalizedResidueSum p B 0 k
            (phaseTwistedTranslatedCoeff p B b k γ φ η α) φ 0 0‖ ^ (2 * S))) := by
          apply congrArg
          funext β
          exact (padicAverage_phaseTwisted_mixed_eq_zero p B Q a b R S k d
            γ γ φ ψ ξ η β hmξ hmη himp).symm
      _ = padicAverage p B k (fun α => padicAverage p Q d (fun β =>
          ‖normalizedResidueSum p Q 0 d
            (phaseTwistedTranslatedCoeff p B a k γ φ ξ α) ψ β 0‖ ^ (2 * R) *
          ‖normalizedResidueSum p B 0 k
            (phaseTwistedTranslatedCoeff p B b k γ φ η α) φ 0 0‖ ^ (2 * S))) := by
          rw [← padicAverage_comm_between]
      _ = _ := by
          apply congrArg
          funext α
          rw [U]
          rw [show (fun β =>
              ‖normalizedResidueSum p Q 0 d
                (phaseTwistedTranslatedCoeff p B a k γ φ ξ α) ψ β 0‖ ^ (2 * R) *
              ‖normalizedResidueSum p B 0 k
                (phaseTwistedTranslatedCoeff p B b k γ φ η α) φ 0 0‖ ^ (2 * S)) =
            (fun β =>
              ‖normalizedResidueSum p B 0 k
                (phaseTwistedTranslatedCoeff p B b k γ φ η α) φ 0 0‖ ^ (2 * S) *
              ‖normalizedResidueSum p Q 0 d
                (phaseTwistedTranslatedCoeff p B a k γ φ ξ α) ψ β 0‖ ^ (2 * R)) by
              funext β; ring]
          rw [padicAverage_smul]
          rw [normalizedResidueSum_twisted_zero_between]
          ring
  rw [hphase]
  have hUmean :
      padicAverage p B k (fun α =>
          U p Q R d (phaseTwistedTranslatedCoeff p B a k γ φ ξ α) ψ *
            ‖normalizedResidueSum p B b k γ φ α η‖ ^ (2 * S)) ≤
        A * padicAverage p B k (fun α =>
          Ures p Q H R d (phaseTwistedTranslatedCoeff p B a k γ φ ξ α) ψ *
            ‖normalizedResidueSum p B b k γ φ α η‖ ^ (2 * S)) := by
    calc
      _ ≤ padicAverage p B k (fun α =>
          (A * Ures p Q H R d
              (phaseTwistedTranslatedCoeff p B a k γ φ ξ α) ψ) *
            ‖normalizedResidueSum p B b k γ φ α η‖ ^ (2 * S)) := by
        apply padicAverage_mono
        intro α
        exact mul_le_mul_of_nonneg_right (hpoint α)
          (pow_nonneg (norm_nonneg _) _)
      _ = _ := by
        rw [← padicAverage_smul]
        congr 1
        funext α
        ring
  have hmassCoeff (α : Fin k → ZMod (p ^ B)) :
      massSq (phaseTwistedTranslatedCoeff p B a k γ φ ξ α) =
        residueMassSq p a γ ξ :=
    phaseTwistedTranslatedCoeff_massSq p B a k γ φ ξ α
  have hUres (α : Fin k → ZMod (p ^ B)) :
      Ures p Q H R d (phaseTwistedTranslatedCoeff p B a k γ φ ξ α) ψ =
        (residueMassSq p a γ ξ)⁻¹ *
          ∑ ζ : ZMod (p ^ H),
            residueMassSq p (a + H) γ (refinedResidue p a H ξ ζ) *
              localFiberMean p Q H R d
                (phaseTwistedTranslatedCoeff p B a k γ φ ξ α) ψ ζ := by
    rw [Ures, if_neg (by rw [hmassCoeff]; exact hmξ), hmassCoeff α]
    congr 1
    apply Finset.sum_congr rfl
    intro ζ hζ
    rw [phaseTwistedTranslatedCoeff_residueMassSq,
      translatedCoeff_refinedResidue_massSq]
    rfl
  have hmassUres :
      residueMassSq p a γ ξ *
          padicAverage p B k (fun α =>
            Ures p Q H R d (phaseTwistedTranslatedCoeff p B a k γ φ ξ α) ψ *
              ‖normalizedResidueSum p B b k γ φ α η‖ ^ (2 * S)) =
        ∑ ζ : ZMod (p ^ H),
          residueMassSq p (a + H) γ (refinedResidue p a H ξ ζ) *
            padicAverage p B k (fun α =>
              localFiberMean p Q H R d
                  (phaseTwistedTranslatedCoeff p B a k γ φ ξ α) ψ ζ *
                ‖normalizedResidueSum p B b k γ φ α η‖ ^ (2 * S)) := by
    simp_rw [hUres]
    rw [show (fun α =>
        ((residueMassSq p a γ ξ)⁻¹ *
          ∑ ζ : ZMod (p ^ H),
            residueMassSq p (a + H) γ (refinedResidue p a H ξ ζ) *
              localFiberMean p Q H R d
                (phaseTwistedTranslatedCoeff p B a k γ φ ξ α) ψ ζ) *
          ‖normalizedResidueSum p B b k γ φ α η‖ ^ (2 * S)) =
      (fun α => (residueMassSq p a γ ξ)⁻¹ *
        ∑ ζ : ZMod (p ^ H),
          residueMassSq p (a + H) γ (refinedResidue p a H ξ ζ) *
            (localFiberMean p Q H R d
                (phaseTwistedTranslatedCoeff p B a k γ φ ξ α) ψ ζ *
              ‖normalizedResidueSum p B b k γ φ α η‖ ^ (2 * S))) by
        funext α
        rw [mul_assoc, Finset.sum_mul]
        congr 1
        apply Finset.sum_congr rfl
        intro ζ hζ
        ring]
    rw [padicAverage_smul, padicAverage_sum]
    rw [← mul_assoc, mul_inv_cancel₀ hmξ, one_mul]
    apply Finset.sum_congr rfl
    intro ζ hζ
    rw [← padicAverage_smul]
  have hmassRefined :
      residueMassSq p a γ ξ *
          padicAverage p B k (fun α =>
            Ures p Q H R d (phaseTwistedTranslatedCoeff p B a k γ φ ξ α) ψ *
              ‖normalizedResidueSum p B b k γ φ α η‖ ^ (2 * S)) =
        ∑ ζ : ZMod (p ^ H),
          residueMassSq p (a + H) γ (refinedResidue p a H ξ ζ) *
            padicAverage p B k (fun α =>
              ‖normalizedResidueSum p B (a + H) k γ φ α
                  (refinedResidue p a H ξ ζ)‖ ^ (2 * R) *
                ‖normalizedResidueSum p B b k γ φ α η‖ ^ (2 * S)) := by
    rw [hmassUres]
    apply Finset.sum_congr rfl
    intro ζ hζ
    exact weighted_padicAverage_phaseTwisted_mixed_refined
      p B Q a H b R S k d γ γ φ ψ ξ η ζ hS himp
  let hab : a ≤ a + H := Nat.le_add_right a H
  let htop : a ≤ a' := hab.trans haaH
  let F : ZMod (p ^ a') → ℝ := fun ζ =>
    residueMassSq p a' γ ζ * residueMassSq p b γ η *
      padicAverage p B k (fun α =>
        ‖normalizedResidueSum p B a' k γ φ α ζ‖ ^ (2 * R) *
          ‖normalizedResidueSum p B b k γ φ α η‖ ^ (2 * S))
  have hsumRefine :
      ∑ ζ : ZMod (p ^ H),
          residueMassSq p (a + H) γ (refinedResidue p a H ξ ζ) *
            residueMassSq p b γ η *
              padicAverage p B k (fun α =>
                ‖normalizedResidueSum p B (a + H) k γ φ α
                    (refinedResidue p a H ξ ζ)‖ ^ (2 * R) *
                  ‖normalizedResidueSum p B b k γ φ α η‖ ^ (2 * S)) ≤
        ((p : ℝ) ^ (a' - (a + H))) ^ R *
          ∑ ζ ∈ refinementFiber p a a' htop (ξ : ZMod (p ^ a)), F ζ := by
    calc
      _ ≤ ∑ ζ : ZMod (p ^ H),
          ((p : ℝ) ^ (a' - (a + H))) ^ R *
            ∑ ω ∈ refinementFiber p (a + H) a' haaH
                (refinedResidue p a H ξ ζ), F ω := by
        apply Finset.sum_le_sum
        intro ζ hζ
        exact mixed_first_average_refine p B (a + H) a' b R (2 * S) k
          haaH γ φ (refinedResidue p a H ξ ζ) η
      _ = ((p : ℝ) ^ (a' - (a + H))) ^ R *
          ∑ ζ : ZMod (p ^ H),
            ∑ ω ∈ refinementFiber p (a + H) a' haaH
                (refinedResidue p a H ξ ζ), F ω := by
        rw [Finset.mul_sum]
      _ = ((p : ℝ) ^ (a' - (a + H))) ^ R *
          ∑ ζ ∈ refinementFiber p a (a + H) hab (ξ : ZMod (p ^ a)),
            ∑ ω ∈ refinementFiber p (a + H) a' haaH ζ, F ω := by
        congr 1
        have hsum := sum_refinedResidue p a H ξ
          (fun ζ => ∑ ω ∈ refinementFiber p (a + H) a' haaH ζ, F ω)
        simpa [hab] using hsum
      _ = _ := by
        congr 1
        exact sum_refinementFiber_trans p a (a + H) a' hab haaH
          (ξ : ZMod (p ^ a)) F
  calc
    residueMassSq p a γ ξ * residueMassSq p b γ η *
        padicAverage p B k (fun α =>
          U p Q R d (phaseTwistedTranslatedCoeff p B a k γ φ ξ α) ψ *
            ‖normalizedResidueSum p B b k γ φ α η‖ ^ (2 * S)) ≤
      residueMassSq p a γ ξ * residueMassSq p b γ η *
        (A * padicAverage p B k (fun α =>
          Ures p Q H R d (phaseTwistedTranslatedCoeff p B a k γ φ ξ α) ψ *
            ‖normalizedResidueSum p B b k γ φ α η‖ ^ (2 * S))) := by
      exact mul_le_mul_of_nonneg_left hUmean
        (mul_nonneg (residueMassSq_nonneg p a γ ξ)
          (residueMassSq_nonneg p b γ η))
    _ = A * residueMassSq p b γ η *
        (residueMassSq p a γ ξ *
          padicAverage p B k (fun α =>
            Ures p Q H R d (phaseTwistedTranslatedCoeff p B a k γ φ ξ α) ψ *
              ‖normalizedResidueSum p B b k γ φ α η‖ ^ (2 * S))) := by ring
    _ = A * residueMassSq p b γ η *
        ∑ ζ : ZMod (p ^ H),
          residueMassSq p (a + H) γ (refinedResidue p a H ξ ζ) *
            padicAverage p B k (fun α =>
              ‖normalizedResidueSum p B (a + H) k γ φ α
                  (refinedResidue p a H ξ ζ)‖ ^ (2 * R) *
                ‖normalizedResidueSum p B b k γ φ α η‖ ^ (2 * S)) := by
      rw [hmassRefined]
    _ = A * ∑ ζ : ZMod (p ^ H),
        residueMassSq p (a + H) γ (refinedResidue p a H ξ ζ) *
          residueMassSq p b γ η *
            padicAverage p B k (fun α =>
              ‖normalizedResidueSum p B (a + H) k γ φ α
                  (refinedResidue p a H ξ ζ)‖ ^ (2 * R) *
                ‖normalizedResidueSum p B b k γ φ α η‖ ^ (2 * S)) := by
      calc
        A * residueMassSq p b γ η *
            ∑ ζ : ZMod (p ^ H),
              residueMassSq p (a + H) γ (refinedResidue p a H ξ ζ) *
                padicAverage p B k (fun α =>
                  ‖normalizedResidueSum p B (a + H) k γ φ α
                      (refinedResidue p a H ξ ζ)‖ ^ (2 * R) *
                    ‖normalizedResidueSum p B b k γ φ α η‖ ^ (2 * S)) =
          ∑ ζ : ZMod (p ^ H), A * residueMassSq p b γ η *
              (residueMassSq p (a + H) γ (refinedResidue p a H ξ ζ) *
                padicAverage p B k (fun α =>
                  ‖normalizedResidueSum p B (a + H) k γ φ α
                      (refinedResidue p a H ξ ζ)‖ ^ (2 * R) *
                    ‖normalizedResidueSum p B b k γ φ α η‖ ^ (2 * S))) := by
            rw [Finset.mul_sum]
        _ = ∑ ζ : ZMod (p ^ H), A *
              (residueMassSq p (a + H) γ (refinedResidue p a H ξ ζ) *
                residueMassSq p b γ η *
                  padicAverage p B k (fun α =>
                    ‖normalizedResidueSum p B (a + H) k γ φ α
                        (refinedResidue p a H ξ ζ)‖ ^ (2 * R) *
                      ‖normalizedResidueSum p B b k γ φ α η‖ ^ (2 * S))) := by
            apply Finset.sum_congr rfl
            intro ζ hζ
            ring
        _ = _ := by rw [Finset.mul_sum]
    _ ≤ A * (((p : ℝ) ^ (a' - (a + H))) ^ R *
        ∑ ζ ∈ refinementFiber p a a' htop (ξ : ZMod (p ^ a)), F ζ) :=
      mul_le_mul_of_nonneg_left hsumRefine hA
    _ = _ := by
      dsimp [F, htop]
      ring

theorem mixedK_refine_first
    (p B a a' b c ν r K k : ℕ) [Fact p.Prime]
    (hνa : ν ≤ a) (haa' : a ≤ a')
    (γ : Coeff) (φ : Fin k → Polynomial ℤ) :
    mixedK p B a b c ν r K k γ φ ≤
      ((p : ℝ) ^ (a' - a)) ^ triangular r *
        mixedK p B a' b c ν r K k γ φ := by
  by_cases hM : massSq γ = 0
  · simp [mixedK, hM]
  rw [mixedK, if_neg hM, mixedK, if_neg hM]
  let F : ZMod (p ^ a') → ZMod (p ^ b) → ℝ := fun ζ η =>
    if ((ζ.val : ℕ) : ZMod (p ^ ν)) = ((η.val : ℕ) : ZMod (p ^ ν)) then 0
    else residueMassSq p a' γ ζ * residueMassSq p b γ η *
      padicAverage p B k (fun α =>
        ‖normalizedResidueSum p B a' k γ φ α ζ‖ ^ (2 * triangular r) *
          ‖normalizedResidueSum p B b k γ φ α η‖ ^
            (2 * K - 2 * triangular r))
  have hF : ∀ ζ η, 0 ≤ F ζ η := by
    intro ζ η
    dsimp [F]
    split
    · exact le_rfl
    · exact mul_nonneg
        (mul_nonneg (residueMassSq_nonneg p a' γ ζ)
          (residueMassSq_nonneg p b γ η))
        (padicAverage_nonneg p B k _ fun α =>
          mul_nonneg (pow_nonneg (norm_nonneg _) _)
            (pow_nonneg (norm_nonneg _) _))
  have hpair : ∀ ξ : ZMod (p ^ a), ∀ η : ZMod (p ^ b),
      (if ((ξ.val : ℕ) : ZMod (p ^ ν)) = ((η.val : ℕ) : ZMod (p ^ ν))
        then 0
        else residueMassSq p a γ ξ * residueMassSq p b γ η *
          padicAverage p B k (fun α =>
            ‖normalizedResidueSum p B a k γ φ α ξ‖ ^ (2 * triangular r) *
              ‖normalizedResidueSum p B b k γ φ α η‖ ^
                (2 * K - 2 * triangular r))) ≤
        ((p : ℝ) ^ (a' - a)) ^ triangular r *
          ∑ ζ ∈ refinementFiber p a a' haa' ξ, F ζ η := by
    intro ξ η
    by_cases hξη : ((ξ.val : ℕ) : ZMod (p ^ ν)) =
        ((η.val : ℕ) : ZMod (p ^ ν))
    · rw [if_pos hξη]
      exact mul_nonneg (pow_nonneg (pow_nonneg (Nat.cast_nonneg p) _) _)
        (Finset.sum_nonneg fun ζ _ => hF ζ η)
    · rw [if_neg hξη]
      calc
        _ ≤ ((p : ℝ) ^ (a' - a)) ^ triangular r *
            ∑ ζ ∈ refinementFiber p a a' haa' ξ,
              residueMassSq p a' γ ζ * residueMassSq p b γ η *
                padicAverage p B k (fun α =>
                  ‖normalizedResidueSum p B a' k γ φ α ζ‖ ^
                      (2 * triangular r) *
                    ‖normalizedResidueSum p B b k γ φ α η‖ ^
                      (2 * K - 2 * triangular r)) :=
          mixed_first_average_refine p B a a' b (triangular r)
            (2 * K - 2 * triangular r) k haa' γ φ ξ η
        _ = _ := by
          congr 1
          apply Finset.sum_congr rfl
          intro ζ hζ
          rw [show F ζ η =
              residueMassSq p a' γ ζ * residueMassSq p b γ η *
                padicAverage p B k (fun α =>
                  ‖normalizedResidueSum p B a' k γ φ α ζ‖ ^
                      (2 * triangular r) *
                    ‖normalizedResidueSum p B b k γ φ α η‖ ^
                      (2 * K - 2 * triangular r)) by
            simp only [F, if_neg (extraction_refinement_separated
              p ν a a' b hνa haa' ξ η hξη ζ hζ)]]
  have hsum :
      (∑ ξ : ZMod (p ^ a), ∑ η : ZMod (p ^ b),
        if ((ξ.val : ℕ) : ZMod (p ^ ν)) = ((η.val : ℕ) : ZMod (p ^ ν))
        then 0
        else residueMassSq p a γ ξ * residueMassSq p b γ η *
          padicAverage p B k (fun α =>
            ‖normalizedResidueSum p B a k γ φ α ξ‖ ^ (2 * triangular r) *
              ‖normalizedResidueSum p B b k γ φ α η‖ ^
                (2 * K - 2 * triangular r))) ≤
      ((p : ℝ) ^ (a' - a)) ^ triangular r *
        ∑ ζ : ZMod (p ^ a'), ∑ η : ZMod (p ^ b), F ζ η := by
    calc
      _ ≤ ∑ ξ : ZMod (p ^ a), ∑ η : ZMod (p ^ b),
          ((p : ℝ) ^ (a' - a)) ^ triangular r *
            ∑ ζ ∈ refinementFiber p a a' haa' ξ, F ζ η := by
        apply Finset.sum_le_sum
        intro ξ hξ
        apply Finset.sum_le_sum
        intro η hη
        exact hpair ξ η
      _ = ((p : ℝ) ^ (a' - a)) ^ triangular r *
          ∑ ξ : ZMod (p ^ a), ∑ ζ ∈ refinementFiber p a a' haa' ξ,
            ∑ η : ZMod (p ^ b), F ζ η := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro ξ hξ
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
      _ = _ := by
        rw [sum_refinementFibers p a a' haa'
          (fun ζ => ∑ η : ZMod (p ^ b), F ζ η)]
  have hscale : 0 ≤ (massSq γ)⁻¹ ^ 2 := sq_nonneg _
  have hscaled := mul_le_mul_of_nonneg_left hsum hscale
  calc
    (massSq γ)⁻¹ ^ 2 * _ ≤
        (massSq γ)⁻¹ ^ 2 *
          (((p : ℝ) ^ (a' - a)) ^ triangular r *
            ∑ ζ : ZMod (p ^ a'), ∑ η : ZMod (p ^ b), F ζ η) := hscaled
    _ = ((p : ℝ) ^ (a' - a)) ^ triangular r *
        ((massSq γ)⁻¹ ^ 2 *
          ∑ ζ : ZMod (p ^ a'), ∑ η : ZMod (p ^ b), F ζ η) := by ring

theorem mixedK_short_extraction
    (p B a b c ν r K k γval : ℕ) [Fact p.Prime]
    (hνa : ν ≤ a) (hr : 1 ≤ r) (hrk : r ≤ k - 1)
    (hab : r * a ≤ (k - r + 1) * b) (hγ : γval < ν)
    (hdepth : nestedReducedDepth k r a b γval ≤ ν)
    (γ : Coeff) (φ : Fin k → Polynomial ℤ) :
    mixedK p B a b c ν r K k γ φ ≤
      (p : ℝ) ^ (k ^ 2 * ν) *
        mixedK p B (nestedScale k r b) b c ν r K k γ φ := by
  have hν : 0 < ν := by omega
  have haa' : a ≤ nestedScale k r b := le_nestedScale k r a b hr hab
  have hgap : nestedScale k r b - a ≤ 1 + k * ν / r :=
    nestedScale_sub_le_of_reducedDepth_le k r a b γval ν hr
      (hrk.trans (Nat.sub_le _ _)) hab hγ hdepth
  have hcard := nonsingular_fiber_card_le p a (nestedScale k r b) k r ν
    haa' (0 : ZMod (p ^ a)) hr hrk hν hgap
  rw [nestedRefinementFiber_card] at hcard
  have hfactor : ((p : ℝ) ^ (nestedScale k r b - a)) ^ triangular r ≤
      (p : ℝ) ^ (k ^ 2 * ν) := by exact_mod_cast hcard
  have hrefine := mixedK_refine_first p B a (nestedScale k r b) b c ν r K k
    hνa haa' γ φ
  exact hrefine.trans (mul_le_mul_of_nonneg_right hfactor
    (mixedK_nonneg p B (nestedScale k r b) b c ν r K k γ φ))

lemma mixedK_of_pair_refinement
    (p B a a' b c ν r K k : ℕ) [Fact p.Prime]
    (hνa : ν ≤ a) (haa' : a ≤ a') (D : ℝ) (hD : 0 ≤ D)
    (γ : Coeff) (φ : Fin k → Polynomial ℤ)
    (hpair : ∀ (ξ : ZMod (p ^ a)) (η : ZMod (p ^ b)),
      ((ξ.val : ℕ) : ZMod (p ^ ν)) ≠ ((η.val : ℕ) : ZMod (p ^ ν)) →
      residueMassSq p a γ ξ * residueMassSq p b γ η *
          padicAverage p B k (fun α =>
            ‖normalizedResidueSum p B a k γ φ α ξ‖ ^ (2 * triangular r) *
              ‖normalizedResidueSum p B b k γ φ α η‖ ^
                (2 * K - 2 * triangular r)) ≤
        D * ∑ ζ ∈ refinementFiber p a a' haa' ξ,
          residueMassSq p a' γ ζ * residueMassSq p b γ η *
            padicAverage p B k (fun α =>
              ‖normalizedResidueSum p B a' k γ φ α ζ‖ ^ (2 * triangular r) *
                ‖normalizedResidueSum p B b k γ φ α η‖ ^
                  (2 * K - 2 * triangular r))) :
    mixedK p B a b c ν r K k γ φ ≤
      D * mixedK p B a' b c ν r K k γ φ := by
  by_cases hM : massSq γ = 0
  · simp [mixedK, hM]
  rw [mixedK, if_neg hM, mixedK, if_neg hM]
  let F : ZMod (p ^ a') → ZMod (p ^ b) → ℝ := fun ζ η =>
    if ((ζ.val : ℕ) : ZMod (p ^ ν)) = ((η.val : ℕ) : ZMod (p ^ ν)) then 0
    else residueMassSq p a' γ ζ * residueMassSq p b γ η *
      padicAverage p B k (fun α =>
        ‖normalizedResidueSum p B a' k γ φ α ζ‖ ^ (2 * triangular r) *
          ‖normalizedResidueSum p B b k γ φ α η‖ ^
            (2 * K - 2 * triangular r))
  have hF : ∀ ζ η, 0 ≤ F ζ η := by
    intro ζ η
    dsimp [F]
    split
    · exact le_rfl
    · exact mul_nonneg
        (mul_nonneg (residueMassSq_nonneg p a' γ ζ)
          (residueMassSq_nonneg p b γ η))
        (padicAverage_nonneg p B k _ fun α =>
          mul_nonneg (pow_nonneg (norm_nonneg _) _)
            (pow_nonneg (norm_nonneg _) _))
  have hpairs : ∀ ξ : ZMod (p ^ a), ∀ η : ZMod (p ^ b),
      (if ((ξ.val : ℕ) : ZMod (p ^ ν)) = ((η.val : ℕ) : ZMod (p ^ ν))
        then 0
        else residueMassSq p a γ ξ * residueMassSq p b γ η *
          padicAverage p B k (fun α =>
            ‖normalizedResidueSum p B a k γ φ α ξ‖ ^ (2 * triangular r) *
              ‖normalizedResidueSum p B b k γ φ α η‖ ^
                (2 * K - 2 * triangular r))) ≤
        D * ∑ ζ ∈ refinementFiber p a a' haa' ξ, F ζ η := by
    intro ξ η
    by_cases hξη : ((ξ.val : ℕ) : ZMod (p ^ ν)) =
        ((η.val : ℕ) : ZMod (p ^ ν))
    · rw [if_pos hξη]
      exact mul_nonneg hD (Finset.sum_nonneg fun ζ _ => hF ζ η)
    · rw [if_neg hξη]
      refine (hpair ξ η hξη).trans_eq ?_
      congr 1
      apply Finset.sum_congr rfl
      intro ζ hζ
      simp only [F, if_neg (extraction_refinement_separated
        p ν a a' b hνa haa' ξ η hξη ζ hζ)]
  have hsum :
      (∑ ξ : ZMod (p ^ a), ∑ η : ZMod (p ^ b),
        if ((ξ.val : ℕ) : ZMod (p ^ ν)) = ((η.val : ℕ) : ZMod (p ^ ν))
        then 0
        else residueMassSq p a γ ξ * residueMassSq p b γ η *
          padicAverage p B k (fun α =>
            ‖normalizedResidueSum p B a k γ φ α ξ‖ ^ (2 * triangular r) *
              ‖normalizedResidueSum p B b k γ φ α η‖ ^
                (2 * K - 2 * triangular r))) ≤
      D * ∑ ζ : ZMod (p ^ a'), ∑ η : ZMod (p ^ b), F ζ η := by
    calc
      _ ≤ ∑ ξ : ZMod (p ^ a), ∑ η : ZMod (p ^ b),
          D * ∑ ζ ∈ refinementFiber p a a' haa' ξ, F ζ η := by
        apply Finset.sum_le_sum
        intro ξ hξ
        apply Finset.sum_le_sum
        intro η hη
        exact hpairs ξ η
      _ = D * ∑ ξ : ZMod (p ^ a), ∑ ζ ∈ refinementFiber p a a' haa' ξ,
          ∑ η : ZMod (p ^ b), F ζ η := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro ξ hξ
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
      _ = _ := by
        rw [sum_refinementFibers p a a' haa'
          (fun ζ => ∑ η : ZMod (p ^ b), F ζ η)]
  have hscale : 0 ≤ (massSq γ)⁻¹ ^ 2 := sq_nonneg _
  have hscaled := mul_le_mul_of_nonneg_left hsum hscale
  calc
    (massSq γ)⁻¹ ^ 2 * _ ≤
        (massSq γ)⁻¹ ^ 2 *
          (D * ∑ ζ : ZMod (p ^ a'), ∑ η : ZMod (p ^ b), F ζ η) := hscaled
    _ = D * ((massSq γ)⁻¹ ^ 2 *
        ∑ ζ : ZMod (p ^ a'), ∑ η : ZMod (p ^ b), F ζ η) := by ring

lemma nestedHeight_le_nestedScale
    (k r a b γval : ℕ) (hr : 1 ≤ r)
    (hab : r * a ≤ (k - r + 1) * b) :
    a + Nat.ceil ((nestedReducedDepth k r a b γval : ℕ) / (r : ℝ)) ≤
      nestedScale k r b := by
  let M := (k - r + 1) * b
  let Q := nestedReducedDepth k r a b γval
  have hQa : Q ≤ M - r * a := by simp [Q, M, nestedReducedDepth]
  have hcast : (Q : ℝ) / (r : ℝ) ≤ ((M - r * a : ℕ) : ℝ) / (r : ℝ) := by
    exact div_le_div_of_nonneg_right (by exact_mod_cast hQa) (by positivity)
  have hceil : Nat.ceil ((Q : ℝ) / (r : ℝ)) ≤
      Nat.ceil (((M - r * a : ℕ) : ℝ) / (r : ℝ)) := Nat.ceil_mono hcast
  rw [ceil_sub_mul_div M a r hr hab] at hceil
  have ha : a ≤ nestedScale k r b := le_nestedScale k r a b hr hab
  have hceil' : Nat.ceil ((nestedReducedDepth k r a b γval : ℕ) / (r : ℝ)) ≤
      nestedScale k r b - a := by
    simpa [Q, M, nestedScale] using hceil
  omega

theorem nested_congruence_extraction_core
    (p k r : ℕ) [Fact p.Prime] (ε τ : ℝ)
    (hr : 1 ≤ r) (hrk : r ≤ k - 1) (hkp : k < p)
    (hε : 0 < ε) (hτ : 0 < τ)
    (hcritical : CriticalConcentrationFor p r) :
    ∃ C : ℝ, ∃ ν₀ : ℕ, 0 ≤ C ∧
      ∀ (B a b c ν K : ℕ) (γ : Coeff) (φ : Fin k → Polynomial ℤ),
        ν₀ ≤ ν → ν ≤ a → triangular r < K → 0 < c →
        r * a ≤ (k - r + 1) * b → (k - r + 1) * b ≤ B →
        BaseAdmissible p c k γ φ →
        (∀ γval < ν, (k - r) * γval ≤ a) →
        (∀ γval < ν,
          Nat.ceil (τ * nestedReducedDepth k r a b γval) ≤
            a - (k - r) * γval) →
        (∀ γval < ν,
          (p : ℝ) ^ ((nestedReducedDepth k r a b γval : ℕ) * ε) *
              (((p : ℝ) ^
                (nestedScale k r b -
                  (a + Nat.ceil ((nestedReducedDepth k r a b γval : ℕ) /
                    (r : ℝ))))) ^ triangular r) ≤
            (p : ℝ) ^ (k ^ 2 * ν)) →
        mixedK p B a b c ν r K k γ φ ≤
          C * (p : ℝ) ^ (k ^ 2 * ν) *
            mixedK p B (nestedScale k r b) b c ν r K k γ φ := by
  rcases hcritical ε τ hε hτ with ⟨C₀, ν₀, hC₀, hcriticalBound⟩
  let C := max 1 C₀
  refine ⟨C, ν₀, le_trans zero_le_one (le_max_left _ _), ?_⟩
  intro B a b c ν K γ φ hν₀ hνa hRK hc hab hMB hφ hspace hspacing habsorb
  let a' := nestedScale k r b
  have haa' : a ≤ a' := le_nestedScale k r a b hr hab
  have hC₀C : C₀ ≤ C := le_max_right _ _
  have h1C : 1 ≤ C := le_max_left _ _
  have hD : 0 ≤ C * (p : ℝ) ^ (k ^ 2 * ν) :=
    mul_nonneg (le_trans zero_le_one h1C) (pow_nonneg (Nat.cast_nonneg p) _)
  apply mixedK_of_pair_refinement p B a a' b c ν r K k hνa haa'
    (C * (p : ℝ) ^ (k ^ 2 * ν)) hD γ φ
  intro ξ η hξη
  obtain ⟨γval, ω, hγν, hω, hdiff⟩ := exists_exact_padic_order p ν
    (ξ.val : ℤ) (η.val : ℤ) (by
      intro heq
      apply hξη
      exact_mod_cast heq)
  let Q := nestedReducedDepth k r a b γval
  let H := Nat.ceil ((Q : ℕ) / (r : ℝ))
  by_cases hshort : Q ≤ ν
  · have hν : 0 < ν := by omega
    have hgap : a' - a ≤ 1 + k * ν / r := by
      exact nestedScale_sub_le_of_reducedDepth_le k r a b γval ν hr
        (hrk.trans (Nat.sub_le _ _)) hab hγν hshort
    have hcard := nonsingular_fiber_card_le p a a' k r ν haa'
      (0 : ZMod (p ^ a)) hr hrk hν hgap
    rw [nestedRefinementFiber_card] at hcard
    have hfactor : ((p : ℝ) ^ (a' - a)) ^ triangular r ≤
        (p : ℝ) ^ (k ^ 2 * ν) := by exact_mod_cast hcard
    have hrefine := mixed_first_average_refine p B a a' b (triangular r)
      (2 * K - 2 * triangular r) k haa' γ φ ξ η
    refine hrefine.trans (mul_le_mul_of_nonneg_right ?_ ?_)
    · calc
        ((p : ℝ) ^ (a' - a)) ^ triangular r ≤
            (p : ℝ) ^ (k ^ 2 * ν) := hfactor
        _ ≤ C * (p : ℝ) ^ (k ^ 2 * ν) := by
          exact le_mul_of_one_le_left (pow_nonneg (Nat.cast_nonneg p) _) h1C
    · exact Finset.sum_nonneg fun ζ _ =>
        mul_nonneg
          (mul_nonneg (residueMassSq_nonneg p a' γ ζ)
            (residueMassSq_nonneg p b γ η))
          (padicAverage_nonneg p B k _ fun α =>
            mul_nonneg (pow_nonneg (norm_nonneg _) _)
              (pow_nonneg (norm_nonneg _) _))
  · have hlong : ν < Q := by omega
    have hQ₀ : ν₀ ≤ Q := hν₀.trans hlong.le
    have hspaceγ : (k - r) * γval ≤ a := hspace γval hγν
    have hE : (k - r) * γval + r * a ≤ (k - r + 1) * b := by
      let M := (k - r + 1) * b
      let d := M - r * a
      have hdγ : (k - r) * γval ≤ d := by
        by_contra hnot
        have hz : Q = 0 := by
          dsimp [Q, nestedReducedDepth, M, d]
          exact Nat.sub_eq_zero_of_le (Nat.le_of_lt (by omega))
        omega
      dsimp [d, M] at hdγ
      omega
    let data := translated_system p B a b c k r γval hr hrk hkp hc hMB
      hspaceγ hE γ φ hφ (ξ.val : ℤ) (η.val : ℤ) ω hdiff hω
    have haaH : a + H ≤ a' := by
      exact nestedHeight_le_nestedScale k r a b γval hr hab
    by_cases hmξ : residueMassSq p a γ ξ = 0
    · simp only [hmξ, zero_mul]
      exact mul_nonneg hD (Finset.sum_nonneg fun (ζ : ZMod (p ^ a')) _ =>
        mul_nonneg
          (mul_nonneg (residueMassSq_nonneg p a' γ ζ)
            (residueMassSq_nonneg p b γ η))
          (padicAverage_nonneg p B k
            (fun α : Fin k → ZMod (p ^ B) =>
              ‖normalizedResidueSum p B a' k γ φ α ζ‖ ^ (2 * triangular r) *
                ‖normalizedResidueSum p B b k γ φ α η‖ ^
                  (2 * K - 2 * triangular r))
            (fun α => mul_nonneg (pow_nonneg (norm_nonneg _) _)
              (pow_nonneg (norm_nonneg _) _))))
    have hpoint : ∀ α : Fin k → ZMod (p ^ B),
        U p Q (triangular r) r
            (phaseTwistedTranslatedCoeff p B a k γ φ ξ.val α) data.system ≤
          (C₀ * (p : ℝ) ^ ((Q : ℕ) * ε)) *
            Ures p Q H (triangular r) r
              (phaseTwistedTranslatedCoeff p B a k γ φ ξ.val α) data.system := by
      intro α
      have hcoeff :
          phaseTwistedTranslatedCoeff p B a k γ φ (ξ.val : ℤ) α ≠ 0 := by
        intro hzero
        have hmasszero :
            massSq (phaseTwistedTranslatedCoeff p B a k γ φ
              (ξ.val : ℤ) α) = 0 := by
          rw [hzero]
          simp [massSq]
        rw [phaseTwistedTranslatedCoeff_massSq] at hmasszero
        apply hmξ
        simpa using hmasszero
      have hadm : BaseAdmissible p (a - (k - r) * γval) r
          (phaseTwistedTranslatedCoeff p B a k γ φ ξ.val α) data.system := {
        degree_pos := hr
        degree_lt_prime := lt_of_le_of_lt (hrk.trans (Nat.sub_le _ _)) hkp
        spaced := data.spaced
        coeff_ne_zero := hcoeff }
      simpa [Submission.VMVT.criticalIndex, triangular, Q, H] using
        hcriticalBound Q (a - (k - r) * γval)
          (phaseTwistedTranslatedCoeff p B a k γ φ ξ.val α) data.system
          hQ₀ (hspacing γval hγν) hadm
    have hpairLong := translated_pair_long_extraction p B Q a H a' b
      (triangular r) (K - triangular r) k r γ φ data.system ξ.val η.val
      (C₀ * (p : ℝ) ^ ((Q : ℕ) * ε))
      (mul_nonneg hC₀ (Real.rpow_nonneg (Nat.cast_nonneg p) _))
      (by omega) haaH
      (fun x y v w h => by
        simpa [Q] using data.congruence_imp (K - triangular r) x y v w h)
      hpoint
    have hexponent : 2 * K - 2 * triangular r = 2 * (K - triangular r) := by
      omega
    have hpairLong' :
        residueMassSq p a γ ξ * residueMassSq p b γ η *
            padicAverage p B k (fun α =>
              ‖normalizedResidueSum p B a k γ φ α ξ‖ ^ (2 * triangular r) *
                ‖normalizedResidueSum p B b k γ φ α η‖ ^
                  (2 * K - 2 * triangular r)) ≤
          (C₀ * (p : ℝ) ^ ((Q : ℕ) * ε)) *
            ((p : ℝ) ^ (a' - (a + H))) ^ triangular r *
              ∑ ζ ∈ refinementFiber p a a' haa' ξ,
                residueMassSq p a' γ ζ * residueMassSq p b γ η *
                  padicAverage p B k (fun α =>
                    ‖normalizedResidueSum p B a' k γ φ α ζ‖ ^ (2 * triangular r) *
                      ‖normalizedResidueSum p B b k γ φ α η‖ ^
                        (2 * K - 2 * triangular r)) := by
      simpa [hexponent] using hpairLong
    have habs := habsorb γval hγν
    have hscalar :
        (C₀ * (p : ℝ) ^ ((Q : ℕ) * ε)) *
            ((p : ℝ) ^ (a' - (a + H))) ^ triangular r ≤
          C * (p : ℝ) ^ (k ^ 2 * ν) := by
      calc
        _ = C₀ * ((p : ℝ) ^ ((Q : ℕ) * ε) *
            ((p : ℝ) ^ (a' - (a + H))) ^ triangular r) := by ring
        _ ≤ C₀ * (p : ℝ) ^ (k ^ 2 * ν) :=
          mul_le_mul_of_nonneg_left (by simpa [Q, H, a'] using habs) hC₀
        _ ≤ C * (p : ℝ) ^ (k ^ 2 * ν) :=
          mul_le_mul_of_nonneg_right hC₀C (pow_nonneg (Nat.cast_nonneg p) _)
    exact hpairLong'.trans (mul_le_mul_of_nonneg_right hscalar
      (Finset.sum_nonneg fun ζ _ =>
        mul_nonneg
          (mul_nonneg (residueMassSq_nonneg p a' γ ζ)
            (residueMassSq_nonneg p b γ η))
          (padicAverage_nonneg p B k _ fun α =>
            mul_nonneg (pow_nonneg (norm_nonneg _) _)
              (pow_nonneg (norm_nonneg _) _))))

lemma LargeWitness.depth_le_degree_mul_height
    {p k K N : ℕ} [Fact p.Prime] {Λ ε τ δ μ : ℝ}
    {hierarchy : IterationHierarchy p k K N Λ ε τ δ μ} {threshold : ℕ}
    (witness : LargeWitness p k K N Λ ε τ δ μ hierarchy threshold) :
    witness.B ≤ k * witness.H := by
  have hk : (0 : ℝ) < k := by
    exact_mod_cast (Nat.zero_lt_two.trans_le hierarchy.degree_ge_two)
  have hceil : (witness.B : ℝ) / (k : ℝ) ≤ witness.H := by
    rw [witness.height_eq]
    exact Nat.le_ceil _
  have hreal : (witness.B : ℝ) ≤ (k : ℝ) * witness.H := by
    simpa [mul_comm] using (div_le_iff₀ hk).mp hceil
  exact_mod_cast hreal

lemma LargeWitness.mu_mul_height_le_theta
    {p k K N : ℕ} [Fact p.Prime] {Λ ε τ δ μ : ℝ}
    {hierarchy : IterationHierarchy p k K N Λ ε τ δ μ} {threshold : ℕ}
    (witness : LargeWitness p k K N Λ ε τ δ μ hierarchy threshold) :
    μ * witness.H ≤ witness.θ := by
  rw [witness.theta_eq]
  exact Nat.le_ceil _

lemma LargeWitness.depth_mul_epsilon_sq_lt_nu
    {p k K N : ℕ} [Fact p.Prime] {Λ ε τ δ μ : ℝ}
    {hierarchy : IterationHierarchy p k K N Λ ε τ δ μ} {threshold : ℕ}
    (witness : LargeWitness p k K N Λ ε τ δ μ hierarchy threshold)
    (hthreshold : 0 < threshold) :
    (witness.B : ℝ) * ε ^ 2 < witness.ν := by
  have hkNat : 2 ≤ k := hierarchy.degree_ge_two
  have hk : (2 : ℝ) ≤ k := by exact_mod_cast hkNat
  have hΛpos : 0 < Λ := hierarchy.lambda_pos
  have hεpos : 0 < ε := hierarchy.epsilon_pos
  have hδpos : 0 < δ := hierarchy.tau_pos.trans hierarchy.tau_lt_delta
  have hμpos : 0 < μ := hδpos.trans hierarchy.delta_lt_mu
  have hKle : K ≤ k ^ 2 := by
    rw [hierarchy.criticalIndex_eq]
    unfold Submission.VMVT.criticalIndex
    apply Nat.div_le_of_le_mul
    calc
      k * (k + 1) ≤ k * (k + k) := Nat.mul_le_mul_left k (by omega)
      _ = 2 * k ^ 2 := by ring
  have hΛk2 : Λ ≤ (k : ℝ) ^ 2 := by
    exact hierarchy.lambda_le_critical.trans (by exact_mod_cast hKle)
  have hδΛ : δ * Λ < 1 := by
    calc
      δ * Λ ≤ δ * (k : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hΛk2 hδpos.le
      _ = (k : ℝ) ^ 2 * δ := by ring
      _ < 1 := hierarchy.delta_small
  have hδΛpos : 0 < δ * Λ := mul_pos hδpos hΛpos
  have hδΛsq : (δ * Λ) ^ 2 < 1 := by nlinarith [sq_nonneg (δ * Λ)]
  have hright : δ ^ 2 * μ * Λ ^ 2 < 1 := by
    calc
      δ ^ 2 * μ * Λ ^ 2 = μ * (δ * Λ) ^ 2 := by ring
      _ < 1 * (δ * Λ) ^ 2 :=
        mul_lt_mul_of_pos_right hierarchy.mu_lt_one (sq_pos_of_pos hδΛpos)
      _ < 1 := by simpa using hδΛsq
  have hscaled := mul_lt_mul_of_pos_right hierarchy.extraction_small hΛpos
  have hkεΛ : (k : ℝ) * ε * Λ < 4 := by
    have : 8 * (k : ℝ) * ε * Λ < 1 := by
      calc
        8 * (k : ℝ) * ε * Λ < δ ^ 2 * μ * Λ * Λ := by
          simpa [mul_assoc] using hscaled
        _ = δ ^ 2 * μ * Λ ^ 2 := by ring
        _ < 1 := hright
    nlinarith
  have hkε : (k : ℝ) * ε < 4 / Λ := by
    rw [lt_div_iff₀ hΛpos]
    simpa [mul_assoc] using hkεΛ
  have hB := witness.depth_le_degree_mul_height
  have hBreal : (witness.B : ℝ) ≤ (k : ℝ) * witness.H := by
    exact_mod_cast hB
  have hHpos : 0 < witness.H := by
    have hBpos : 0 < witness.B := hthreshold.trans_le witness.threshold_le
    have hBrealpos : 0 < (witness.B : ℝ) := by exact_mod_cast hBpos
    have hdivpos : 0 < (witness.B : ℝ) / (k : ℝ) :=
      div_pos hBrealpos (by linarith)
    rw [witness.height_eq]
    exact Nat.ceil_pos.mpr hdivpos
  have hscale : (k : ℝ) * witness.H * ε ^ 2 <
      4 * ε * witness.H / Λ := by
    calc
      (k : ℝ) * witness.H * ε ^ 2 =
          (ε * witness.H) * ((k : ℝ) * ε) := by ring
      _ < (ε * witness.H) * (4 / Λ) :=
        mul_lt_mul_of_pos_left hkε (mul_pos hεpos (by exact_mod_cast hHpos))
      _ = 4 * ε * witness.H / Λ := by ring
  have hnu : 4 * ε * witness.H / Λ ≤ witness.ν := by
    rw [witness.nu_eq]
    exact Nat.le_ceil _
  calc
    (witness.B : ℝ) * ε ^ 2 ≤
        ((k : ℝ) * witness.H) * ε ^ 2 :=
      mul_le_mul_of_nonneg_right hBreal (sq_nonneg ε)
    _ < 4 * ε * witness.H / Λ := hscale
    _ ≤ witness.ν := hnu

lemma nested_space_of_hierarchy
    {p k K N : ℕ} [Fact p.Prime] {Λ ε τ δ μ : ℝ}
    {hierarchy : IterationHierarchy p k K N Λ ε τ δ μ} {threshold : ℕ}
    (witness : LargeWitness p k K N Λ ε τ δ μ hierarchy threshold)
    (a r γval : ℕ) (ha : δ * witness.θ ≤ a) (hγ : γval < witness.ν) :
    (k - r) * γval ≤ a := by
  have hδpos : 0 < δ := hierarchy.tau_pos.trans hierarchy.tau_lt_delta
  have hδone : δ < 1 := hierarchy.delta_lt_half.trans (by norm_num)
  have hnat : (k - r) * γval ≤ k * witness.ν := by
    exact Nat.mul_le_mul (Nat.sub_le k r) hγ.le
  have hreal : (((k - r) * γval : ℕ) : ℝ) ≤
      (k : ℝ) * witness.ν := by exact_mod_cast hnat
  have hδsq : δ ^ 2 * witness.θ ≤ δ * witness.θ := by
    have hθ : (0 : ℝ) ≤ witness.θ := by positivity
    have hδsqbase : δ ^ 2 ≤ δ := by nlinarith
    exact mul_le_mul_of_nonneg_right hδsqbase hθ
  have hfinal : (((k - r) * γval : ℕ) : ℝ) ≤ a :=
    hreal.trans (witness.extraction_scale.le.trans (hδsq.trans ha))
  exact_mod_cast hfinal

lemma nested_spacing_of_hierarchy
    {p k K N : ℕ} [Fact p.Prime] {Λ ε τ δ μ : ℝ}
    {hierarchy : IterationHierarchy p k K N Λ ε τ δ μ} {threshold : ℕ}
    (witness : LargeWitness p k K N Λ ε τ δ μ hierarchy threshold)
    (hthreshold : 0 < threshold) (a b r γval : ℕ)
    (ha : δ * witness.θ ≤ a)
    (hMB : (k - r + 1) * b ≤ witness.B)
    (hγ : γval < witness.ν) :
    Nat.ceil (τ * nestedReducedDepth k r a b γval) ≤
      a - (k - r) * γval := by
  let d := (k - r) * γval
  let Q := nestedReducedDepth k r a b γval
  have hδpos : 0 < δ := hierarchy.tau_pos.trans hierarchy.tau_lt_delta
  have hδone : δ < 1 := hierarchy.delta_lt_half.trans (by norm_num)
  have hμpos : 0 < μ := hδpos.trans hierarchy.delta_lt_mu
  have hspace : d ≤ a := nested_space_of_hierarchy witness a r γval ha hγ
  have hdνNat : d ≤ k * witness.ν := by
    dsimp [d]
    exact Nat.mul_le_mul (Nat.sub_le k r) hγ.le
  have hdν : (d : ℝ) ≤ (k : ℝ) * witness.ν := by exact_mod_cast hdνNat
  have hlower : δ * (1 - δ) * witness.θ < (a - d : ℕ) := by
    rw [Nat.cast_sub hspace]
    have haReal : δ * witness.θ ≤ (a : ℝ) := ha
    nlinarith [witness.extraction_scale]
  have hB : witness.B ≤ k * witness.H := witness.depth_le_degree_mul_height
  have hBreal : (witness.B : ℝ) ≤ (k : ℝ) * witness.H := by
    exact_mod_cast hB
  have htheta := witness.mu_mul_height_le_theta
  have hHpos : 0 < witness.H := by
    have hBpos : 0 < witness.B := hthreshold.trans_le witness.threshold_le
    have hkpos : (0 : ℝ) < k := by
      exact_mod_cast (Nat.zero_lt_two.trans_le hierarchy.degree_ge_two)
    rw [witness.height_eq]
    exact Nat.ceil_pos.mpr (div_pos (by exact_mod_cast hBpos) hkpos)
  have hupper : τ * witness.B < δ * (1 - δ) * witness.θ := by
    have hτB : τ * witness.B ≤ τ * ((k : ℝ) * witness.H) :=
      mul_le_mul_of_nonneg_left hBreal hierarchy.tau_pos.le
    have hsmallH := mul_lt_mul_of_pos_right hierarchy.spacing_small
      (by exact_mod_cast hHpos : (0 : ℝ) < witness.H)
    have hfactor : 0 < δ * (1 - δ) := mul_pos hδpos (sub_pos.mpr hδone)
    have hμHθ : μ * witness.H ≤ witness.θ := htheta
    have hleftpos : 0 < τ * ((k : ℝ) * witness.H) :=
      mul_pos hierarchy.tau_pos (mul_pos
        (by exact_mod_cast (Nat.zero_lt_two.trans_le hierarchy.degree_ge_two))
        (by exact_mod_cast hHpos))
    have hleftsmall : τ * ((k : ℝ) * witness.H) <
        δ * (1 - δ) * (μ * witness.H) := by
      calc
        τ * ((k : ℝ) * witness.H) <
            2 * (τ * ((k : ℝ) * witness.H)) := by nlinarith
        _ = 2 * (k : ℝ) * τ * witness.H := by ring
        _ < δ * (1 - δ) * μ * witness.H := hsmallH
        _ = δ * (1 - δ) * (μ * witness.H) := by ring
    calc
      τ * witness.B ≤ τ * ((k : ℝ) * witness.H) := hτB
      _ < δ * (1 - δ) * (μ * witness.H) := hleftsmall
      _ ≤ δ * (1 - δ) * witness.θ :=
        mul_le_mul_of_nonneg_left hμHθ hfactor.le
  have hQB : Q ≤ witness.B := by
    calc
      Q ≤ (k - r + 1) * b := by
        dsimp [Q, nestedReducedDepth]
        exact (Nat.sub_le _ _).trans (Nat.sub_le _ _)
      _ ≤ witness.B := hMB
  apply Nat.ceil_le.mpr
  have hfinal : τ * (Q : ℝ) ≤ (a - d : ℕ) := (calc
      τ * (Q : ℝ) ≤ τ * witness.B :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hQB) hierarchy.tau_pos.le
      _ < δ * (1 - δ) * witness.θ := hupper
      _ < (a - d : ℕ) := hlower).le
  simpa [Q, d] using hfinal

lemma nested_refinement_exponent_lt
    (k r a b γval ν : ℕ) (hr : 1 ≤ r) (hrk : r ≤ k - 1)
    (hab : r * a ≤ (k - r + 1) * b) (hγ : γval < ν) :
    (triangular r : ℝ) *
        (nestedScale k r b -
          (a + Nat.ceil ((nestedReducedDepth k r a b γval : ℕ) / (r : ℝ)))) <
      (k : ℝ) ^ 2 * ν / 2 := by
  let M := (k - r + 1) * b
  let d := (k - r) * γval
  let Q := nestedReducedDepth k r a b γval
  let H := Nat.ceil ((Q : ℕ) / (r : ℝ))
  let a' := nestedScale k r b
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  have hgap : M - r * a ≤ Q + d := by
    dsimp [Q, d, nestedReducedDepth]
    omega
  have hMadd : M ≤ r * a + Q + d := by
    have hcancel : M - r * a + r * a = M := Nat.sub_add_cancel hab
    omega
  have hMreal : (M : ℝ) ≤ (r : ℝ) * a + Q + d := by exact_mod_cast hMadd
  have hMdiv : (M : ℝ) / r ≤ (a : ℝ) + Q / (r : ℝ) + d / (r : ℝ) := by
    calc
      (M : ℝ) / r ≤ ((r : ℝ) * a + Q + d) / r :=
        div_le_div_of_nonneg_right hMreal hrpos.le
      _ = (a : ℝ) + Q / (r : ℝ) + d / (r : ℝ) := by
        field_simp [hrpos.ne']
  have ha'lt : (a' : ℝ) < (M : ℝ) / r + 1 := by
    dsimp [a', nestedScale]
    exact Nat.ceil_lt_add_one (by positivity)
  have hQH : (Q : ℝ) / r ≤ H := by
    dsimp [H]
    exact Nat.le_ceil _
  have haaH : a + H ≤ a' := by
    exact nestedHeight_le_nestedScale k r a b γval hr hab
  have hD : ((a' - (a + H) : ℕ) : ℝ) < 1 + d / (r : ℝ) := by
    rw [Nat.cast_sub haaH, Nat.cast_add]
    nlinarith
  have hνpos : 0 < ν := Nat.zero_lt_of_lt hγ
  have hrd : r + d < k * ν := by
    calc
      r + d ≤ r * ν + d := Nat.add_le_add_right
        (Nat.le_mul_of_pos_right r hνpos) d
      _ < r * ν + (k - r) * ν := Nat.add_lt_add_left
        (Nat.mul_lt_mul_of_pos_left hγ (by omega)) (r * ν)
      _ = k * ν := by
        rw [← Nat.add_mul]
        congr 1
        omega
  have hrone : r + 1 ≤ k := by omega
  have hprod : (r + 1) * (r + d) < k * (k * ν) := by
    calc
      (r + 1) * (r + d) < (r + 1) * (k * ν) :=
        Nat.mul_lt_mul_of_pos_left hrd (by omega)
      _ ≤ k * (k * ν) := Nat.mul_le_mul_right (k * ν) hrone
  have hprodReal : ((r + 1) * (r + d) : ℕ) <
      (k : ℝ) ^ 2 * ν := by
    have hprodReal' : (((r + 1) * (r + d) : ℕ) : ℝ) <
        ((k * (k * ν) : ℕ) : ℝ) := by exact_mod_cast hprod
    simpa [pow_two, mul_assoc] using hprodReal'
  have hDreal : (a' : ℝ) - (a + H : ℕ) < 1 + d / (r : ℝ) := by
    rw [← Nat.cast_sub haaH]
    exact hD
  dsimp [a', H, Q, d] at hDreal ⊢
  push_cast at hDreal
  rw [triangular_cast]
  have hrreal : (0 : ℝ) < r := by exact_mod_cast hr
  have hscale : 0 < (r : ℝ) * (r + 1) / 2 := by positivity
  calc
    (r : ℝ) * (r + 1) / 2 *
          ((nestedScale k r b : ℕ) -
            (a + Nat.ceil ((nestedReducedDepth k r a b γval : ℕ) / (r : ℝ)))) <
        (r : ℝ) * (r + 1) / 2 *
          (1 + ((k - r) * γval : ℕ) / (r : ℝ)) :=
      mul_lt_mul_of_pos_left (by simpa only [Nat.cast_mul] using hDreal) hscale
    _ = (((r + 1) * (r + (k - r) * γval) : ℕ) : ℝ) / 2 := by
      push_cast
      field_simp [hrreal.ne']
    _ < (k : ℝ) ^ 2 * ν / 2 := by nlinarith

lemma nested_absorption_of_hierarchy
    {p k K N : ℕ} [Fact p.Prime] {Λ ε τ δ μ : ℝ}
    {hierarchy : IterationHierarchy p k K N Λ ε τ δ μ} {threshold : ℕ}
    (witness : LargeWitness p k K N Λ ε τ δ μ hierarchy threshold)
    (hthreshold : 0 < threshold) (a b r γval : ℕ)
    (hr : 1 ≤ r) (hrk : r ≤ k - 1)
    (hab : r * a ≤ (k - r + 1) * b)
    (hMB : (k - r + 1) * b ≤ witness.B)
    (hγ : γval < witness.ν) :
    (p : ℝ) ^ ((nestedReducedDepth k r a b γval : ℕ) * ε ^ 2) *
          (((p : ℝ) ^
            (nestedScale k r b -
              (a + Nat.ceil ((nestedReducedDepth k r a b γval : ℕ) /
                (r : ℝ))))) ^ triangular r) ≤
      (p : ℝ) ^ (k ^ 2 * witness.ν) := by
  let Q := nestedReducedDepth k r a b γval
  let D := nestedScale k r b -
    (a + Nat.ceil ((Q : ℕ) / (r : ℝ)))
  have hQB : Q ≤ witness.B := by
    calc
      Q ≤ (k - r + 1) * b := by
        dsimp [Q, nestedReducedDepth]
        exact (Nat.sub_le _ _).trans (Nat.sub_le _ _)
      _ ≤ witness.B := hMB
  have hdepth := witness.depth_mul_epsilon_sq_lt_nu hthreshold
  have hQε : (Q : ℝ) * ε ^ 2 < witness.ν :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hQB) (sq_nonneg ε)).trans_lt hdepth
  have hrefine := nested_refinement_exponent_lt k r a b γval witness.ν
    hr hrk hab hγ
  have hrefine' : (D : ℝ) * triangular r <
      (k : ℝ) ^ 2 * witness.ν / 2 := by
    have haaH := nestedHeight_le_nestedScale k r a b γval hr hab
    rw [Nat.cast_sub haaH]
    simpa [D, Q, mul_comm] using hrefine
  have hk : (2 : ℝ) ≤ k := by exact_mod_cast hierarchy.degree_ge_two
  have hν : (0 : ℝ) ≤ witness.ν := by positivity
  have hbudget : (witness.ν : ℝ) + (k : ℝ) ^ 2 * witness.ν / 2 ≤
      (k : ℝ) ^ 2 * witness.ν := by nlinarith [sq_nonneg ((k : ℝ) - 2)]
  have hexponent : (Q : ℝ) * ε ^ 2 + (D : ℝ) * triangular r ≤
      (k ^ 2 * witness.ν : ℕ) := by
    have hlt : (Q : ℝ) * ε ^ 2 + (D : ℝ) * triangular r <
        (witness.ν : ℝ) + (k : ℝ) ^ 2 * witness.ν / 2 :=
      add_lt_add hQε hrefine'
    exact hlt.le.trans (hbudget.trans_eq (by push_cast; ring))
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hpone : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have hpow :
      (p : ℝ) ^ ((Q : ℝ) * ε ^ 2) * ((p : ℝ) ^ D) ^ triangular r ≤
        (p : ℝ) ^ (k ^ 2 * witness.ν) := by
    calc
      (p : ℝ) ^ ((Q : ℝ) * ε ^ 2) * ((p : ℝ) ^ D) ^ triangular r =
          (p : ℝ) ^ ((Q : ℝ) * ε ^ 2 + (D : ℝ) * triangular r) := by
        rw [Real.rpow_add hp]
        congr 1
        rw [Real.rpow_mul (Nat.cast_nonneg p)]
        simp only [Real.rpow_natCast]
      _ ≤ (p : ℝ) ^ ((k ^ 2 * witness.ν : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hpone hexponent
      _ = (p : ℝ) ^ (k ^ 2 * witness.ν) := Real.rpow_natCast _ _
  simpa [Q, D] using hpow

theorem nested_congruence_extraction
    (p k r K N : ℕ) [Fact p.Prime] (Λ ε τ δ μ : ℝ)
    (hr : 1 ≤ r) (hrk : r ≤ k - 1)
    (hierarchy : IterationHierarchy p k K N Λ ε τ δ μ)
    (hcritical : CriticalConcentrationFor p r) :
    ∃ C : ℝ, ∃ ν₀ : ℕ, 0 ≤ C ∧
      ∀ (threshold : ℕ)
        (witness : LargeWitness p k K N Λ ε τ δ μ hierarchy threshold)
        (a b : ℕ),
        0 < threshold → ν₀ ≤ witness.ν → triangular r < K →
        δ * witness.θ ≤ a → δ * witness.θ ≤ b →
        r * a ≤ (k - r + 1) * b →
        (k - r + 1) * b ≤ witness.B →
        mixedK p witness.B a b witness.spacingDepth witness.ν r K k
            witness.coeff witness.system ≤
          C * (p : ℝ) ^ (k ^ 2 * witness.ν) *
            mixedK p witness.B (nestedScale k r b) b witness.spacingDepth
              witness.ν r K k witness.coeff witness.system := by
  rcases nested_congruence_extraction_core p k r (ε ^ 2) τ hr hrk
      hierarchy.degree_lt_prime (sq_pos_of_pos hierarchy.epsilon_pos)
      hierarchy.tau_pos hcritical with ⟨C, ν₀, hC, hcore⟩
  refine ⟨C, ν₀, hC, ?_⟩
  intro threshold witness a b hthreshold hν₀ hRK ha _hb hab hMB
  have hδpos : 0 < δ := hierarchy.tau_pos.trans hierarchy.tau_lt_delta
  have hδone : δ < 1 := hierarchy.delta_lt_half.trans (by norm_num)
  have hδsq : δ ^ 2 * witness.θ ≤ δ * witness.θ := by
    have hδsqbase : δ ^ 2 ≤ δ := by nlinarith
    exact mul_le_mul_of_nonneg_right hδsqbase (by positivity)
  have hkνa : k * witness.ν ≤ a := by
    have hreal : ((k * witness.ν : ℕ) : ℝ) ≤ a :=
      by simpa only [Nat.cast_mul] using
        witness.extraction_scale.le.trans (hδsq.trans ha)
    exact_mod_cast hreal
  have hνa : witness.ν ≤ a :=
    (Nat.le_mul_of_pos_left witness.ν
      (Nat.zero_lt_two.trans_le hierarchy.degree_ge_two)).trans hkνa
  have hc : 0 < witness.spacingDepth := by
    have hBpos : 0 < witness.B := hthreshold.trans_le witness.threshold_le
    have hceil : 0 < Nat.ceil (τ * witness.B) :=
      Nat.ceil_pos.mpr (mul_pos hierarchy.tau_pos (by exact_mod_cast hBpos))
    exact hceil.trans_le witness.spacing
  apply hcore witness.B a b witness.spacingDepth witness.ν K
    witness.coeff witness.system hν₀ hνa hRK hc hab hMB witness.admissible
  · intro γval hγ
    exact nested_space_of_hierarchy witness a r γval ha hγ
  · intro γval hγ
    exact nested_spacing_of_hierarchy witness hthreshold a b r γval ha hMB hγ
  · intro γval hγ
    exact nested_absorption_of_hierarchy witness hthreshold a b r γval
      hr hrk hab hMB hγ

end Submission.VMVT.Padic
