import Submission.Obl.Mazur__x0_section_reducing_to_infinity.Orbit
namespace Submission.Obl.Mazur__x0_section_reducing_to_infinity
open Polynomial Submission.Lib.PrimeModularPolynomial Submission.Lib.ModularPolynomialChart
noncomputable section
variable (p : ℕ) [Fact p.Prime]
def phiCoeff (i j : ℕ) : ℤ := ((phi p).coeff i).coeff j
/-- Isolate the two pure powers of degree p+1. All remaining terms lie in
the square with both exponents at most p. -/
theorem eval_phi_box {A : Type*} [CommRing A] (u v : A) :
    bivarEval (phi p) u v = v^(p+1) + phiCoeff p 0 (p+1) * u^(p+1) +
      ∑ i ∈ Finset.range (p+1), ∑ j ∈ Finset.range (p+1), (phiCoeff p i j : A) * u^j * v^i := by
  have H (i : ℕ) : ((phi p).coeff i).eval₂ (Int.castRingHom A) u =
      (∑ j ∈ Finset.range (p+1), (phiCoeff p i j : A) * u^j) +
        (if i = 0 then (phiCoeff p 0 (p+1) : A) * u^(p+1) else 0) := by
    rw [eval₂_eq_sum_range' _ (Nat.lt_succ_of_le (phi_coeff_degree p i)), Finset.sum_range_succ]
    by_cases hi : i = 0
    · subst i; rfl
    · have h0 := coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le (phi_coeff_degree_of_pos p (Nat.pos_of_ne_zero hi)))
      simp [hi, h0, phiCoeff]
  unfold bivarEval
  obtain ⟨hm, hd⟩ := phi_monic_natDegree p
  rw [eval₂_eq_sum_range, hd, Finset.sum_range_succ, ← hd, hm.coeff_natDegree, map_one, one_mul, hd]
  simp only [coe_eval₂RingHom, H, add_mul, Finset.sum_add_distrib, Finset.sum_mul,
    ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_range, Nat.zero_lt_succ, ite_true, pow_zero,
    mul_one]
  ring
/-- The monic equation in V=t^p j' obtained from the modular polynomial by
multiplication by t^(p(p+1)). -/
def cuspEquation {A : Type*} [CommRing A] (t : A) : A[X] :=
  X^(p+1) + (C ((phiCoeff p 0 (p+1) : A) * t^((p-1)*(p+1))) +
    ∑ i ∈ Finset.range (p+1), C (∑ j ∈ Finset.range (p+1),
      (phiCoeff p i j : A) * t^(p*(p-i)+(p-j))) * X^i)
theorem map_cuspEquation {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (t : A) :
    (cuspEquation p t).map f = cuspEquation p (f t) := by
  simp [cuspEquation, Polynomial.map_sum]
theorem cuspEquation_monic {A : Type*} [CommRing A] (t : A) : (cuspEquation p t).Monic := by
  apply monic_X_pow_add
  rw [degree_lt_iff_coeff_zero]
  intro k hk
  have hk' : p+1 ≤ k := by exact_mod_cast hk
  simp only [coeff_add, coeff_C, finsetSum_coeff, coeff_C_mul, coeff_X_pow,
    ite_eq_right (show ¬k=0 by omega), zero_add]
  apply Finset.sum_eq_zero
  intro i hi
  have hi' := Finset.mem_range.mp hi
  simp [show k ≠ i by omega]
theorem cuspEquation_zero {A : Type*} [CommRing A] :
    cuspEquation p (0 : A) = X^(p+1) + C (phiCoeff p p p : A) * X^p := by
  have hp := (Fact.out : p.Prime).one_lt
  have he : (p-1)*(p+1) ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  simp only [cuspEquation, zero_pow he, mul_zero, map_zero, zero_add]
  congr 1
  rw [Finset.sum_eq_single p]
  · rw [Finset.sum_eq_single p]
    · simp
    · intro j hj hj'
      have := Finset.mem_range.mp hj
      simp [zero_pow (show p-j ≠ 0 by omega)]
    · simp
  · intro i hi hi'
    have := Finset.mem_range.mp hi
    have hi₀ : p*(p-i) ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
    simp [pow_add, zero_pow hi₀]
  · simp
/-- The affine equation and the modular equation differ by an invertible
factor wherever the reciprocal-j coordinate is nonzero. -/
theorem eval_cuspEquation {K : Type*} [Field K] {t : K} (ht : t ≠ 0) (v : K) :
    (cuspEquation p t).eval (t^p * v) = t^(p*(p+1)) * bivarEval (phi p) t⁻¹ v := by
  have hp := (Fact.out : p.Prime).one_lt
  have hexp {i j : ℕ} (hi : i ≤ p) (hj : j ≤ p) :
      p*(p-i)+(p-j)+p*i+j = p*(p+1) := by
    have h1 := Nat.sub_add_cancel hi
    have h2 := Nat.sub_add_cancel hj
    nlinarith only [congrArg (p * ·) h1, h2]
  have htop : (p-1)*(p+1)+(p+1)=p*(p+1) := by
    have h1 := Nat.sub_add_cancel (show 1 ≤ p by omega)
    nlinarith only [congrArg (· * (p+1)) h1]
  have hpows {a b N : ℕ} (h : a + b = N) : t^N * t⁻¹ ^ b = t^a := by
    rw [← h, pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ ht, one_pow, mul_one]
  rw [eval_phi_box, cuspEquation]
  simp only [eval_add, eval_C, eval_X, eval_pow, eval_finsetSum, eval_mul, mul_pow, ← pow_mul,
    Finset.sum_mul, mul_add, Finset.mul_sum]
  rw [← add_assoc]
  congr 1
  · congr 1
    calc
      _ = (phiCoeff p 0 (p+1) : K) * (t^(p*(p+1)) * t⁻¹ ^ (p+1)) := by rw [hpows htop, Nat.mul_add]
      _ = _ := by ring
  · apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    have h := hexp (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
      (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    calc
      _ = (phiCoeff p i j : K) * (t^(p*(p-i)+(p-j)) * t^(p*i)) * v^i := by ring
      _ = (phiCoeff p i j : K) * (t^(p*(p+1)) * t⁻¹^j) * v^i := by rw [← pow_add, hpows h]
      _ = _ := by ring
end
end Submission.Obl.Mazur__x0_section_reducing_to_infinity
