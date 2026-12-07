import Submission.Degree41NewtonSemantics

set_option warningAsError false

noncomputable section

open scoped BigOperators

namespace Degree41TaylorKernel

theorem coeff_fintype_sum { ι : Type* } [Fintype ι]
    (f : ι → Polynomial ℂ) (n : Nat) :
    (∑ i : ι, f i).coeff n = ∑ i : ι, (f i).coeff n := by
  simpa only [Polynomial.lcoeff_apply] using
    (map_sum (Polynomial.lcoeff ℂ n) f Finset.univ)

def truncPolynomial (p : Degree41Finite.Trunc) : Polynomial ℂ :=
  ∑ n : Fin Degree41Finite.cutoff,
    Polynomial.monomial n (Degree41Finite.coeff p n : ℂ)

theorem truncPolynomial_coeff (p : Degree41Finite.Trunc) (n : Nat)
    (hn : n < Degree41Finite.cutoff) :
    (truncPolynomial p).coeff n = (Degree41Finite.coeff p n : ℂ) := by
  let ni : Fin Degree41Finite.cutoff := ⟨n, hn⟩
  rw [truncPolynomial]
  have hcoeff :
      (∑ m : Fin Degree41Finite.cutoff,
        Polynomial.monomial (m : Nat)
          (Degree41Finite.coeff p m : ℂ)).coeff n =
      ∑ m : Fin Degree41Finite.cutoff,
        (Polynomial.monomial (m : Nat)
          (Degree41Finite.coeff p m : ℂ)).coeff n := by
    simpa only [Polynomial.lcoeff_apply] using
      (map_sum (Polynomial.lcoeff ℂ n)
        (fun m : Fin Degree41Finite.cutoff ↦
          Polynomial.monomial (m : Nat)
            (Degree41Finite.coeff p m : ℂ)) Finset.univ)
  rw [hcoeff]
  rw [Finset.sum_eq_single ni]
  · simp [ni]
  · intro m _hm hne
    have hval : (m : Nat) ≠ n := by
      intro h
      apply hne
      exact Fin.ext h
    simp [Polynomial.coeff_monomial, Finsupp.single_apply, hval]
  · simp

theorem coeff_mul_monomial_if (p : Polynomial ℂ) (s n : Nat) (c : ℂ) :
    (p * Polynomial.monomial s c).coeff n =
      if s ≤ n then p.coeff (n - s) * c else 0 := by
  rw [← Polynomial.C_mul_X_pow_eq_monomial]
  rw [show p * (Polynomial.C c * Polynomial.X ^ s) =
      (p * Polynomial.X ^ s) * Polynomial.C c by ring,
    Polynomial.coeff_mul_C, Polynomial.coeff_mul_X_pow']
  split <;> simp_all

theorem cast_filteredConvolutionCoefficient
    (e : Degree41Finite.Trunc) (i n : Nat) :
    (Degree41Finite.filteredConvolutionCoefficient e i n : ℂ) =
      ∑ q : Fin 4,
        if Degree41Finite.residue i + 41 * (q : Nat) ≤ n then
          (Degree41Finite.coeff e
              (n - (Degree41Finite.residue i + 41 * (q : Nat))) : ℂ) *
            ((41 : ℂ) *
              (Degree41Finite.filteredPowerCoefficient i q : ℂ))
        else 0 := by
  rw [Degree41Finite.filteredConvolutionCoefficient]
  have hfold :
      (List.range 4).foldl
        (fun acc q ↦
          let m := Degree41Finite.residue i + 41 * q
          if m ≤ n then
            acc + Degree41Finite.coeff e (n - m) *
              (41 * Degree41Finite.filteredPowerCoefficient i q)
          else acc) 0 =
      (List.range 4).foldl
        (fun acc q ↦ acc +
          if Degree41Finite.residue i + 41 * q ≤ n then
            Degree41Finite.coeff e
                (n - (Degree41Finite.residue i + 41 * q)) *
              (41 * Degree41Finite.filteredPowerCoefficient i q)
          else 0) 0 := by
    apply foldl_congr_mem
    intro acc q _hq
    dsimp only
    split <;> simp_all
  rw [hfold, foldl_range_add]
  simp only [zero_add]
  rw [Fin.sum_univ_eq_sum_range
    (fun q : Nat ↦
      if Degree41Finite.residue i + 41 * q ≤ n then
        (Degree41Finite.coeff e
            (n - (Degree41Finite.residue i + 41 * q)) : ℂ) *
          ((41 : ℂ) *
            (Degree41Finite.filteredPowerCoefficient i q : ℂ))
      else 0) 4]
  push_cast
  apply Finset.sum_congr rfl
  intro q _hq
  split
  · ring
  · simp

theorem truncPolynomial_mul_filteredPowerPolynomial_coeff
    (e : Degree41Finite.Trunc) (i n : Nat)
    (hn : n < Degree41Finite.cutoff) :
    (truncPolynomial e * filteredPowerPolynomial i).coeff n =
      (Degree41Finite.filteredConvolutionCoefficient e i n : ℂ) := by
  rw [filteredPowerPolynomial, Finset.mul_sum,
    coeff_fintype_sum, cast_filteredConvolutionCoefficient]
  apply Finset.sum_congr rfl
  intro q _hq
  rw [coeff_mul_monomial_if]
  by_cases hs : Degree41Finite.residue i + 41 * (q : Nat) ≤ n
  · rw [ite_eq_left hs, ite_eq_left hs]
    rw [truncPolynomial_coeff e
      (n - (Degree41Finite.residue i + 41 * (q : Nat))) (by omega)]
  · rw [ite_eq_right hs, ite_eq_right hs]

theorem coeff_mul_congr_right_below
    (p q r : Polynomial ℂ) (n : Nat)
    (hqr : ∀ m ≤ n, q.coeff m = r.coeff m) :
    (p * q).coeff n = (p * r).coeff n := by
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
  apply Finset.sum_congr rfl
  intro a ha
  rw [hqr a.2]
  have hadd := Finset.mem_antidiagonal.mp ha
  omega

theorem truncPolynomial_mul_analyticPowerSum_coeff
    (e : Degree41Finite.Trunc) (i n : Nat)
    (hi0 : 0 < i) (hi41 : i ≤ 41)
    (hn : n < Degree41Finite.cutoff) :
    (truncPolynomial e * analyticPowerSum i).coeff n =
      (Degree41Finite.filteredConvolutionCoefficient e i n : ℂ) := by
  calc
    (truncPolynomial e * analyticPowerSum i).coeff n =
        (truncPolynomial e * filteredPowerPolynomial i).coeff n := by
      apply coeff_mul_congr_right_below
      intro m hm
      rw [analyticPowerSum_eq_translatedPowerSum]
      exact (filteredPowerPolynomial_coeff_eq_translatedPowerSum
        i m hi0 hi41 (lt_of_le_of_lt hm hn)).symm
    _ = (Degree41Finite.filteredConvolutionCoefficient e i n : ℂ) :=
      truncPolynomial_mul_filteredPowerPolynomial_coeff e i n hn

end Degree41TaylorKernel
