import Submission.P2M.Context_c8bc5e2061694499983850c5bfac714e
import Submission.Definitions.Def_Geometry_Equichordal_RationalDynamics
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic
                                                            
                                                
                                                    
                                                          
                                              
                     

open Polynomial
open Geometry.Equichordal

namespace Geometry.Equichordal

private noncomputable def p12Plus (α β γ : ℂ) : ℂ[X] :=
  Polynomial.C α * Polynomial.X^2 +
    Polynomial.C (γ + Complex.I) * Polynomial.X - Polynomial.C β

private noncomputable def p12Minus (α β γ : ℂ) : ℂ[X] :=
  Polynomial.C α * Polynomial.X^2 +
    Polynomial.C (γ - Complex.I) * Polynomial.X - Polynomial.C β

private theorem p12_explicit_factors_coprime
    {α β γ : ℂ} (hβ : β ≠ 0) :
    IsCoprime (p12Plus α β γ) (p12Minus α β γ) := by
  let L : ℂ[X] := C α * X + C (γ + Complex.I)
  let delta : ℂ := 2 * Complex.I
  let A : ℂ[X] := C (-β⁻¹) + C (β * delta)⁻¹ * L
  let B : ℂ[X] := - C (β * delta)⁻¹ * L
  refine ⟨A, B, ?_⟩
  have hd : delta ≠ 0 := by
    dsimp [delta]
    exact mul_ne_zero (by norm_num) Complex.I_ne_zero
  have hdiff : p12Plus α β γ - p12Minus α β γ = C delta * X := by
    dsimp [delta]
    simp [p12Plus, p12Minus]
    rw [C_ofNat]
    ring
  have hform : p12Plus α β γ = X * L - C β := by
    dsimp [L]
    simp [p12Plus]
    ring
  have hcancel : C (β * delta)⁻¹ * C delta = (C β⁻¹ : ℂ[X]) := by
    rw [← C_mul]
    apply C_injective
    field_simp [hβ, hd]
  have hbcan : C (-β⁻¹) * C β = (-1 : ℂ[X]) := by
    rw [← C_mul]
    simp [hβ]
  dsimp [A, B]
  calc
    (C (-β⁻¹) + C (β * delta)⁻¹ * L) * p12Plus α β γ +
        -C (β * delta)⁻¹ * L * p12Minus α β γ =
      C (-β⁻¹) * p12Plus α β γ +
        C (β * delta)⁻¹ * L * (p12Plus α β γ - p12Minus α β γ) := by
          ring
    _ = C (-β⁻¹) * p12Plus α β γ +
        C (β * delta)⁻¹ * L * (C delta * X) := by rw [hdiff]
    _ = C (-β⁻¹) * p12Plus α β γ +
        (C (β * delta)⁻¹ * C delta) * L * X := by ring
    _ = C (-β⁻¹) * p12Plus α β γ + C β⁻¹ * L * X := by
      rw [hcancel]
    _ = 1 := by
      rw [hform]
      rw [mul_sub, hbcan]
      simp only [map_neg]
      ring

private lemma antidiagonal_one :
    Finset.HasAntidiagonal.antidiagonal (A := ℕ) 1 =
      ({(0, 1), (1, 0)} : Finset (ℕ × ℕ)) := by
  ext ⟨i, j⟩
  simp
  omega

private lemma antidiagonal_two :
    Finset.HasAntidiagonal.antidiagonal (A := ℕ) 2 =
      ({(0, 2), (1, 1), (2, 0)} : Finset (ℕ × ℕ)) := by
  ext ⟨i, j⟩
  simp
  omega

private theorem p12_coefficients
    {α β γ : ℂ} (hα : α ≠ 0) (_hβ : β ≠ 0)
    (hplus : (p12Plus α β γ).discr = 0)
    (hminus : (p12Minus α β γ).discr = 0) :
    γ = 0 ∧ 4 * α * β = 1 := by
  have hplusDegree : (p12Plus α β γ).degree = 2 := by
    dsimp [p12Plus]
    compute_degree <;> norm_num [hα]
  have hminusDegree : (p12Minus α β γ).degree = 2 := by
    dsimp [p12Minus]
    compute_degree <;> norm_num [hα]
  have hp0 : (p12Plus α β γ).coeff 0 = -β := by
    norm_num [p12Plus, Polynomial.coeff_mul]
  have hp1 : (p12Plus α β γ).coeff 1 = γ + Complex.I := by
    norm_num [p12Plus, Polynomial.coeff_mul, antidiagonal_one]
  have hp2 : (p12Plus α β γ).coeff 2 = α := by
    norm_num [p12Plus, Polynomial.coeff_mul, antidiagonal_one,
      antidiagonal_two, Polynomial.coeff_X]
  have hm0 : (p12Minus α β γ).coeff 0 = -β := by
    norm_num [p12Minus, Polynomial.coeff_mul]
  have hm1 : (p12Minus α β γ).coeff 1 = γ - Complex.I := by
    norm_num [p12Minus, Polynomial.coeff_mul, antidiagonal_one]
  have hm2 : (p12Minus α β γ).coeff 2 = α := by
    norm_num [p12Minus, Polynomial.coeff_mul, antidiagonal_one,
      antidiagonal_two, Polynomial.coeff_X]
  rw [Polynomial.discr_of_degree_eq_two hplusDegree, hp0, hp1, hp2] at hplus
  rw [Polynomial.discr_of_degree_eq_two hminusDegree, hm0, hm1, hm2] at hminus
  have hγI : γ * Complex.I = 0 := by
    linear_combination (1 / 4) * hplus - (1 / 4) * hminus
  have hγ : γ = 0 := (mul_eq_zero.mp hγI).resolve_right Complex.I_ne_zero
  refine ⟨hγ, ?_⟩
  subst γ
  rw [zero_add, Complex.I_sq] at hplus
  linear_combination hplus

private theorem discr_eq_zero_of_associated_square
    {p d : ℂ[X]} (hpdeg : p.degree = 2)
    (hassoc : Associated (d^2) p) : p.discr = 0 := by
  obtain ⟨u, hu⟩ := hassoc
  have hp0 : p ≠ 0 := Polynomial.degree_ne_bot.mp (by simp [hpdeg])
  have hd0 : d ≠ 0 := by
    intro hd
    subst d
    simp at hu
    exact hp0 hu.symm
  have hnat : 2 * d.natDegree = 2 := by
    have h := Polynomial.natDegree_eq_of_degree_eq
      (Polynomial.degree_eq_degree_of_associated ⟨u, hu⟩)
    simpa [Polynomial.natDegree_pow,
      Polynomial.natDegree_eq_of_degree_eq_some hpdeg] using h
  have hdNat : d.natDegree = 1 := by omega
  have hdle : d.degree ≤ 1 := by
    rw [Polynomial.degree_eq_natDegree hd0, hdNat]
    norm_num
  let a := d.coeff 1
  let c := d.coeff 0
  have hdform : d = Polynomial.C a * Polynomial.X + Polynomial.C c := by
    simpa [a, c] using Polynomial.eq_X_add_C_of_degree_le_one hdle
  obtain ⟨k, _hk, hku⟩ := Polynomial.isUnit_iff.mp u.isUnit
  have hpCoeff0 : p.coeff 0 = k * c^2 := by
    rw [← hu, ← hku, hdform]
    norm_num [pow_two, Polynomial.coeff_mul]
    ring
  have hpCoeff1 : p.coeff 1 = 2 * k * a * c := by
    rw [← hu, ← hku, hdform]
    norm_num [pow_two, Polynomial.coeff_mul, antidiagonal_one]
    ring
  have hpCoeff2 : p.coeff 2 = k * a^2 := by
    rw [← hu, ← hku, hdform]
    norm_num [pow_two, Polynomial.coeff_mul, antidiagonal_one,
      antidiagonal_two, Polynomial.coeff_X]
    ring
  rw [Polynomial.discr_of_degree_eq_two hpdeg]
  rw [hpCoeff0, hpCoeff1, hpCoeff2]
  ring

private theorem p12_discriminants_zero_of_square
    {α β γ : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0)
    {r : ℂ[X]}
    (hsquare : p12Plus α β γ * p12Minus α β γ = r^2) :
    (p12Plus α β γ).discr = 0 ∧
      (p12Minus α β γ).discr = 0 := by
  have hplusDegree : (p12Plus α β γ).degree = 2 := by
    dsimp [p12Plus]
    compute_degree <;> norm_num [hα]
  have hminusDegree : (p12Minus α β γ).degree = 2 := by
    dsimp [p12Minus]
    compute_degree <;> norm_num [hα]
  have hcop := p12_explicit_factors_coprime (α := α) (γ := γ) hβ
  obtain ⟨dplus, hplus⟩ :=
    exists_associated_pow_of_mul_eq_pow' hcop hsquare
  have hsquare' : p12Minus α β γ * p12Plus α β γ = r^2 := by
    simpa [mul_comm] using hsquare
  obtain ⟨dminus, hminus⟩ :=
    exists_associated_pow_of_mul_eq_pow' hcop.symm hsquare'
  exact ⟨discr_eq_zero_of_associated_square hplusDegree hplus,
    discr_eq_zero_of_associated_square hminusDegree hminus⟩

private theorem square_factorization {α β γ : ℂ} {f R : RatFunc ℂ}
    (hform : f = RatFunc.C α * RatFunc.X - RatFunc.C β * RatFunc.X⁻¹ + RatFunc.C γ)
    (hsquare : R^2 = 1 + f^2) :
    ∃ r : ℂ[X], p12Plus α β γ * p12Minus α β γ = r^2 := by
  let P : ℂ[X] := p12Plus α β γ * p12Minus α β γ
  let g : RatFunc ℂ := RatFunc.X * R
  have hCI : (RatFunc.C Complex.I : RatFunc ℂ)^2 = -1 := by
    rw [← map_pow, Complex.I_sq, map_neg, map_one]
  have hmap : algebraMap ℂ[X] (RatFunc ℂ) P = g^2 := by
    dsimp [P, g, p12Plus, p12Minus]
    rw [mul_pow, hsquare, hform]
    simp only [map_mul, map_sub, map_add, map_pow, RatFunc.algebraMap_C,
      RatFunc.algebraMap_X]
    field_simp [RatFunc.X_ne_zero]
    let A : RatFunc ℂ := RatFunc.C α * RatFunc.X^2 - RatFunc.C β +
      RatFunc.X * RatFunc.C γ
    calc
      _ = A^2 - (RatFunc.X * RatFunc.C Complex.I)^2 := by
        dsimp [A]
        ring
      _ = RatFunc.X^2 + A^2 := by
        rw [mul_pow, hCI]
        ring
      _ = _ := by
        dsimp [A]
  have hint : IsIntegral ℂ[X] (g^2) := by
    rw [← hmap]
    exact isIntegral_algebraMap
  obtain ⟨r, hr⟩ :=
    IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
      (R := ℂ[X]) (K := RatFunc ℂ) (n := 2) (by norm_num) hint
  refine ⟨r, ?_⟩
  apply (RatFunc.algebraMap_injective ℂ)
  rw [map_pow, hr]
  exact hmap

end Geometry.Equichordal

theorem _root_.P2M_Sol_29d5aa3baee448e5b73f5b83c5c933f6.solution {α β γ : ℂ} {f R : RatFunc ℂ}
    (hα : α ≠ 0) (hβ : β ≠ 0)
    (hform : f = RatFunc.C α * RatFunc.X - RatFunc.C β * RatFunc.X⁻¹ + RatFunc.C γ)
    (hsquare : R^2 = 1 + f^2) :
    γ = 0 ∧ 4 * α * β = 1 := by
  obtain ⟨r, hr⟩ := square_factorization hform hsquare
  obtain ⟨hp, hm⟩ := p12_discriminants_zero_of_square hα hβ hr
  exact p12_coefficients hα hβ hp hm

