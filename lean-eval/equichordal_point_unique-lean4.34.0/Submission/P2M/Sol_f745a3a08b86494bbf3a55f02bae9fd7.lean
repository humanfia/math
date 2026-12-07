import Submission.P2M.Context_6577aab15a8a42b3ace4e428c0d43066
import Submission.Definitions.Def_Geometry_Equichordal_RationalDynamics
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic
import Submission.Theorems.Thm_Geometry_Equichordal_polynomial_pell_monomial_degree
                                                            
                                                
                                                          
                                              
                     
                                                                        

open Polynomial
open Geometry.Equichordal

private theorem ratfunc_denom_not_isRoot_of_num_isRoot
    (f : RatFunc ℂ) {a : ℂ} (hnum : f.num.IsRoot a) :
    ¬f.denom.IsRoot a := by
  intro hden
  obtain ⟨u, v, huv⟩ := RatFunc.isCoprime_num_denom f
  have h := congrArg (Polynomial.eval a) huv
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one] at h
  change Polynomial.eval a f.num = 0 at hnum
  change Polynomial.eval a f.denom = 0 at hden
  rw [hnum, hden] at h
  norm_num at h

theorem _root_.P2M_Sol_f745a3a08b86494bbf3a55f02bae9fd7.solution {W f R : RatFunc ℂ} (hW : W ≠ 0) (hfW : f * W = 1)
    (hzero0 : ratFiniteOrder 0 W = 1)
    (honly : ∀ a : ℂ, 0 < ratFiniteOrder a W → a = 0)
    (hsquare : R ^ 2 = 1 + f ^ 2) : ratOrderAtInfinity W = 1 := by
  have hnum : W.num ≠ 0 := RatFunc.num_ne_zero hW
  have hnumMultPos : 0 < Polynomial.rootMultiplicity 0 W.num := by
    dsimp [ratFiniteOrder] at hzero0
    omega
  have hnumRoot0 : W.num.IsRoot 0 :=
    (Polynomial.rootMultiplicity_pos hnum).1 hnumMultPos
  have hdenNotRoot0 : ¬W.denom.IsRoot 0 :=
    ratfunc_denom_not_isRoot_of_num_isRoot W hnumRoot0
  have hdenMult0 : Polynomial.rootMultiplicity 0 W.denom = 0 :=
    Polynomial.rootMultiplicity_eq_zero hdenNotRoot0
  have hnumMult0 : Polynomial.rootMultiplicity 0 W.num = 1 := by
    dsimp [ratFiniteOrder] at hzero0
    rw [hdenMult0] at hzero0
    omega
  have hrootUnique : ∀ z : ℂ, W.num.IsRoot z → z = 0 := by
    intro z hz
    have hdenNot : ¬W.denom.IsRoot z :=
      ratfunc_denom_not_isRoot_of_num_isRoot W hz
    have hdenMult : Polynomial.rootMultiplicity z W.denom = 0 :=
      Polynomial.rootMultiplicity_eq_zero hdenNot
    have hnumMult : 0 < Polynomial.rootMultiplicity z W.num :=
      (Polynomial.rootMultiplicity_pos hnum).2 hz
    apply honly z
    have hcast : (0 : ℤ) <
        (Polynomial.rootMultiplicity z W.num : ℤ) := by
      exact_mod_cast hnumMult
    dsimp [ratFiniteOrder]
    rw [hdenMult]
    simpa using hcast
  have hroots : W.num.roots = ({0} : Multiset ℂ) := by
    apply Multiset.ext.mpr
    intro z
    by_cases hz : z = 0
    · subst z
      simp only [Polynomial.count_roots, hnumMult0,
        Multiset.count_singleton_self]
    · have hnroot : ¬W.num.IsRoot z := fun h => hz (hrootUnique z h)
      rw [Polynomial.count_roots,
        Polynomial.rootMultiplicity_eq_zero hnroot]
      simp [hz]
  have hnatNum : W.num.natDegree = 1 := by
    have hcard := IsAlgClosed.card_roots_eq_natDegree (p := W.num)
    rw [hroots] at hcard
    simpa using hcard.symm
  have hdegNum : W.num.degree = 1 := by
    rw [Polynomial.degree_eq_natDegree hnum, hnatNum]
    norm_num
  have hcoeffNum0 : W.num.coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    exact hnumRoot0
  let c : ℂ := W.num.leadingCoeff
  have hc : c ≠ 0 := by
    dsimp [c]
    exact Polynomial.leadingCoeff_ne_zero.mpr hnum
  have hnumForm : W.num = Polynomial.C c * Polynomial.X := by
    calc
      W.num = Polynomial.C W.num.leadingCoeff * Polynomial.X +
          Polynomial.C (W.num.coeff 0) :=
        Polynomial.eq_X_add_C_of_degree_eq_one hdegNum
      _ = Polynomial.C c * Polynomial.X := by
        rw [hcoeffNum0]
        simp [c]
  have hCc : RatFunc.C c ≠ 0 := by
    simpa only [map_zero] using RatFunc.C_injective.ne hc
  have hfrac : f = algebraMap ℂ[X] (RatFunc ℂ) W.denom /
      (RatFunc.C c * RatFunc.X) := by
    calc
      f = W⁻¹ := eq_inv_of_mul_eq_one_left hfW
      _ = (algebraMap ℂ[X] (RatFunc ℂ) W.num /
          algebraMap ℂ[X] (RatFunc ℂ) W.denom)⁻¹ := by rw [RatFunc.num_div_denom]
      _ = _ := by
        rw [inv_div, hnumForm, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
  let g : RatFunc ℂ := RatFunc.C c * RatFunc.X * R
  have hmap : algebraMap ℂ[X] (RatFunc ℂ)
      (W.denom ^ 2 + C (c ^ 2) * X ^ 2) = g ^ 2 := by
    dsimp only [g]
    rw [mul_pow, hsquare, hfrac]
    simp only [map_add, map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
    field_simp [hCc, RatFunc.X_ne_zero]
    ring
  have hint : IsIntegral ℂ[X] (g ^ 2) := by
    rw [← hmap]
    exact isIntegral_algebraMap
  obtain ⟨q, hq⟩ :=
    IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
      (R := ℂ[X]) (K := RatFunc ℂ) (n := 2) (by norm_num) hint
  have hpoly : q ^ 2 = W.denom ^ 2 + C (c ^ 2) * X ^ 2 := by
    apply RatFunc.algebraMap_injective ℂ
    rw [map_pow, hq]
    exact hmap.symm
  have hden2 : W.denom.natDegree = 2 :=
    polynomial_pell_monomial_degree W.denom q (c ^ 2) 2
      (pow_ne_zero _ hc) (by norm_num) hdenNotRoot0 hpoly
  simp only [ratOrderAtInfinity, RatFunc.intDegree, hnatNum, hden2]
  norm_num

