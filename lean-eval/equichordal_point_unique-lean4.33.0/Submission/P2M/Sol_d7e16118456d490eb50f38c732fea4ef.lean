import Submission.P2M.Context_7ab0b2bb26774586857e52811512e016
import Submission.Definitions.Def_Geometry_Equichordal_RationalDynamics
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic
                                                            
                                                
                                                    
                                                          
                                              
                     

open Polynomial
open Geometry.Equichordal

namespace Geometry.Equichordal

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

private theorem polynomial_eq_quadratic_of_natDegree_eq_two
    (p : ℂ[X]) (hdeg : p.natDegree = 2) :
    p = Polynomial.C (p.coeff 2) * Polynomial.X ^ 2 +
      Polynomial.C (p.coeff 1) * Polynomial.X +
      Polynomial.C (p.coeff 0) := by
  rw [p.as_sum_range_C_mul_X_pow, hdeg]
  norm_num [Finset.sum_range_succ]
  ring

end Geometry.Equichordal

theorem _root_.P2M_Sol_d7e16118456d490eb50f38c732fea4ef.solution {W f : RatFunc ℂ} (hW : W ≠ 0) (hfW : f * W = 1)
    (hzero0 : ratFiniteOrder 0 W = 1)
    (hzeroInf : ratOrderAtInfinity W = 1)
    (honly : ∀ a : ℂ, 0 < ratFiniteOrder a W → a = 0) :
    ∃ α β γ : ℂ, α ≠ 0 ∧ β ≠ 0 ∧
      f = RatFunc.C α * RatFunc.X -
        RatFunc.C β * RatFunc.X⁻¹ + RatFunc.C γ := by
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
  have hintDegree : W.intDegree = -1 := by
    dsimp [ratOrderAtInfinity] at hzeroInf
    omega
  have hnatDen : W.denom.natDegree = 2 := by
    dsimp [RatFunc.intDegree] at hintDegree
    rw [hnatNum] at hintDegree
    omega
  let A : ℂ := W.denom.coeff 2
  let G : ℂ := W.denom.coeff 1
  let E : ℂ := W.denom.coeff 0
  have hdenForm : W.denom = Polynomial.C A * Polynomial.X ^ 2 +
      Polynomial.C G * Polynomial.X + Polynomial.C E := by
    simpa only [A, G, E] using
      polynomial_eq_quadratic_of_natDegree_eq_two W.denom hnatDen
  have hA : A ≠ 0 := by
    have hlc : W.denom.leadingCoeff ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr W.denom_ne_zero
    have hcoeff : W.denom.coeff W.denom.natDegree ≠ 0 := by
      simpa only [Polynomial.coeff_natDegree] using hlc
    simpa only [A, hnatDen] using hcoeff
  have hE : E ≠ 0 := by
    dsimp [E]
    rw [Polynomial.coeff_zero_eq_eval_zero]
    exact hdenNotRoot0
  let α : ℂ := A / c
  let β : ℂ := -(E / c)
  let γ : ℂ := G / c
  have hα : α ≠ 0 := div_ne_zero hA hc
  have hβ : β ≠ 0 := neg_ne_zero.mpr (div_ne_zero hE hc)
  have hCc : RatFunc.C c ≠ 0 := by
    simpa only [map_zero] using RatFunc.C_injective.ne hc
  have hCα : RatFunc.C α = RatFunc.C A / RatFunc.C c := by
    simp [α]
  have hCβ : RatFunc.C β = -(RatFunc.C E / RatFunc.C c) := by
    simp [β]
  have hCγ : RatFunc.C γ = RatFunc.C G / RatFunc.C c := by
    simp [γ]
  refine ⟨α, β, γ, hα, hβ, ?_⟩
  calc
    f = W⁻¹ := eq_inv_of_mul_eq_one_left hfW
    _ = (algebraMap ℂ[X] (RatFunc ℂ) W.num /
          algebraMap ℂ[X] (RatFunc ℂ) W.denom)⁻¹ := by
      rw [RatFunc.num_div_denom]
    _ = algebraMap ℂ[X] (RatFunc ℂ) W.denom /
          algebraMap ℂ[X] (RatFunc ℂ) W.num := by rw [inv_div]
    _ = RatFunc.C α * RatFunc.X - RatFunc.C β * RatFunc.X⁻¹ +
          RatFunc.C γ := by
      rw [hnumForm, hdenForm]
      simp only [map_add, map_mul, map_pow, RatFunc.algebraMap_C,
        RatFunc.algebraMap_X]
      rw [hCα, hCβ, hCγ]
      field_simp [hCc, RatFunc.X_ne_zero]
      ring

