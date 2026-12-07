import Submission.P2M.Context_adb873df51364381869f0da682e1e833
import Submission.Definitions.Def_Geometry_Equichordal_RationalDynamics
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic
                                                            
                                                
                                                          
                                              
                     

open Polynomial Geometry.Equichordal

theorem _root_.P2M_Sol_24429ccb38ac4b1799f0fdc30eb70180.solution (W R : RatFunc ℂ) (hW : W ≠ 0)
    (hzero : ∀ a : ℂ, ratFiniteOrder a W ≤ 0)
    (hsquare : R ^ 2 = 1 + (W⁻¹) ^ 2) :
    ∃ c : ℂ, W = RatFunc.C c := by
  have hnum : W.num ≠ 0 := RatFunc.num_ne_zero hW
  have hnoroot : ∀ a : ℂ, ¬W.num.IsRoot a := by
    intro a ha
    have hden : ¬W.denom.IsRoot a := by
      intro hd
      obtain ⟨u, v, huv⟩ := RatFunc.isCoprime_num_denom W
      have he := congrArg (Polynomial.eval a) huv
      simp only [eval_add, eval_mul, eval_one, IsRoot.def.mp ha,
        IsRoot.def.mp hd, mul_zero, zero_add] at he
      exact zero_ne_one he
    have hn : 0 < W.num.rootMultiplicity a := (rootMultiplicity_pos hnum).mpr ha
    have hh := hzero a
    simp only [ratFiniteOrder, rootMultiplicity_eq_zero hden, Nat.cast_zero, sub_zero] at hh
    omega
  have hdeg : W.num.natDegree = 0 := by
    by_contra hh
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_root W.num (by
      intro hd
      exact hh (natDegree_eq_zero_iff_degree_le_zero.mpr hd.le))
    exact hnoroot a ha
  let c : ℂ := W.num.coeff 0
  have hnform : W.num = C c := eq_C_of_natDegree_eq_zero hdeg
  have hc : c ≠ 0 := by
    intro hz
    exact hnum (by simpa only [hz, map_zero] using hnform)
  let p : ℂ[X] := C c⁻¹ * W.denom
  have hp : W⁻¹ = algebraMap ℂ[X] (RatFunc ℂ) p := by
    rw [← RatFunc.num_div_denom W, inv_div, hnform]
    simp only [p, map_mul, RatFunc.algebraMap_C, map_inv₀, div_eq_mul_inv]
    ring
  have hint : IsIntegral ℂ[X] (R ^ 2) := by
    rw [hsquare, hp]
    exact isIntegral_one.add (isIntegral_algebraMap.pow 2)
  obtain ⟨q, hq⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (R := ℂ[X]) (K := RatFunc ℂ) (n := 2) (by norm_num) hint
  have hpoly : q ^ 2 = 1 + p ^ 2 := by
    apply RatFunc.algebraMap_injective ℂ
    simpa only [map_pow, map_add, map_one, hq, ← hp] using hsquare
  have hfac : (q - p) * (q + p) = 1 := by linear_combination hpoly
  have hm : IsUnit (q - p) := isUnit_iff_exists_inv.mpr ⟨q + p, hfac⟩
  have hh : IsUnit (q + p) := isUnit_iff_exists_inv.mpr
    ⟨q - p, by simpa only [mul_comm] using hfac⟩
  obtain ⟨a, _, ha⟩ := Polynomial.isUnit_iff.mp hm
  obtain ⟨b, _, hb⟩ := Polynomial.isUnit_iff.mp hh
  have hpconst : p = C ((b - a) / 2) := by
    have he : C (2 : ℂ) * p = C (b - a) := by
      rw [map_sub, C_ofNat]
      linear_combination hb.symm - ha.symm
    apply (mul_left_cancel₀ (C_ne_zero.mpr (by norm_num : (2 : ℂ) ≠ 0)))
    rw [he, ← map_mul]
    congr 1
    ring
  refine ⟨((b - a) / 2)⁻¹, ?_⟩
  have hw := congrArg (fun r : RatFunc ℂ => r⁻¹) hp
  simpa only [hpconst, RatFunc.algebraMap_C, inv_inv, map_inv₀] using hw

