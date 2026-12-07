import Submission.P2M.Context_8250aafdc8be43ffbd3bdb6200b68161
import Submission.Definitions.Def_Geometry_Equichordal_RationalDynamics
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic
import Submission.Theorems.Thm_Geometry_Equichordal_ratfunc_equichordal_forward_zero_orbit
                                                            
                                                
                                                    
                                                          
                                              
                     
                                                                               

open Polynomial
open Geometry.Equichordal

namespace Geometry.Equichordal

private theorem ratFiniteOrder_pos_isRoot
    {f : RatFunc ℂ} {a : ℂ} (h : 0 < ratFiniteOrder a f) :
    f.num.IsRoot a := by
  have hn : 0 < Polynomial.rootMultiplicity a f.num := by
    dsimp [ratFiniteOrder] at h
    omega
  exact (Polynomial.rootMultiplicity_pos'.mp hn).2

private theorem ratFiniteOrder_positive_set_finite
    {f : RatFunc ℂ} (hf : f ≠ 0) :
    Set.Finite {a : ℂ | 0 < ratFiniteOrder a f} := by
  apply (Polynomial.finite_setOfPred_isRoot (RatFunc.num_ne_zero hf)).subset
  intro a ha
  exact ratFiniteOrder_pos_isRoot ha

private theorem geometric_forward_injective
    {μ : ℝ} (hμ : μ ∈ Set.Ioo 0 1)
    {a : ℂ} (ha : a ≠ 0) :
    Function.Injective (fun n : ℕ => (μ : ℂ) ^ n * a) := by
  intro m n hmn
  have hp : (μ : ℂ) ^ m = (μ : ℂ) ^ n := by
    exact mul_right_cancel₀ ha hmn
  have hr : μ ^ m = μ ^ n := by
    exact_mod_cast hp
  exact (pow_right_strictAnti₀ hμ.1 hμ.2).injective hr

private theorem geometric_backward_injective
    {μ : ℝ} (hμ : μ ∈ Set.Ioo 0 1)
    {a : ℂ} (ha : a ≠ 0) :
    Function.Injective (fun n : ℕ => a / (μ : ℂ) ^ n) := by
  intro m n hmn
  have hμc : (μ : ℂ) ≠ 0 := by exact_mod_cast hμ.1.ne'
  have hp : (μ : ℂ) ^ m = (μ : ℂ) ^ n := by
    have hi : ((μ : ℂ) ^ m)⁻¹ = ((μ : ℂ) ^ n)⁻¹ := by
      apply mul_left_cancel₀ ha
      simpa only [div_eq_mul_inv] using hmn
    exact inv_injective hi
  have hr : μ ^ m = μ ^ n := by
    exact_mod_cast hp
  exact (pow_right_strictAnti₀ hμ.1 hμ.2).injective hr

private theorem ratfunc_eq_zero_of_geometric_zeros
    {μ : ℝ} (hμ : μ ∈ Set.Ioo 0 1)
    {W : RatFunc ℂ} {a : ℂ} (ha : a ≠ 0)
    (hzero : ∀ n : ℕ,
      0 < ratFiniteOrder ((μ : ℂ)^n * a) W) :
    W = 0 := by
  by_contra hW
  have hfinite := ratFiniteOrder_positive_set_finite hW
  have hrange : Set.range (fun n : ℕ => (μ : ℂ)^n * a) ⊆
      {z : ℂ | 0 < ratFiniteOrder z W} := by
    rintro z ⟨n, rfl⟩
    exact hzero n
  have hfiniteRange := hfinite.subset hrange
  exact (Set.infinite_range_of_injective
    (geometric_forward_injective hμ ha)).not_finite hfiniteRange

private theorem ratfunc_zero_has_backward_exit
    {μ : ℝ} (hμ : μ ∈ Set.Ioo 0 1)
    {W : RatFunc ℂ} (hW : W ≠ 0)
    {a : ℂ} (ha : a ≠ 0) (hzero : 0 < ratFiniteOrder a W) :
    ∃ n : ℕ,
      0 < ratFiniteOrder (a / (μ : ℂ)^n) W ∧
      ratFiniteOrder (a / (μ : ℂ)^(n+1)) W ≤ 0 := by
  by_contra hnone
  push Not at hnone
  have hall : ∀ n : ℕ, 0 < ratFiniteOrder (a / (μ : ℂ)^n) W := by
    intro n
    induction n with
    | zero => simpa using hzero
    | succ n ih =>
        exact hnone n ih
  have hfinite := ratFiniteOrder_positive_set_finite hW
  have hrange : Set.range (fun n : ℕ => a / (μ : ℂ)^n) ⊆
      {z : ℂ | 0 < ratFiniteOrder z W} := by
    rintro z ⟨n, rfl⟩
    exact hall n
  have hfiniteRange := hfinite.subset hrange
  exact (Set.infinite_range_of_injective
    (geometric_backward_injective hμ ha)).not_finite hfiniteRange

end Geometry.Equichordal

theorem _root_.P2M_Sol_7fd0d431f13a44e881a78b21c971245d.solution {μ b : ℝ} {X W D : RatFunc ℂ}
    (hμ : μ ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ioo 0 (1 / 2))
    (hP8 : RatIdentitiesP8 μ b X W D) (hW : W ≠ 0)
 :
    ∀ a : ℂ, 0 < ratFiniteOrder a W → a = 0 := by
  intro a hzero
  by_contra ha
  have hμc : (μ : ℂ) ≠ 0 := by exact_mod_cast hμ.1.ne'
  obtain ⟨n, hn, hnprev⟩ :=
    ratfunc_zero_has_backward_exit hμ hW ha hzero
  let a' : ℂ := a / (μ : ℂ) ^ n
  have ha' : a' ≠ 0 := div_ne_zero ha (pow_ne_zero n hμc)
  have hprev' : ratFiniteOrder (a' / (μ : ℂ)) W ≤ 0 := by
    have heq : a' / (μ : ℂ) = a / (μ : ℂ) ^ (n + 1) := by
      dsimp [a']
      rw [pow_succ]
      field_simp
    rw [heq]
    exact hnprev
  have horbit := ratfunc_equichordal_forward_zero_orbit hμ hb hP8 hW ha' hn hprev'
  exact hW (ratfunc_eq_zero_of_geometric_zeros hμ ha' horbit)

