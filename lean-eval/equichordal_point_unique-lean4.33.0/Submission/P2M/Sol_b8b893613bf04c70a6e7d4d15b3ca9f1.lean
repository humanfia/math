import Submission.P2M.Context_d4f776926b764cdfa93fdd75242a761e
import Submission.Definitions.Def_Geometry_Equichordal_RationalDynamics
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic
import Submission.Theorems.Thm_Geometry_Equichordal_ratfunc_equichordal_predecessor_order
                                                            
                                                
                                                    
                                                          
                                              
                     
                                                                              

open Polynomial
open Geometry.Equichordal

namespace Geometry.Equichordal

private theorem ratFiniteOrder_C
    (a c : ℂ) :
    ratFiniteOrder a (RatFunc.C c) = 0 := by
  simp [ratFiniteOrder]

private theorem ratFiniteOrder_mul
    (a : ℂ) {f g : RatFunc ℂ} (hf : f ≠ 0) (hg : g ≠ 0) :
    ratFiniteOrder a (f * g) =
      ratFiniteOrder a f + ratFiniteOrder a g := by
  have hfg : f * g ≠ 0 := mul_ne_zero hf hg
  have h := congrArg (Polynomial.rootMultiplicity a)
    (RatFunc.num_denom_mul f g)
  rw [Polynomial.rootMultiplicity_mul
      (mul_ne_zero (RatFunc.num_ne_zero hfg)
        (mul_ne_zero f.denom_ne_zero g.denom_ne_zero)),
    Polynomial.rootMultiplicity_mul
      (mul_ne_zero f.denom_ne_zero g.denom_ne_zero),
    Polynomial.rootMultiplicity_mul
      (mul_ne_zero
        (mul_ne_zero (RatFunc.num_ne_zero hf) (RatFunc.num_ne_zero hg))
        (f * g).denom_ne_zero),
    Polynomial.rootMultiplicity_mul
      (mul_ne_zero (RatFunc.num_ne_zero hf) (RatFunc.num_ne_zero hg))] at h
  dsimp [ratFiniteOrder]
  omega

private theorem ratFiniteOrder_neg
    (a : ℂ) {f : RatFunc ℂ} (hf : f ≠ 0) :
    ratFiniteOrder a (-f) = ratFiniteOrder a f := by
  calc
    ratFiniteOrder a (-f) =
        ratFiniteOrder a (RatFunc.C (-1 : ℂ) * f) := by simp
    _ = ratFiniteOrder a (RatFunc.C (-1 : ℂ)) + ratFiniteOrder a f :=
      ratFiniteOrder_mul a (by simp) hf
    _ = ratFiniteOrder a f := by
      rw [ratFiniteOrder_C a (-1 : ℂ)]
      omega

private theorem ratFiniteOrder_add_ge_min
    (a : ℂ) {f g : RatFunc ℂ}
    (hf : f ≠ 0) (hg : g ≠ 0) (hfg : f + g ≠ 0) :
    min (ratFiniteOrder a f) (ratFiniteOrder a g) ≤
      ratFiniteOrder a (f + g) := by
  let A : ℂ[X] := f.num * g.denom
  let B : ℂ[X] := f.denom * g.num
  have hA : A ≠ 0 := mul_ne_zero (RatFunc.num_ne_zero hf) g.denom_ne_zero
  have hB : B ≠ 0 := mul_ne_zero f.denom_ne_zero (RatFunc.num_ne_zero hg)
  have hAB : A + B ≠ 0 := by
    simpa only [A, B] using RatFunc.num_mul_denom_add_denom_mul_num_ne_zero hfg
  have hadd := Polynomial.rootMultiplicity_add a hAB
  have heq := congrArg (Polynomial.rootMultiplicity a)
    (RatFunc.num_denom_add f g)
  rw [Polynomial.rootMultiplicity_mul
      (mul_ne_zero (RatFunc.num_ne_zero hfg)
        (mul_ne_zero f.denom_ne_zero g.denom_ne_zero)),
    Polynomial.rootMultiplicity_mul
      (mul_ne_zero f.denom_ne_zero g.denom_ne_zero),
    Polynomial.rootMultiplicity_mul
      (mul_ne_zero hAB (f + g).denom_ne_zero)] at heq
  change min (Polynomial.rootMultiplicity a A)
      (Polynomial.rootMultiplicity a B) ≤
    Polynomial.rootMultiplicity a (A + B) at hadd
  rw [Polynomial.rootMultiplicity_mul hA,
    Polynomial.rootMultiplicity_mul hB] at hadd
  dsimp [ratFiniteOrder]
  by_cases hle :
      (Polynomial.rootMultiplicity a f.num : ℤ) -
          Polynomial.rootMultiplicity a f.denom ≤
        (Polynomial.rootMultiplicity a g.num : ℤ) -
          Polynomial.rootMultiplicity a g.denom
  · rw [min_eq_left hle]
    omega
  · rw [min_eq_right (le_of_not_ge hle)]
    omega

private theorem ratFiniteOrder_add_eq_left_of_lt
    (a : ℂ) {f g : RatFunc ℂ}
    (hf : f ≠ 0) (hg : g ≠ 0) (hfg : f + g ≠ 0)
    (hlt : ratFiniteOrder a f < ratFiniteOrder a g) :
    ratFiniteOrder a (f + g) = ratFiniteOrder a f := by
  have hforward := ratFiniteOrder_add_ge_min a hf hg hfg
  rw [min_eq_left hlt.le] at hforward
  have hback := ratFiniteOrder_add_ge_min a hfg (neg_ne_zero.mpr hg) (by
    simpa only [add_neg_cancel_right] using hf)
  rw [ratFiniteOrder_neg a hg] at hback
  have hcancel : f + g + -g = f := by ring
  rw [hcancel] at hback
  by_cases hsum : ratFiniteOrder a (f + g) ≤ ratFiniteOrder a g
  · rw [min_eq_left hsum] at hback
    omega
  · rw [min_eq_right (le_of_not_ge hsum)] at hback
    omega

private theorem ratFiniteOrder_add_nonneg
    (a : ℂ) {f g : RatFunc ℂ}
    (hf : f ≠ 0) (hg : g ≠ 0) (hfg : f + g ≠ 0)
    (hf0 : 0 ≤ ratFiniteOrder a f)
    (hg0 : 0 ≤ ratFiniteOrder a g) :
    0 ≤ ratFiniteOrder a (f + g) := by
  exact le_trans (le_min hf0 hg0)
    (ratFiniteOrder_add_ge_min a hf hg hfg)

private theorem ratFiniteOrder_div_algebraMap
    (a : ℂ) {p q : ℂ[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    ratFiniteOrder a
        (algebraMap ℂ[X] (RatFunc ℂ) p /
          algebraMap ℂ[X] (RatFunc ℂ) q) =
      (Polynomial.rootMultiplicity a p : ℤ) -
        Polynomial.rootMultiplicity a q := by
  let f : RatFunc ℂ :=
    algebraMap ℂ[X] (RatFunc ℂ) p /
      algebraMap ℂ[X] (RatFunc ℂ) q
  have hf : f ≠ 0 := div_ne_zero (RatFunc.algebraMap_ne_zero hp)
    (RatFunc.algebraMap_ne_zero hq)
  have heq : f.num * q = p * f.denom :=
    (RatFunc.num_mul_eq_mul_denom_iff hq).mpr rfl
  have h := congrArg (Polynomial.rootMultiplicity a) heq
  rw [Polynomial.rootMultiplicity_mul
      (mul_ne_zero (RatFunc.num_ne_zero hf) hq),
    Polynomial.rootMultiplicity_mul
      (mul_ne_zero hp f.denom_ne_zero)] at h
  change ratFiniteOrder a f = _
  dsimp [ratFiniteOrder]
  omega

private theorem scalePolynomial_injective
    (μ : ℂ) (hμ : μ ≠ 0) :
    Function.Injective (scalePolynomial μ) := by
  intro p q hpq
  rw [← sub_eq_zero]
  apply (Polynomial.comp_C_mul_X_eq_zero_iff
    (mem_nonZeroDivisors_iff_ne_zero.mpr hμ)).mp
  change scalePolynomial μ (p - q) = 0
  rw [map_sub, hpq, sub_self]

private theorem scaleRatFunc_injective
    (μ : ℂ) (hμ : μ ≠ 0) :
    Function.Injective (scaleRatFunc μ hμ) := by
  apply RatFunc.map_injective (scalePolynomial μ)
  · intro p hp
    rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
    exact (Polynomial.comp_C_mul_X_eq_zero_iff
      (mem_nonZeroDivisors_iff_ne_zero.mpr hμ)).not.mpr
        (mem_nonZeroDivisors_iff_ne_zero.mp hp)
  · exact scalePolynomial_injective μ hμ

private theorem scaleRatFunc_ne_zero
    (μ : ℂ) (hμ : μ ≠ 0) {f : RatFunc ℂ} (hf : f ≠ 0) :
    scaleRatFunc μ hμ f ≠ 0 := by
  simpa only [map_zero] using (scaleRatFunc_injective μ hμ).ne hf

private theorem ratFiniteOrder_scaleRatFunc
    (μ : ℂ) (hμ : μ ≠ 0) (a : ℂ) {f : RatFunc ℂ} (hf : f ≠ 0) :
    ratFiniteOrder a (scaleRatFunc μ hμ f) =
      ratFiniteOrder (μ * a) f := by
  have hsub : nonZeroDivisors (Polynomial ℂ) ≤
      (nonZeroDivisors (Polynomial ℂ)).comap (scalePolynomial μ) := by
    intro p hp
    rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
    exact (Polynomial.comp_C_mul_X_eq_zero_iff
      (mem_nonZeroDivisors_iff_ne_zero.mpr hμ)).not.mpr
        (mem_nonZeroDivisors_iff_ne_zero.mp hp)
  have hnum : scalePolynomial μ f.num ≠ 0 :=
    by simpa only [map_zero] using
      (scalePolynomial_injective μ hμ).ne (RatFunc.num_ne_zero hf)
  have hden : scalePolynomial μ f.denom ≠ 0 :=
    by simpa only [map_zero] using
      (scalePolynomial_injective μ hμ).ne f.denom_ne_zero
  have hmap := RatFunc.map_apply (scalePolynomial μ) hsub f
  change scaleRatFunc μ hμ f =
    algebraMap ℂ[X] (RatFunc ℂ) (scalePolynomial μ f.num) /
      algebraMap ℂ[X] (RatFunc ℂ) (scalePolynomial μ f.denom) at hmap
  rw [hmap, ratFiniteOrder_div_algebraMap a hnum hden]
  dsimp [scalePolynomial, ratFiniteOrder]
  have hunit : IsUnit μ := isUnit_iff_ne_zero.mpr hμ
  have hnumRoot := Polynomial.rootMultiplicity_comp_C_mul_X_add_C
    f.num μ 0 a hunit
  have hdenRoot := Polynomial.rootMultiplicity_comp_C_mul_X_add_C
    f.denom μ 0 a hunit
  simp only [map_zero, add_zero] at hnumRoot hdenRoot
  simpa only [add_zero] using congrArg₂ (fun m n : ℕ => (m : ℤ) - n)
    hnumRoot hdenRoot

private theorem ratfunc_denom_eval_ne_zero_of_order_nonneg
    (a : ℂ) {f : RatFunc ℂ} (_hf : f ≠ 0)
    (hord : 0 ≤ ratFiniteOrder a f) :
    Polynomial.eval a f.denom ≠ 0 := by
  intro hden
  have hdenRoot : f.denom.IsRoot a := hden
  have hnumEval : Polynomial.eval a f.num ≠ 0 := by
    intro hnum
    obtain ⟨u, v, huv⟩ := RatFunc.isCoprime_num_denom f
    have h := congrArg (Polynomial.eval a) huv
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one,
      hnum, hden, mul_zero, add_zero, zero_ne_one] at h
  have hnumRoot : ¬f.num.IsRoot a := hnumEval
  have hnumOrder : Polynomial.rootMultiplicity a f.num = 0 :=
    Polynomial.rootMultiplicity_eq_zero hnumRoot
  have hdenOrder : 0 < Polynomial.rootMultiplicity a f.denom :=
    (Polynomial.rootMultiplicity_pos f.denom_ne_zero).2 hdenRoot
  dsimp [ratFiniteOrder] at hord
  omega

private theorem ratfunc_eval_eq_zero_of_order_pos
    (a : ℂ) {f : RatFunc ℂ} (hf : f ≠ 0)
    (hord : 0 < ratFiniteOrder a f) :
    RatFunc.eval (RingHom.id ℂ) a f = 0 := by
  have hden := ratfunc_denom_eval_ne_zero_of_order_nonneg a hf hord.le
  have hdenRoot : ¬f.denom.IsRoot a := hden
  have hdenOrder : Polynomial.rootMultiplicity a f.denom = 0 :=
    Polynomial.rootMultiplicity_eq_zero hdenRoot
  have hnumOrder : 0 < Polynomial.rootMultiplicity a f.num := by
    dsimp [ratFiniteOrder] at hord
    omega
  have hnumRoot : f.num.IsRoot a :=
    (Polynomial.rootMultiplicity_pos (RatFunc.num_ne_zero hf)).1 hnumOrder
  unfold RatFunc.eval
  rw [show Polynomial.eval₂ (RingHom.id ℂ) a f.num = 0 by
    exact hnumRoot]
  exact zero_div _

private theorem ratFiniteOrder_eq_zero_of_eval_ne_zero
    (a : ℂ) {f : RatFunc ℂ} (hf : f ≠ 0)
    (hord : 0 ≤ ratFiniteOrder a f)
    (heval : RatFunc.eval (RingHom.id ℂ) a f ≠ 0) :
    ratFiniteOrder a f = 0 := by
  have hden := ratfunc_denom_eval_ne_zero_of_order_nonneg a hf hord
  have hnum : Polynomial.eval a f.num ≠ 0 := by
    intro hn
    apply heval
    unfold RatFunc.eval
    change Polynomial.eval a f.num / Polynomial.eval a f.denom = 0
    rw [hn]
    exact zero_div _
  have hnumRoot : ¬f.num.IsRoot a := hnum
  have hdenRoot : ¬f.denom.IsRoot a := hden
  rw [ratFiniteOrder, Polynomial.rootMultiplicity_eq_zero hnumRoot,
    Polynomial.rootMultiplicity_eq_zero hdenRoot]
  norm_num

private theorem ratfunc_eval_add_of_order_nonneg
    (a : ℂ) {f g : RatFunc ℂ}
    (hf : f ≠ 0) (hg : g ≠ 0)
    (hf0 : 0 ≤ ratFiniteOrder a f)
    (hg0 : 0 ≤ ratFiniteOrder a g) :
    RatFunc.eval (RingHom.id ℂ) a (f + g) =
      RatFunc.eval (RingHom.id ℂ) a f +
        RatFunc.eval (RingHom.id ℂ) a g :=
  RatFunc.eval_add (RingHom.id ℂ) a
    (ratfunc_denom_eval_ne_zero_of_order_nonneg a hf hf0)
    (ratfunc_denom_eval_ne_zero_of_order_nonneg a hg hg0)

private theorem ratfunc_eval_mul_of_order_nonneg
    (a : ℂ) {f g : RatFunc ℂ}
    (hf : f ≠ 0) (hg : g ≠ 0)
    (hf0 : 0 ≤ ratFiniteOrder a f)
    (hg0 : 0 ≤ ratFiniteOrder a g) :
    RatFunc.eval (RingHom.id ℂ) a (f * g) =
      RatFunc.eval (RingHom.id ℂ) a f *
        RatFunc.eval (RingHom.id ℂ) a g :=
  RatFunc.eval_mul (RingHom.id ℂ) a
    (ratfunc_denom_eval_ne_zero_of_order_nonneg a hf hf0)
    (ratfunc_denom_eval_ne_zero_of_order_nonneg a hg hg0)

private theorem ratfunc_eval_C (a c : ℂ) :
    RatFunc.eval (RingHom.id ℂ) a (RatFunc.C c) = c := by
  simp

private theorem ratfunc_eval_eq_div_poly
    (a : ℂ) {f : RatFunc ℂ} {p q : ℂ[X]}
    (hqeval : Polynomial.eval a q ≠ 0)
    (hden : Polynomial.eval a f.denom ≠ 0)
    (heq : f = algebraMap ℂ[X] (RatFunc ℂ) p /
      algebraMap ℂ[X] (RatFunc ℂ) q) :
    RatFunc.eval (RingHom.id ℂ) a f =
      Polynomial.eval a p / Polynomial.eval a q := by
  have hq : q ≠ 0 := by
    intro hq
    subst q
    simp at hqeval
  have hpoly : f.num * q = p * f.denom :=
    (RatFunc.num_mul_eq_mul_denom_iff hq).mpr heq
  have hev := congrArg (Polynomial.eval a) hpoly
  simp only [Polynomial.eval_mul] at hev
  unfold RatFunc.eval
  change Polynomial.eval a f.num / Polynomial.eval a f.denom = _
  field_simp [hden, hqeval]
  simpa only [mul_comm] using hev

private theorem ratfunc_eval_scaleRatFunc
    (μ : ℂ) (hμ : μ ≠ 0) (a : ℂ) {f : RatFunc ℂ} (hf : f ≠ 0)
    (hord : 0 ≤ ratFiniteOrder (μ * a) f) :
    RatFunc.eval (RingHom.id ℂ) a (scaleRatFunc μ hμ f) =
      RatFunc.eval (RingHom.id ℂ) (μ * a) f := by
  have hsub : nonZeroDivisors (Polynomial ℂ) ≤
      (nonZeroDivisors (Polynomial ℂ)).comap (scalePolynomial μ) := by
    intro p hp
    rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
    exact (Polynomial.comp_C_mul_X_eq_zero_iff
      (mem_nonZeroDivisors_iff_ne_zero.mpr hμ)).not.mpr
        (mem_nonZeroDivisors_iff_ne_zero.mp hp)
  have hmap := RatFunc.map_apply (scalePolynomial μ) hsub f
  change scaleRatFunc μ hμ f =
    algebraMap ℂ[X] (RatFunc ℂ) (scalePolynomial μ f.num) /
      algebraMap ℂ[X] (RatFunc ℂ) (scalePolynomial μ f.denom) at hmap
  have hscaledOrder : 0 ≤ ratFiniteOrder a (scaleRatFunc μ hμ f) := by
    rw [ratFiniteOrder_scaleRatFunc μ hμ a hf]
    exact hord
  have hscaledDen := ratfunc_denom_eval_ne_zero_of_order_nonneg a
    (scaleRatFunc_ne_zero μ hμ hf) hscaledOrder
  have horiginalDen := ratfunc_denom_eval_ne_zero_of_order_nonneg (μ * a) hf hord
  have hrawDen : Polynomial.eval a (scalePolynomial μ f.denom) ≠ 0 := by
    dsimp [scalePolynomial]
    rw [Polynomial.eval_comp]
    simpa using horiginalDen
  rw [ratfunc_eval_eq_div_poly a hrawDen hscaledDen hmap]
  unfold RatFunc.eval
  change Polynomial.eval a (scalePolynomial μ f.num) /
      Polynomial.eval a (scalePolynomial μ f.denom) =
    Polynomial.eval (μ * a) f.num / Polynomial.eval (μ * a) f.denom
  dsimp [scalePolynomial]
  simp only [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]

private theorem ratfunc_eval_neg_of_order_nonneg
    (a : ℂ) {f : RatFunc ℂ} (hf : f ≠ 0)
    (hf0 : 0 ≤ ratFiniteOrder a f) :
    RatFunc.eval (RingHom.id ℂ) a (-f) =
      -RatFunc.eval (RingHom.id ℂ) a f := by
  calc
    RatFunc.eval (RingHom.id ℂ) a (-f) =
        RatFunc.eval (RingHom.id ℂ) a (RatFunc.C (-1 : ℂ) * f) := by simp
    _ = RatFunc.eval (RingHom.id ℂ) a (RatFunc.C (-1 : ℂ)) *
        RatFunc.eval (RingHom.id ℂ) a f :=
      ratfunc_eval_mul_of_order_nonneg a (by simp) hf
        (by rw [ratFiniteOrder_C a (-1 : ℂ)]) hf0
    _ = _ := by rw [ratfunc_eval_C]; ring

private theorem ratfunc_eval_sub_of_order_nonneg
    (a : ℂ) {f g : RatFunc ℂ}
    (hf : f ≠ 0) (hg : g ≠ 0)
    (hf0 : 0 ≤ ratFiniteOrder a f)
    (hg0 : 0 ≤ ratFiniteOrder a g) :
    RatFunc.eval (RingHom.id ℂ) a (f - g) =
      RatFunc.eval (RingHom.id ℂ) a f -
        RatFunc.eval (RingHom.id ℂ) a g := by
  rw [sub_eq_add_neg, ratfunc_eval_add_of_order_nonneg a hf
    (neg_ne_zero.mpr hg) hf0 (by rw [ratFiniteOrder_neg a hg]; exact hg0)]
  rw [ratfunc_eval_neg_of_order_nonneg a hg hg0]
  rfl

private theorem ratFiniteOrder_pos_ne_zero
    (a : ℂ) {f : RatFunc ℂ} (h : 0 < ratFiniteOrder a f) :
    f ≠ 0 := by
  intro hf
  subst f
  rw [ratFiniteOrder, RatFunc.num_zero, RatFunc.denom_zero,
    Polynomial.rootMultiplicity_zero,
    show (1 : ℂ[X]) = Polynomial.C 1 by simp,
    Polynomial.rootMultiplicity_C] at h
  norm_num at h

private def IsAxialValue (b : ℝ) (x : ℂ) : Prop :=
  (∃ k : ℤ, x = ((-b + 2 * (k : ℝ) : ℝ) : ℂ)) ∨
    (∃ k : ℤ, x = ((b + (2 * (k : ℝ) + 1) : ℝ) : ℂ))

private theorem isAxialValue_initial (b : ℝ) :
    IsAxialValue b (-(b : ℂ)) := by
  left
  refine ⟨0, ?_⟩
  norm_num

private theorem IsAxialValue.step
    {b : ℝ} {x d : ℂ} (hx : IsAxialValue b x)
    (hd : d = 1 ∨ d = -1) :
    IsAxialValue b (-x + d) := by
  rcases hx with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;>
    rcases hd with rfl | rfl
  · right
    refine ⟨-k, ?_⟩
    push_cast
    ring
  · right
    refine ⟨-k - 1, ?_⟩
    push_cast
    ring
  · left
    refine ⟨-k, ?_⟩
    push_cast
    ring
  · left
    refine ⟨-k - 1, ?_⟩
    push_cast
    ring

private theorem IsAxialValue.ne_b
    {b : ℝ} (hb : b ∈ Set.Ioo 0 (1 / 2))
    {x : ℂ} (hx : IsAxialValue b x) :
    x ≠ (b : ℂ) := by
  intro hxb
  rcases hx with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hr0 : -b + 2 * (k : ℝ) = b := by
      exact_mod_cast hk.symm.trans hxb
    have hr : (k : ℝ) = b := by linarith
    by_cases hk0 : k ≤ 0
    · have : (k : ℝ) ≤ 0 := by exact_mod_cast hk0
      linarith [hb.1]
    · have hk1 : 1 ≤ k := by omega
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      linarith [hb.2]
  · have hr0 : b + (2 * (k : ℝ) + 1) = b := by
      exact_mod_cast hk.symm.trans hxb
    have hzR : 2 * (k : ℝ) + 1 = 0 := by linarith
    have hz : (2 * k + 1 : ℤ) = 0 := by exact_mod_cast hzR
    omega

private theorem p8_forward_step
    {μ b : ℝ} {X W D : RatFunc ℂ}
    (hμ : μ ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ioo 0 (1 / 2))
    (hP8 : RatIdentitiesP8 μ b X W D)
    (hW : W ≠ 0) (hX : X ≠ 0)
    {z : ℂ}
    (hWzero : 0 < ratFiniteOrder z W)
    (hXfinite : 0 ≤ ratFiniteOrder z X)
    (hvalue : IsAxialValue b
      (RatFunc.eval (RingHom.id ℂ) z X)) :
    0 < ratFiniteOrder ((μ : ℂ) * z) W ∧
      0 ≤ ratFiniteOrder ((μ : ℂ) * z) X ∧
      IsAxialValue b
        (RatFunc.eval (RingHom.id ℂ) ((μ : ℂ) * z) X) := by
  have hμc : (μ : ℂ) ≠ 0 := by exact_mod_cast hμ.1.ne'
  have hbc : (b : ℂ) ≠ 0 := by exact_mod_cast hb.1.ne'
  let Xs : RatFunc ℂ := scaleRatFunc (μ : ℂ) hμc X
  let Ws : RatFunc ℂ := scaleRatFunc (μ : ℂ) hμc W
  let B : RatFunc ℂ := RatFunc.C (b : ℂ)
  let U : RatFunc ℂ := 1 + W ^ 2
  have hB : B ≠ 0 := by
    dsimp [B]
    simpa only [map_zero] using RatFunc.C_injective.ne hbc
  have hXs : Xs ≠ 0 := scaleRatFunc_ne_zero _ hμc hX
  have hWs : Ws ≠ 0 := scaleRatFunc_ne_zero _ hμc hW
  have hD : D ≠ 0 := by
    intro hDz
    have h := hP8.direction
    rw [hDz, zero_pow (by omega), zero_mul] at h
    exact zero_ne_one h
  have hWsq : W ^ 2 ≠ 0 := pow_ne_zero 2 hW
  have hU : U ≠ 0 := by
    intro hUz
    have h := hP8.direction
    change D ^ 2 * U = 1 at h
    rw [hUz, mul_zero] at h
    exact zero_ne_one h
  have hOne : (1 : RatFunc ℂ) ≠ 0 := one_ne_zero
  have hOneOrder : ratFiniteOrder z (1 : RatFunc ℂ) = 0 := by
    simpa only [map_one] using ratFiniteOrder_C z (1 : ℂ)
  have hWsqOrder : ratFiniteOrder z (W ^ 2) =
      2 * ratFiniteOrder z W := by
    simpa only [pow_two, two_mul] using ratFiniteOrder_mul z hW hW
  have hUOrder : ratFiniteOrder z U = 0 := by
    have hlt : ratFiniteOrder z (1 : RatFunc ℂ) <
        ratFiniteOrder z (W ^ 2) := by
      rw [hOneOrder, hWsqOrder]
      omega
    dsimp [U]
    rw [ratFiniteOrder_add_eq_left_of_lt z hOne hWsq hU hlt,
      hOneOrder]
  have hDsq : D ^ 2 ≠ 0 := pow_ne_zero 2 hD
  have hDsqOrder : ratFiniteOrder z (D ^ 2) =
      2 * ratFiniteOrder z D := by
    simpa only [pow_two, two_mul] using ratFiniteOrder_mul z hD hD
  have hDOrder : ratFiniteOrder z D = 0 := by
    have hord : ratFiniteOrder z (D ^ 2) + ratFiniteOrder z U =
        ratFiniteOrder z (1 : RatFunc ℂ) := by
      calc
        ratFiniteOrder z (D ^ 2) + ratFiniteOrder z U =
            ratFiniteOrder z (D ^ 2 * U) :=
          (ratFiniteOrder_mul z hDsq hU).symm
        _ = ratFiniteOrder z (1 : RatFunc ℂ) := by
          congr 1
          exact hP8.direction
    rw [hDsqOrder, hUOrder, hOneOrder] at hord
    omega
  have hWeval : RatFunc.eval (RingHom.id ℂ) z W = 0 :=
    ratfunc_eval_eq_zero_of_order_pos z hW hWzero
  have hWsqEval : RatFunc.eval (RingHom.id ℂ) z (W ^ 2) = 0 := by
    calc
      RatFunc.eval (RingHom.id ℂ) z (W ^ 2) =
          RatFunc.eval (RingHom.id ℂ) z W *
            RatFunc.eval (RingHom.id ℂ) z W := by
        simpa only [pow_two] using
          ratfunc_eval_mul_of_order_nonneg z hW hW hWzero.le hWzero.le
      _ = 0 := by rw [hWeval, zero_mul]
  have hUeval : RatFunc.eval (RingHom.id ℂ) z U = 1 := by
    dsimp [U]
    calc
      RatFunc.eval (RingHom.id ℂ) z (1 + W ^ 2) =
          RatFunc.eval (RingHom.id ℂ) z (1 : RatFunc ℂ) +
            RatFunc.eval (RingHom.id ℂ) z (W ^ 2) :=
        ratfunc_eval_add_of_order_nonneg z hOne hWsq hOneOrder.ge
          (by rw [hWsqOrder]; omega)
      _ = 1 := by rw [hWsqEval]; simp
  have hDsqEval : RatFunc.eval (RingHom.id ℂ) z (D ^ 2) =
      RatFunc.eval (RingHom.id ℂ) z D ^ 2 := by
    simpa only [pow_two] using
      ratfunc_eval_mul_of_order_nonneg z hD hD hDOrder.ge hDOrder.ge
  have hDevalSq : RatFunc.eval (RingHom.id ℂ) z D ^ 2 = 1 := by
    have heval : RatFunc.eval (RingHom.id ℂ) z (D ^ 2 * U) =
        RatFunc.eval (RingHom.id ℂ) z (1 : RatFunc ℂ) :=
      congrArg _ hP8.direction
    rw [ratfunc_eval_mul_of_order_nonneg z hDsq hU
      (by rw [hDsqOrder, hDOrder]; norm_num) hUOrder.ge,
      hDsqEval, hUeval] at heval
    simpa using heval
  have hDsign : RatFunc.eval (RingHom.id ℂ) z D = 1 ∨
      RatFunc.eval (RingHom.id ℂ) z D = -1 := by
    apply eq_or_eq_neg_of_sq_eq_sq
    simpa using hDevalSq
  have hRhs : -X + D ≠ 0 := by
    rw [← hP8.xShift]
    exact hXs
  have hXsFinite : 0 ≤ ratFiniteOrder z Xs := by
    have h := ratFiniteOrder_add_nonneg z (neg_ne_zero.mpr hX) hD hRhs
      (by rw [ratFiniteOrder_neg z hX]; exact hXfinite) hDOrder.ge
    rw [← hP8.xShift] at h
    exact h
  have hXsEval : RatFunc.eval (RingHom.id ℂ) z Xs =
      -RatFunc.eval (RingHom.id ℂ) z X +
        RatFunc.eval (RingHom.id ℂ) z D := by
    calc
      RatFunc.eval (RingHom.id ℂ) z Xs =
          RatFunc.eval (RingHom.id ℂ) z (-X + D) := congrArg _ hP8.xShift
      _ = RatFunc.eval (RingHom.id ℂ) z (-X) +
          RatFunc.eval (RingHom.id ℂ) z D :=
        ratfunc_eval_add_of_order_nonneg z (neg_ne_zero.mpr hX) hD
          (by rw [ratFiniteOrder_neg z hX]; exact hXfinite) hDOrder.ge
      _ = _ := by rw [ratfunc_eval_neg_of_order_nonneg z hX hXfinite]
  have hXsValue : IsAxialValue b
      (RatFunc.eval (RingHom.id ℂ) z Xs) := by
    rw [hXsEval]
    exact hvalue.step hDsign
  have hminusEval : RatFunc.eval (RingHom.id ℂ) z (Xs - B) =
      RatFunc.eval (RingHom.id ℂ) z Xs - (b : ℂ) := by
    rw [ratfunc_eval_sub_of_order_nonneg z hXs hB hXsFinite
      (by rw [ratFiniteOrder_C z (b : ℂ)])]
    rw [ratfunc_eval_C]
  have hminusEvalNe : RatFunc.eval (RingHom.id ℂ) z (Xs - B) ≠ 0 := by
    rw [hminusEval]
    exact sub_ne_zero.mpr (hXsValue.ne_b hb)
  have hminus : Xs - B ≠ 0 := by
    intro hm
    apply hminusEvalNe
    rw [hm]
    exact RatFunc.eval_zero _ _
  have hminusAdd : Xs + -B ≠ 0 := by
    simpa only [sub_eq_add_neg] using hminus
  have hminusFinite : 0 ≤ ratFiniteOrder z (Xs - B) := by
    simpa only [sub_eq_add_neg] using
      ratFiniteOrder_add_nonneg z hXs (neg_ne_zero.mpr hB) hminusAdd
        hXsFinite (by rw [ratFiniteOrder_neg z hB,
          ratFiniteOrder_C z (b : ℂ)])
  have hminusOrder : ratFiniteOrder z (Xs - B) = 0 :=
    ratFiniteOrder_eq_zero_of_eval_ne_zero z hminus hminusFinite hminusEvalNe
  have hplus : Xs + B ≠ 0 := by
    intro hp
    have hz : (Xs - B) * Ws = 0 := by rw [hP8.cross, hp, zero_mul]
    exact hminus ((mul_eq_zero.mp hz).resolve_right hWs)
  have hplusFinite : 0 ≤ ratFiniteOrder z (Xs + B) :=
    ratFiniteOrder_add_nonneg z hXs hB hplus hXsFinite
      (by rw [ratFiniteOrder_C z (b : ℂ)])
  have hcrossOrder :
      ratFiniteOrder z (Xs - B) + ratFiniteOrder z Ws =
        ratFiniteOrder z (Xs + B) + ratFiniteOrder z W := by
    calc
      ratFiniteOrder z (Xs - B) + ratFiniteOrder z Ws =
          ratFiniteOrder z ((Xs - B) * Ws) :=
        (ratFiniteOrder_mul z hminus hWs).symm
      _ = ratFiniteOrder z ((Xs + B) * W) := congrArg _ hP8.cross
      _ = ratFiniteOrder z (Xs + B) + ratFiniteOrder z W :=
        ratFiniteOrder_mul z hplus hW
  have hWsPos : 0 < ratFiniteOrder z Ws := by
    rw [hminusOrder] at hcrossOrder
    omega
  have hWnext : 0 < ratFiniteOrder ((μ : ℂ) * z) W := by
    rw [← ratFiniteOrder_scaleRatFunc (μ : ℂ) hμc z hW]
    exact hWsPos
  have hXnext : 0 ≤ ratFiniteOrder ((μ : ℂ) * z) X := by
    rw [← ratFiniteOrder_scaleRatFunc (μ : ℂ) hμc z hX]
    exact hXsFinite
  have hXsEvalNext : RatFunc.eval (RingHom.id ℂ) z Xs =
      RatFunc.eval (RingHom.id ℂ) ((μ : ℂ) * z) X := by
    dsimp [Xs]
    exact ratfunc_eval_scaleRatFunc (μ : ℂ) hμc z hX hXnext
  exact ⟨hWnext, hXnext, by rw [← hXsEvalNext]; exact hXsValue⟩

end Geometry.Equichordal

theorem _root_.P2M_Sol_b8b893613bf04c70a6e7d4d15b3ca9f1.solution {μ b : ℝ} {X W D : RatFunc ℂ}
    (hμ : μ ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ioo 0 (1 / 2))
    (hP8 : RatIdentitiesP8 μ b X W D) (hW : W ≠ 0)
    {a : ℂ} (ha : a ≠ 0)
    (hzero : 0 < ratFiniteOrder a W)
    (hprev : ratFiniteOrder (a / (μ : ℂ)) W ≤ 0) :
    ∀ n : ℕ, 0 < ratFiniteOrder ((μ : ℂ) ^ n * a) W := by
  obtain ⟨hXfinite, hXplusPos⟩ :=
    ratfunc_equichordal_predecessor_order hμ hb hP8 hW ha hzero hprev
  have hbc : (b : ℂ) ≠ 0 := by exact_mod_cast hb.1.ne'
  let B : RatFunc ℂ := RatFunc.C (b : ℂ)
  have hB : B ≠ 0 := by
    dsimp [B]
    simpa only [map_zero] using RatFunc.C_injective.ne hbc
  have hXplus : X + B ≠ 0 := by
    exact ratFiniteOrder_pos_ne_zero a hXplusPos
  have hX : X ≠ 0 := by
    intro hXzero
    have h := hXplusPos
    rw [hXzero, zero_add, ratFiniteOrder_C a (b : ℂ)] at h
    omega
  have hXplusEval : RatFunc.eval (RingHom.id ℂ) a (X + B) = 0 :=
    ratfunc_eval_eq_zero_of_order_pos a hXplus hXplusPos
  have hEvalAdd := ratfunc_eval_add_of_order_nonneg a hX hB hXfinite
    (by rw [ratFiniteOrder_C a (b : ℂ)])
  have hXeval : RatFunc.eval (RingHom.id ℂ) a X = -(b : ℂ) := by
    rw [hXplusEval, ratfunc_eval_C] at hEvalAdd
    linear_combination -hEvalAdd
  have hInitialValue : IsAxialValue b
      (RatFunc.eval (RingHom.id ℂ) a X) := by
    rw [hXeval]
    exact isAxialValue_initial b
  have hall : ∀ n : ℕ,
      0 < ratFiniteOrder ((μ : ℂ) ^ n * a) W ∧
      0 ≤ ratFiniteOrder ((μ : ℂ) ^ n * a) X ∧
      IsAxialValue b
        (RatFunc.eval (RingHom.id ℂ) ((μ : ℂ) ^ n * a) X) := by
    intro n
    induction n with
    | zero =>
        simpa using ⟨hzero, hXfinite, hInitialValue⟩
    | succ n ih =>
        simpa only [pow_succ, mul_assoc, mul_left_comm, mul_comm] using
          p8_forward_step hμ hb hP8 hW hX ih.1 ih.2.1 ih.2.2
  exact fun n => (hall n).1

