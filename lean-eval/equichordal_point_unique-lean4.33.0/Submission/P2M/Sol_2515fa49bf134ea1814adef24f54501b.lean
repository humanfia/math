import Submission.P2M.Context_c8352b76f99e41408d2535b26605737b
import Submission.Definitions.Def_Geometry_Equichordal_RationalDynamics
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic
                                                            
                                                
                                                    
                                                          
                                              
                     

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

private theorem scaleRatFunc_algebraMap_local
    (μ : ℂ) (hμ : μ ≠ 0) (p : ℂ[X]) :
    scaleRatFunc μ hμ (algebraMap ℂ[X] (RatFunc ℂ) p) =
      algebraMap ℂ[X] (RatFunc ℂ) (scalePolynomial μ p) := by
  have hsub : nonZeroDivisors (Polynomial ℂ) ≤
      (nonZeroDivisors (Polynomial ℂ)).comap (scalePolynomial μ) := by
    intro q hq
    rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
    exact (Polynomial.comp_C_mul_X_eq_zero_iff
      (mem_nonZeroDivisors_iff_ne_zero.mpr hμ)).not.mpr
        (mem_nonZeroDivisors_iff_ne_zero.mp hq)
  change RatFunc.mapRingHom (scalePolynomial μ) hsub
      (algebraMap ℂ[X] (RatFunc ℂ) p) = _
  rw [RatFunc.coe_mapRingHom_eq_coe_map]
  calc
    RatFunc.map (scalePolynomial μ) hsub
        (algebraMap ℂ[X] (RatFunc ℂ) p) =
      RatFunc.map (scalePolynomial μ) hsub
        (algebraMap ℂ[X] (RatFunc ℂ) p /
          algebraMap ℂ[X] (RatFunc ℂ) (1 : ℂ[X])) := by simp
    _ = algebraMap ℂ[X] (RatFunc ℂ) (scalePolynomial μ p) /
        algebraMap ℂ[X] (RatFunc ℂ) (scalePolynomial μ 1) :=
      RatFunc.map_apply_div (scalePolynomial μ) hsub p 1
    _ = _ := by simp

private theorem scaleRatFunc_C_local
    (μ : ℂ) (hμ : μ ≠ 0) (c : ℂ) :
    scaleRatFunc μ hμ (RatFunc.C c) = RatFunc.C c := by
  rw [← RatFunc.algebraMap_C]
  rw [scaleRatFunc_algebraMap_local]
  simp [scalePolynomial, Polynomial.compRingHom]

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

end Geometry.Equichordal

theorem _root_.P2M_Sol_2515fa49bf134ea1814adef24f54501b.solution {μ b : ℝ} {X W D : RatFunc ℂ}
    (hμ : μ ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ioo 0 (1/2))
    (hP8 : RatIdentitiesP8 μ b X W D) (hW : W ≠ 0)
    {a : ℂ} (ha : a ≠ 0)
    (hzero : 0 < ratFiniteOrder a W)
    (hprev : ratFiniteOrder (a / (μ : ℂ)) W ≤ 0) :
    0 ≤ ratFiniteOrder a X ∧
      0 < ratFiniteOrder a (X + RatFunc.C (b : ℂ)) := by
  have hμc : (μ : ℂ) ≠ 0 := by exact_mod_cast hμ.1.ne'
  have hbc : (b : ℂ) ≠ 0 := by exact_mod_cast hb.1.ne'
  let y : ℂ := a / (μ : ℂ)
  let Xs : RatFunc ℂ := scaleRatFunc (μ : ℂ) hμc X
  let Ws : RatFunc ℂ := scaleRatFunc (μ : ℂ) hμc W
  let B : RatFunc ℂ := RatFunc.C (b : ℂ)
  have hy : (μ : ℂ) * y = a := by
    dsimp [y]
    field_simp
  have hB : B ≠ 0 := by
    dsimp [B]
    simpa only [map_zero] using RatFunc.C_injective.ne hbc
  have hWs : Ws ≠ 0 := scaleRatFunc_ne_zero _ hμc hW
  have hWsOrder : ratFiniteOrder y Ws = ratFiniteOrder a W := by
    dsimp [Ws]
    rw [ratFiniteOrder_scaleRatFunc (μ : ℂ) hμc y hW, hy]
  have hWOrder : ratFiniteOrder y W =
      ratFiniteOrder (a / (μ : ℂ)) W := rfl
  have hcross : (Xs - B) * Ws = (Xs + B) * W := by
    exact hP8.cross
  have hX : X ≠ 0 := by
    intro hXzero
    have hXszero : Xs = 0 := by simp [Xs, hXzero]
    have hcross' := hcross
    rw [hXszero, zero_sub, zero_add] at hcross'
    have hv : ratFiniteOrder y (-B) + ratFiniteOrder y Ws =
        ratFiniteOrder y B + ratFiniteOrder y W := by
      calc
        ratFiniteOrder y (-B) + ratFiniteOrder y Ws =
            ratFiniteOrder y ((-B) * Ws) :=
          (ratFiniteOrder_mul y (neg_ne_zero.mpr hB) hWs).symm
        _ = ratFiniteOrder y (B * W) := congrArg _ hcross'
        _ = ratFiniteOrder y B + ratFiniteOrder y W :=
          ratFiniteOrder_mul y hB hW
    rw [ratFiniteOrder_neg y hB, ratFiniteOrder_C y (b : ℂ)] at hv
    rw [hWsOrder, hWOrder] at hv
    omega
  have hXs : Xs ≠ 0 := scaleRatFunc_ne_zero _ hμc hX
  have hminus : Xs - B ≠ 0 := by
    intro hm
    have hz : (Xs + B) * W = 0 := by rw [← hcross, hm, zero_mul]
    have hp : Xs + B = 0 := (mul_eq_zero.mp hz).resolve_right hW
    apply hB
    linear_combination (1 / 2) * hp - (1 / 2) * hm
  have hplus : Xs + B ≠ 0 := by
    intro hp
    have hz : (Xs - B) * Ws = 0 := by rw [hcross, hp, zero_mul]
    have hm : Xs - B = 0 := (mul_eq_zero.mp hz).resolve_right hWs
    apply hB
    linear_combination (1 / 2) * hp - (1 / 2) * hm
  have hminusAdd : Xs + -B ≠ 0 := by
    simpa only [sub_eq_add_neg] using hminus
  have hcrossOrder :
      ratFiniteOrder y (Xs - B) + ratFiniteOrder y Ws =
        ratFiniteOrder y (Xs + B) + ratFiniteOrder y W := by
    calc
      ratFiniteOrder y (Xs - B) + ratFiniteOrder y Ws =
          ratFiniteOrder y ((Xs - B) * Ws) :=
        (ratFiniteOrder_mul y hminus hWs).symm
      _ = ratFiniteOrder y ((Xs + B) * W) := congrArg _ hcross
      _ = ratFiniteOrder y (Xs + B) + ratFiniteOrder y W :=
        ratFiniteOrder_mul y hplus hW
  have hXsNonneg : 0 ≤ ratFiniteOrder y Xs := by
    by_contra hneg
    have hlt : ratFiniteOrder y Xs < 0 := lt_of_not_ge hneg
    have hmord : ratFiniteOrder y (Xs - B) = ratFiniteOrder y Xs := by
      simpa only [sub_eq_add_neg] using
        ratFiniteOrder_add_eq_left_of_lt y hXs (neg_ne_zero.mpr hB) hminusAdd
          (by rw [ratFiniteOrder_neg y hB, ratFiniteOrder_C y (b : ℂ)]; exact hlt)
    have hpord : ratFiniteOrder y (Xs + B) = ratFiniteOrder y Xs :=
      ratFiniteOrder_add_eq_left_of_lt y hXs hB hplus
        (by rw [ratFiniteOrder_C y (b : ℂ)]; exact hlt)
    rw [hmord, hpord, hWsOrder, hWOrder] at hcrossOrder
    omega
  have hminusNonneg : 0 ≤ ratFiniteOrder y (Xs - B) := by
    simpa only [sub_eq_add_neg] using
      ratFiniteOrder_add_nonneg y hXs (neg_ne_zero.mpr hB) hminusAdd hXsNonneg
        (by rw [ratFiniteOrder_neg y hB, ratFiniteOrder_C y (b : ℂ)])
  have hplusPos : 0 < ratFiniteOrder y (Xs + B) := by
    rw [hWsOrder, hWOrder] at hcrossOrder
    omega
  have hXOrder : ratFiniteOrder y Xs = ratFiniteOrder a X := by
    dsimp [Xs]
    rw [ratFiniteOrder_scaleRatFunc (μ : ℂ) hμc y hX, hy]
  have hscaleB : scaleRatFunc (μ : ℂ) hμc B = B := by
    dsimp [B]
    exact scaleRatFunc_C_local (μ : ℂ) hμc (b : ℂ)
  have hXplus : X + B ≠ 0 := by
    intro hp
    have := congrArg (scaleRatFunc (μ : ℂ) hμc) hp
    rw [map_add, map_zero, hscaleB] at this
    change Xs + B = 0 at this
    exact hplus this
  have hXplusOrder : ratFiniteOrder y (Xs + B) =
      ratFiniteOrder a (X + B) := by
    calc
      ratFiniteOrder y (Xs + B) =
          ratFiniteOrder y
            (scaleRatFunc (μ : ℂ) hμc (X + B)) := by
          congr 1
          rw [map_add, hscaleB]
      _ = ratFiniteOrder ((μ : ℂ) * y) (X + B) :=
        ratFiniteOrder_scaleRatFunc (μ : ℂ) hμc y hXplus
      _ = ratFiniteOrder a (X + B) := by rw [hy]
  exact ⟨by rw [← hXOrder]; exact hXsNonneg,
    by rw [← hXplusOrder]; exact hplusPos⟩

