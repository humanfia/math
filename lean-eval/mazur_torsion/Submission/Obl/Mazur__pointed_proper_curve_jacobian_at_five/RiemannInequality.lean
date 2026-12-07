/-
Copyright (c) 2026 Guanghao Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Guanghao Li
-/
import Submission.Obl.Mazur__pointed_proper_curve_jacobian_at_five.DivisorSpaces
import LeanPool.RiemannRochFunctionFields.FundamentalIdentity
/-! Adapted from LeanPool.RiemannRochFunctionFields, Genus/Polar.lean, Genus/Ramification.lean, Genus/Basic.lean. -/
namespace Submission.Obl.Mazur__pointed_proper_curve_jacobian_at_five.RiemannRoch
open FunctionField FunctionField.Chart
open scoped nonZeroDivisors Polynomial RatFunc WithZero
open Polynomial BigOperators Submodule IntermediateField
noncomputable section
attribute [local instance] finiteDimensional_RRspace
section TranscendentalPowers
variable (k L : Type*) [Field k] [Field L] [Algebra k L]
/-- Powers `x^j` with `j ≤ r` are `k`-linearly independent when `x` is transcendental. -/
theorem linearIndependent_fin_pow_of_transcendental {x : L} (hx : Transcendental k x) (r : ℕ) :
    LinearIndependent k fun j : Fin (r + 1) => x ^ (j : ℕ) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  let p : k[X] := ∑ i : Fin (r + 1), C (g i) * X ^ (i : ℕ)
  have hzero : aeval x p = 0 := by
    have hsum : aeval x p = ∑ i : Fin (r + 1), g i • x ^ (i : ℕ) := by
      simp only [p, map_sum, map_mul, aeval_C]
      congr 1
      ext i
      rw [aeval_X_pow, Algebra.smul_def, mul_comm]
    rw [hsum, hg]
  have hp0 : p = 0 := (transcendental_iff.mp hx) p hzero
  have hcoeffj : g j = 0 := by
    have hpgj : g j = p.coeff (j : ℕ) := by
      classical
      dsimp only [p]
      rw [finsetSum_coeff, Finset.sum_eq_single j]
      · rw [coeff_C_mul_X_pow, ite_eq_left rfl]
      · intro b _ ne
        rw [coeff_C_mul_X_pow]
        split_ifs with h
        · exact absurd h (Fin.val_ne_of_ne ne.symm)
        · rfl
      · simp
    rw [hpgj, hp0, coeff_zero]
  exact hcoeffj
end TranscendentalPowers
variable (k K : Type*) [Field k] [Field K]
variable [Algebra k K] [Algebra k[X] K] [Algebra k⟮X⟯ K] [IsScalarTower k k[X] K]
  [IsScalarTower k[X] k⟮X⟯ K] [_root_.FunctionField k K]
  [Algebra.IsSeparable k⟮X⟯ K]
local instance instDecidableEqPlaceAPolar : DecidableEq (PlaceA k K) := Classical.decEq _
local instance instDecidableEqRatFuncPolar : DecidableEq k⟮X⟯ := Classical.decEq _
section PolarDivisor
/-- The pole divisor `(x)_∞` of a nonzero function. -/
noncomputable def polarDivisor (x : K) : DivisorA k K :=
  by
  classical
  exact if hx : x = 0 then 0
    else (-principalDivisorA k K (Additive.ofMul (Units.mk0 x hx))) ⊔ 0
omit [Algebra k K] [IsScalarTower k k[X] K] in
theorem polarDivisor_nonneg (x : K) : 0 ≤ polarDivisor k K x := by
  unfold polarDivisor
  split_ifs with hx
  · simp
  · exact le_sup_right
omit [Algebra k K] [IsScalarTower k k[X] K] in
theorem memRRspace_polarDivisor_of_ne_zero {x : K} (hxne : x ≠ 0) :
    memRRspace k K (polarDivisor k K x) x := by
  intro v
  unfold polarDivisor
  split_ifs with hx0
  · exact absurd hx0 hxne
  · have hvval := placeValuation_eq_exp_neg_principalDivisor k K
      (Additive.ofMul (Units.mk0 x hx0)) v
    change placeValuation k K v x =
      WithZero.exp (-(principalDivisorA k K (Additive.ofMul (Units.mk0 x hx0)) v)) at hvval
    rw [hvval, Finsupp.sup_apply]
    exact WithZero.exp_le_exp.mpr (le_max_left _ 0)
omit [Algebra k K] [IsScalarTower k k[X] K] in
theorem memRRspace_smul_polar {x : K} (hxne : x ≠ 0) (n : ℕ) :
    memRRspace k K (n • polarDivisor k K x) (x ^ n) :=
  memRRspace.pow_mem (k := k) (K := K) (D := polarDivisor k K x) (f := x)
    (memRRspace_polarDivisor_of_ne_zero k K hxne) n
omit [Algebra k K] [IsScalarTower k k[X] K] [IsScalarTower k[X] k⟮X⟯ K]
  [_root_.FunctionField k K] [Algebra.IsSeparable k⟮X⟯ K] in
theorem nsmul_le_nsmul_polar {D : DivisorA k K} (hD : 0 ≤ D) {j r : ℕ} (hjr : j ≤ r) :
    j • D ≤ r • D := by
  intro v
  change (j : ℤ) * D v ≤ (r : ℤ) * D v
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hjr) (hD v)
/-- A uniform pole bound for a finite family of functions. -/
noncomputable def basisPoleBound {ι : Type*} [Fintype ι] (f : ι → K) : DivisorA k K :=
  (Finset.univ : Finset ι).sum fun i => polarDivisor k K (f i)
omit [Algebra k K] [IsScalarTower k k[X] K] in
theorem polarDivisor_le_basisPoleBound {ι : Type*} [Fintype ι]
    (f : ι → K) (i : ι) :
    polarDivisor k K (f i) ≤ basisPoleBound k K f := by
  classical
  simp only [basisPoleBound]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => polarDivisor_nonneg k K (f j))
omit [Algebra k K] [IsScalarTower k k[X] K] in
theorem basisPoleBound_nonneg {ι : Type*} [Fintype ι] (f : ι → K) :
    0 ≤ basisPoleBound k K f := by
  intro v
  change 0 ≤ (basisPoleBound k K f) v
  simp only [basisPoleBound, Finsupp.coe_finsetSum, Finset.sum_apply]
  exact Finset.sum_nonneg fun i _ => polarDivisor_nonneg k K (f i) v
omit [Algebra k K] [IsScalarTower k k[X] K] in
theorem memRRspace_basisPoleBound {ι : Type*} [Fintype ι]
    (f : ι → K) (i : ι) :
    memRRspace k K (basisPoleBound k K f) (f i) := by
  by_cases hi : f i = 0
  · rw [hi]
    exact memRRspace.zero_mem (k := k) (K := K) (basisPoleBound k K f)
  · exact (memRRspace.memRRspace_mono (k := k) (K := K) (polarDivisor_le_basisPoleBound k K f i))
      (memRRspace_polarDivisor_of_ne_zero k K hi)
omit [Algebra k K] [IsScalarTower k k[X] K] in
theorem memRRspace_basis_smul_x_pow {ι : Type*} [Fintype ι]
    (f : ι → K) (x : K)
    (hxne : x ≠ 0) (r : ℕ) (i : ι) (j : ℕ) (hj : j ≤ r) :
    memRRspace k K (basisPoleBound k K f + r • polarDivisor k K x) (f i * x ^ j) :=
  memRRspace.mul_mem (k := k) (K := K)
    (memRRspace_basisPoleBound k K f i)
    ((memRRspace.memRRspace_mono (k := k) (K := K)
        (nsmul_le_nsmul_polar (D := polarDivisor k K x) (hD := polarDivisor_nonneg k K x)
          (hjr := hj)))
      (memRRspace_smul_polar k K hxne j))
section ChartVariable
/-- Scalar tower `k → k⟮X⟯ → K` for chart-variable arguments. -/
local instance instIsScalarTowerChart : IsScalarTower k k⟮X⟯ K :=
  IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply k k[X] K,
      IsScalarTower.algebraMap_apply k[X] k⟮X⟯ K,
      ← IsScalarTower.algebraMap_apply k k[X] k⟮X⟯]
/-- The chart variable `X_K` in `K`. -/
noncomputable def XK : K := algebraMap k⟮X⟯ K (RatFunc.X : k⟮X⟯)
omit [_root_.FunctionField k K] [Algebra.IsSeparable k⟮X⟯ K] in
theorem transcendental_XK : Transcendental k (XK k K) :=
  (transcendental_algebraMap_iff (algebraMap k⟮X⟯ K).injective).2 RatFunc.transcendental_X
omit [_root_.FunctionField k K] [Algebra.IsSeparable k⟮X⟯ K] in
theorem not_algebraic_XK : ¬IsAlgebraic k (XK k K) :=
  transcendental_XK k K
omit [_root_.FunctionField k K] [Algebra.IsSeparable k⟮X⟯ K] in
theorem XK_ne_zero : XK k K ≠ 0 := fun hx0 =>
  (not_algebraic_XK k K) (hx0 ▸ isAlgebraic_zero)
omit [_root_.FunctionField k K] [Algebra.IsSeparable k⟮X⟯ K] in
/-- The family `{b i · X_K^j}` is `k`-linearly independent over a `k⟮X⟯`-basis `b`. -/
theorem linearIndependent_basis_smul_XK_pow {n r : ℕ}
    (b : Module.Basis (Fin n) k⟮X⟯ K) :
    LinearIndependent k fun p : Fin n × Fin (r + 1) =>
      (b p.1 : K) * (XK k K) ^ (p.2 : ℕ) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  let s : Fin n → k⟮X⟯ := fun i =>
    ∑ j : Fin (r + 1), g (i, j) • RatFunc.X ^ (j : ℕ)
  have hsingle : ∀ i, algebraMap k⟮X⟯ K (s i) * (b i : K) =
      ∑ j : Fin (r + 1), g (i, j) • ((b i : K) * (XK k K) ^ (j : ℕ)) := by
    intro i
    dsimp only [s, XK]
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro j _
    simp only [Algebra.smul_def, map_mul, map_pow, mul_assoc, mul_comm (b i : K),
      IsScalarTower.algebraMap_apply k k⟮X⟯ K (g (i, j))]
  have hcombo : ∑ i : Fin n, algebraMap k⟮X⟯ K (s i) * (b i : K) = 0 := by
    rw [Finset.sum_congr rfl fun i _ => hsingle i, ← Finset.sum_product']
    exact hg
  have hcombo' : ∑ i : Fin n, s i • (b i : K) = 0 := by
    simpa only [Algebra.smul_def] using hcombo
  have hs : ∀ i, s i = 0 :=
    (Fintype.linearIndependent_iff.mp b.linearIndependent) s hcombo'
  intro p
  have hs' := hs p.1
  have hlin := linearIndependent_fin_pow_of_transcendental (k := k) (L := k⟮X⟯)
    RatFunc.transcendental_X r
  rw [Fintype.linearIndependent_iff] at hlin
  exact hlin (fun j => g (p.1, j)) (by dsimp only [s] at hs'; exact hs') p.2
/-- Growth along the pole family: `n(r+1) ≤ ℓ(C + r•B)`. -/
theorem ell_family_ge {n r : ℕ} (b : Module.Basis (Fin n) k⟮X⟯ K) :
    n * (r + 1) ≤ ell k K (basisPoleBound k K b + r • polarDivisor k K (XK k K)) := by
  let C := basisPoleBound k K b
  let B := polarDivisor k K (XK k K)
  let x := XK k K
  have hx0 : x ≠ 0 := XK_ne_zero k K
  have hDnn : 0 ≤ C + r • B := add_nonneg (basisPoleBound_nonneg k K b) fun v =>
    mul_nonneg (Nat.cast_nonneg r) (polarDivisor_nonneg k K x v)
  let v : Fin n × Fin (r + 1) → K := fun p => (b p.1 : K) * x ^ (p.2 : ℕ)
  have hmem : ∀ p, v p ∈ RRspace k K (C + r • B) := by
    intro p
    rw [mem_RRspace_iff]
    exact memRRspace_basis_smul_x_pow (k := k) (K := K) (f := b) x hx0 r p.1 (p.2 : ℕ)
      (Nat.le_of_lt_succ (Fin.is_lt p.2))
  have hlin : LinearIndependent k v :=
    linearIndependent_basis_smul_XK_pow (k := k) (K := K) b
  have hsubset : span k (Set.range v) ≤ RRspace k K (C + r • B) := by
    refine span_le.mpr ?_
    rintro _ ⟨p, rfl⟩
    exact hmem p
  have hcard : n * (r + 1) ≤ Module.finrank k (span k (Set.range v)) := by
    have heq_card := finrank_span_eq_card (R := k) (M := K) hlin
    simp [heq_card, Fintype.card_prod, Fintype.card_fin]
  have hle : Module.finrank k (span k (Set.range v)) ≤ ell k K (C + r • B) :=
    Submodule.finrank_mono hsubset
  exact Nat.le_trans hcard hle
end ChartVariable
end PolarDivisor
end
open scoped nonZeroDivisors Polynomial RatFunc WithZero Additive
open Polynomial BigOperators Submodule IntermediateField Ideal FunctionField
noncomputable section
variable (k K : Type*) [Field k] [Field K]
variable [Algebra k K] [Algebra k[X] K] [Algebra k⟮X⟯ K] [IsScalarTower k k[X] K]
  [IsScalarTower k[X] k⟮X⟯ K] [_root_.FunctionField k K]
  [Algebra.IsSeparable k⟮X⟯ K]
local instance instDecidableEqPlaceARam : DecidableEq (PlaceA k K) := Classical.decEq _
/-- The classical decidable equality on `k(X)` used by the coordinate places. -/
local instance instDecidableEqRatFuncRam : DecidableEq k⟮X⟯ := Classical.decEq _
/-- The uniformizer `t = X⁻¹` in `k(X)`. -/
noncomputable def tRatFunc : k⟮X⟯ := 1 / RatFunc.X
/-- `t` as an element of the valuation subring at infinity. -/
noncomputable def tA : inftyValuationSubring k :=
  ⟨tRatFunc k, by
    rw [Valuation.mem_valuationSubring_iff]
    dsimp [tRatFunc]
    rw [RatFunc.inftyValuation.X_inv k]
    exact WithZero.exp_le_exp.mpr (show (-1 : ℤ) ≤ 0 by omega)⟩
theorem tRatFunc_coe : (tA k : k⟮X⟯) = tRatFunc k := rfl
omit [Algebra k K] [Algebra k[X] K] [IsScalarTower k k[X] K] [IsScalarTower k[X] k⟮X⟯ K]
  [_root_.FunctionField k K] [Algebra.IsSeparable k⟮X⟯ K] in
theorem maximalIdeal_infty_eq_span_t :
    IsLocalRing.maximalIdeal (inftyValuationSubring k) =
      Ideal.span {(tA k : inftyValuationSubring k)} := by
  let v := RatFunc.inftyValuation k
  have hπval : v (tRatFunc k) = WithZero.exp (-1 : ℤ) := RatFunc.inftyValuation.X_inv k
  have hgen : (↑(Valuation.IsRankOneDiscrete.generator v) : WithZero (Multiplicative ℤ)) =
      WithZero.exp (-1 : ℤ) := by
    have h := Valuation.IsRankOneDiscrete.generator_eq_exp_neg_one_of_mem_range
      (v := v) (show WithZero.exp (-1 : ℤ) ∈ Set.range v from ⟨tRatFunc k, hπval⟩)
    exact congrArg Units.val h
  have hπ : v.IsUniformizer (tA k : k⟮X⟯) := by
    rw [Valuation.IsUniformizer.iff, tRatFunc_coe k, hgen]
    exact hπval
  exact Valuation.IsUniformizer.is_generator hπ
local notation "inftyRing" => inftyValuationSubring k
local notation "inftyInts" => infiniteIntegers k K
local notation "maxIdealInfty" => IsLocalRing.maximalIdeal (inftyValuationSubring k)
/-- Ramification index of the infinite place above `k(X)`. -/
noncomputable def ramIdxInfty (P : Ideal (infiniteIntegers k K)) : ℕ :=
  (IsLocalRing.maximalIdeal (inftyValuationSubring k)).ramificationIdx' P
/-- Its image `t_K` in the function field. -/
noncomputable def tK : K := algebraMap k⟮X⟯ K (tRatFunc k)
omit [Algebra k K] [Algebra k[X] K] [IsScalarTower k k[X] K] [IsScalarTower k[X] k⟮X⟯ K]
  [_root_.FunctionField k K] [Algebra.IsSeparable k⟮X⟯ K] in
theorem map_maximalIdeal_infty :
    Ideal.map (algebraMap inftyRing inftyInts) maxIdealInfty =
      Ideal.span {algebraMap inftyRing inftyInts (tA k)} := by
  rw [maximalIdeal_infty_eq_span_t k, Ideal.map_span, Set.image_singleton]
omit [Algebra k K] [Algebra k[X] K] [IsScalarTower k k[X] K] [IsScalarTower k[X] k⟮X⟯ K]
  [_root_.FunctionField k K] [Algebra.IsSeparable k⟮X⟯ K] in
theorem XK_mul_tK : XK k K * tK k K = 1 := by
  dsimp only [XK, tK, tRatFunc]
  rw [← map_mul (algebraMap k⟮X⟯ K), div_eq_mul_inv, one_mul,
    mul_inv_cancel₀ RatFunc.X_ne_zero, map_one]
omit [Algebra k K] [IsScalarTower k k[X] K] [_root_.FunctionField k K]
  [Algebra.IsSeparable k⟮X⟯ K] in
theorem XK_mem_ringOfIntegers :
    ∃ a : ringOfIntegers k K, (a : K) = XK k K := by
  have hx : (algebraMap k[X] K (Polynomial.X : k[X])) ∈ ringOfIntegers k K :=
    (mem_integralClosure_iff (R := k[X]) (A := K)).2
      (isIntegral_algebraMap (x := (Polynomial.X : k[X])))
  refine ⟨⟨algebraMap k[X] K (Polynomial.X : k[X]), hx⟩, ?_⟩
  dsimp [XK]
  rw [IsScalarTower.algebraMap_apply k[X] k⟮X⟯ K, RatFunc.algebraMap_X]
omit [Algebra k K] [Algebra k⟮X⟯ K] [IsScalarTower k k[X] K] [IsScalarTower k[X] k⟮X⟯ K]
  [_root_.FunctionField k K] [Algebra.IsSeparable k⟮X⟯ K] in
theorem ringOfIntegers_coe_ne_zero {a : ringOfIntegers k K} (ha : a ≠ 0) : (a : K) ≠ 0 :=
  fun h => ha ((Subtype.ext_iff).mpr h)
omit [Algebra k K] [IsScalarTower k k[X] K] in
theorem principalDivisorA_nonneg_at_finite_of_mem_ringOfIntegers {a : ringOfIntegers k K}
    (ha : a ≠ 0) (w : IsDedekindDomain.HeightOneSpectrum (ringOfIntegers k K)) :
    0 ≤ principalDivisorA k K
      (Additive.ofMul (Units.mk0 (a : K) (ringOfIntegers_coe_ne_zero k K ha))) (Sum.inl w) := by
  rw [principalDivisorA_apply_finite, FractionalIdeal.principalDivisor_apply]
  have hle := w.valuation_le_one (K := K) a
  have hval := FractionalIdeal.valuation_eq_exp_neg_count (R := ringOfIntegers k K) (K := K) w
    (Units.mk0 (a : K) (ringOfIntegers_coe_ne_zero k K ha))
  have hcount :
      FractionalIdeal.principalDivisor (R := ringOfIntegers k K) (K := K)
        (Additive.ofMul (Units.mk0 (a : K) (ringOfIntegers_coe_ne_zero k K ha))) w =
      FractionalIdeal.count K w
        (FractionalIdeal.spanSingleton (ringOfIntegers k K)⁰
          (Units.mk0 (a : K) (ringOfIntegers_coe_ne_zero k K ha))) := by
    rfl
  have hnonneg :
      0 ≤ FractionalIdeal.count K w
        (FractionalIdeal.spanSingleton (ringOfIntegers k K)⁰
          (Units.mk0 (a : K) (ringOfIntegers_coe_ne_zero k K ha))) := by
    let count :=
      FractionalIdeal.count K w
        (FractionalIdeal.spanSingleton (ringOfIntegers k K)⁰
          (Units.mk0 (a : K) (ringOfIntegers_coe_ne_zero k K ha)))
    have hle' : -count ≤ 0 :=
      WithZero.exp_le_exp.mp (by rw [← hval, WithZero.exp_zero]; exact hle)
    exact neg_nonpos.mp hle'
  simpa [hcount] using hnonneg
theorem polarDivisor_XK_zero_at_finite
    (w : IsDedekindDomain.HeightOneSpectrum (ringOfIntegers k K)) :
    polarDivisor k K (XK k K) (Sum.inl w) = 0 := by
  have hx0 : XK k K ≠ 0 := XK_ne_zero k K
  obtain ⟨a, ha⟩ := XK_mem_ringOfIntegers k K
  have ha0 : a ≠ 0 := fun ha0 => hx0 (by simpa [ha] using congrArg Subtype.val ha0)
  have hprincipal :
      0 ≤ principalDivisorA k K (Additive.ofMul (Units.mk0 (XK k K) hx0)) (Sum.inl w) := by
    simpa [ha] using
      principalDivisorA_nonneg_at_finite_of_mem_ringOfIntegers (k := k) (K := K) ha0 w
  unfold polarDivisor
  simp only [dite_eq_right hx0, Finsupp.sup_apply]
  exact max_eq_right (neg_nonpos.mpr hprincipal)
omit [Algebra k K] [Algebra k[X] K] [IsScalarTower k k[X] K] [IsScalarTower k[X] k⟮X⟯ K]
  [_root_.FunctionField k K] [Algebra.IsSeparable k⟮X⟯ K] in
theorem tK_ne_zero : tK k K ≠ 0 := by
  dsimp [tK, tRatFunc]
  intro h
  rw [← map_zero (algebraMap k⟮X⟯ K)] at h
  exact one_div_ne_zero RatFunc.X_ne_zero <|
    (RingHom.injective (algebraMap k⟮X⟯ K)).eq_iff.mp h
omit [Algebra k K] [IsScalarTower k k[X] K] in
theorem principalDivisorA_tK_at_infinite
    (v : IsDedekindDomain.HeightOneSpectrum (infiniteIntegers k K)) :
    principalDivisorA k K (Additive.ofMul (Units.mk0 (tK k K) (tK_ne_zero k K))) (Sum.inr v) =
      (ramIdxInfty k K v.asIdeal : ℤ) := by
  rw [principalDivisorA_apply_infinite]
  let A := inftyValuationSubring k
  let S := infiniteIntegers k K
  let tS : S := algebraMap A S (tA k)
  have htK : tK k K = algebraMap A K (tA k) := by
    dsimp [tK, tA, tRatFunc]
    rfl
  have hspan :
      FractionalIdeal.spanSingleton S⁰ (tK k K) =
        (Ideal.span {tS} : FractionalIdeal S⁰ K) := by
    rw [htK, IsScalarTower.algebraMap_apply A S K, ← FractionalIdeal.coeIdeal_span_singleton]
  have htS : tS ≠ 0 := by
    intro h
    have hz : tK k K = 0 := by
      dsimp [tS] at h
      rw [htK, IsScalarTower.algebraMap_apply A S K, h, map_zero]
    exact tK_ne_zero k K hz
  let p := IsLocalRing.maximalIdeal A
  have hinj := ValuationSubring.integralClosure_algebraMap_injective
    (v := RatFunc.inftyValuation k) (L := K)
  have hpne : p ≠ ⊥ :=
    Ring.ne_bot_of_isMaximal_of_not_isField (IsLocalRing.maximalIdeal.isMaximal A)
      (IsDiscreteValuationRing.not_isField A)
  have hmap : Ideal.map (algebraMap A S) p ≠ ⊥ := by
    rintro hbot
    exact hpne ((Ideal.map_eq_bot_iff_of_injective hinj).mp hbot)
  have hcount :
      FractionalIdeal.principalDivisor (R := S) (K := K)
          (Additive.ofMul (Units.mk0 (tK k K) (tK_ne_zero k K))) v =
        (UniqueFactorizationMonoid.normalizedFactors (Ideal.map (algebraMap A S) p)).count
          v.asIdeal := by
    rw [FractionalIdeal.principalDivisor_apply, toMul_ofMul, Units.val_mk0, hspan,
      FractionalIdeal.count_coe (K := K) v (Ideal.span_singleton_eq_bot.not.mpr htS),
      ← map_maximalIdeal_infty k]
    rw [Ideal.count_associates_factors_eq hmap v.isPrime v.ne_bot]
  rw [hcount, ← IsDedekindDomain.ramificationIdx'_eq_normalizedFactors_count hmap v.isPrime
      v.ne_bot, ramIdxInfty]
theorem principalDivisorA_XK_at_infinite
    (v : IsDedekindDomain.HeightOneSpectrum (infiniteIntegers k K)) :
    principalDivisorA k K (Additive.ofMul (Units.mk0 (XK k K) (XK_ne_zero k K))) (Sum.inr v) =
      -(ramIdxInfty k K v.asIdeal : ℤ) := by
  have hx0 : XK k K ≠ 0 := XK_ne_zero k K
  have ht0 : tK k K ≠ 0 := tK_ne_zero k K
  let hunit : Kˣ := Units.mk0 (XK k K * tK k K) (by rw [XK_mul_tK k K]; exact one_ne_zero)
  have hmul : hunit = Units.mk0 (XK k K) hx0 * Units.mk0 (tK k K) ht0 := by
    apply Units.ext
    simp [hunit, Units.val_mul, Units.val_mk0, XK_mul_tK k K]
  have hprod :
      principalDivisorA k K (Additive.ofMul hunit) =
        principalDivisorA k K (Additive.ofMul (Units.mk0 (XK k K) hx0)) +
          principalDivisorA k K (Additive.ofMul (Units.mk0 (tK k K) ht0)) := by
    rw [show Additive.ofMul hunit =
        Additive.ofMul (Units.mk0 (XK k K) hx0 * Units.mk0 (tK k K) ht0) from congr_arg _ hmul,
      ofMul_mul, (principalDivisorA k K).map_add]
  have hone : principalDivisorA k K (Additive.ofMul hunit) = 0 := by
    ext w
    simp only [Finsupp.zero_apply]
    have hv := placeValuation_eq_exp_neg_principalDivisor k K (Additive.ofMul hunit) w
    have hval' : placeValuation k K w ↑(Additive.toMul (Additive.ofMul hunit)) = 1 := by
      rw [toMul_ofMul, show (↑hunit : K) = 1 by simp [hunit, XK_mul_tK k K]]
      exact (placeValuation k K w).map_one
    have hexp :
        WithZero.exp (-((principalDivisorA k K) (Additive.ofMul hunit)) w) = WithZero.exp 0 :=
      (hv.symm.trans hval').trans WithZero.exp_zero.symm
    exact neg_eq_zero.mp (WithZero.exp_injective hexp)
  have hzero :
      principalDivisorA k K (Additive.ofMul (Units.mk0 (XK k K) hx0)) (Sum.inr v) +
          principalDivisorA k K (Additive.ofMul (Units.mk0 (tK k K) ht0)) (Sum.inr v) = 0 := by
    have := congrArg (fun D => D (Sum.inr v)) hone
    rwa [hprod] at this
  rw [principalDivisorA_tK_at_infinite k K v] at hzero
  linarith
omit [Algebra k K] [Algebra k[X] K] [IsScalarTower k k[X] K] [IsScalarTower k[X] k⟮X⟯ K]
  in
theorem ramificationIdx_pos_over_infty
    (v : IsDedekindDomain.HeightOneSpectrum (infiniteIntegers k K)) :
    0 < ramIdxInfty k K v.asIdeal := by
  let A := inftyValuationSubring k
  let p := IsLocalRing.maximalIdeal A
  have hpne : p ≠ ⊥ :=
    Ring.ne_bot_of_isMaximal_of_not_isField (IsLocalRing.maximalIdeal.isMaximal A)
      (IsDiscreteValuationRing.not_isField A)
  have hPp : v.asIdeal.LiesOver p := ⟨(IsLocalRing.eq_maximalIdeal inferInstance).symm⟩
  exact Nat.cast_pos.mpr <|
    Nat.pos_iff_ne_zero.mpr <|
      IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver (S := infiniteIntegers k K)
        v.asIdeal hpne
theorem polarDivisor_XK_at_infinite
    (v : IsDedekindDomain.HeightOneSpectrum (infiniteIntegers k K)) :
    polarDivisor k K (XK k K) (Sum.inr v) = ramIdxInfty k K v.asIdeal := by
  have hx0 : XK k K ≠ 0 := XK_ne_zero k K
  have hprincipal := principalDivisorA_XK_at_infinite (k := k) (K := K) v
  have hpos : 0 < (ramIdxInfty k K v.asIdeal : ℤ) :=
    Nat.cast_pos.mpr (ramificationIdx_pos_over_infty (k := k) (K := K) v)
  have hneg :
      (-principalDivisorA k K (Additive.ofMul (Units.mk0 (XK k K) hx0))) (Sum.inr v) =
        (ramIdxInfty k K v.asIdeal : ℤ) := by
    simpa using congrArg Neg.neg hprincipal
  unfold polarDivisor
  simp only [dite_eq_right hx0, Finsupp.sup_apply, hneg]
  exact max_eq_left (le_of_lt hpos)
/-- The height-one ideal above `∞` corresponding to an infinite place. -/
noncomputable def inftyIdealOfPlace (v : PlaceA k K) : Ideal (infiniteIntegers k K) :=
  match v with
  | Sum.inr w => w.asIdeal
  | Sum.inl _ => ⊥
theorem deg_polarDivisor_XK_eq_primesOverFinset_sum :
    deg k K (polarDivisor k K (XK k K)) =
      ∑ P ∈ IsDedekindDomain.primesOverFinset
          (IsLocalRing.maximalIdeal (inftyValuationSubring k)) (infiniteIntegers k K),
        (ramIdxInfty k K P : ℤ) *
          (P.inertiaDeg (inftyValuationSubring k) : ℤ) := by
  classical
  rw [deg, Finsupp.sum]
  let A := inftyValuationSubring k
  let S := infiniteIntegers k K
  let p := IsLocalRing.maximalIdeal A
  let D := polarDivisor k K (XK k K)
  have hp : p ≠ ⊥ :=
    Ring.ne_bot_of_isMaximal_of_not_isField (IsLocalRing.maximalIdeal.isMaximal A)
      (IsDiscreteValuationRing.not_isField A)
  let pred : PlaceA k K → Prop := fun v => match v with | Sum.inr _ => true | _ => false
  let g : PlaceA k K → ℤ := fun v => (D v : ℤ) * (placeDegree k K v : ℤ)
  have hsum_filter :
      D.support.sum g =
        (D.support.filter pred).sum g :=
    Eq.symm <|
      Finset.sum_subset (Finset.filter_subset pred D.support) fun v hv hv' => by
        rcases v with v | v
        · rw [polarDivisor_XK_zero_at_finite, zero_mul]
        · exfalso
          simp only [Finset.mem_filter, pred] at hv'
          exact hv' ⟨hv, by simp⟩
  rw [hsum_filter]
  apply Finset.sum_bij (fun v _ => inftyIdealOfPlace (k := k) (K := K) v)
  · intro v hv
    simp only [Finset.mem_filter, pred] at hv
    obtain ⟨_, hright⟩ := hv
    rcases v with v | w
    · cases hright
    · rw [IsDedekindDomain.mem_primesOverFinset_iff hp]
      have hpw : p = w.asIdeal.under A :=
        (IsLocalRing.eq_maximalIdeal (Ideal.IsMaximal.under A w.asIdeal)).symm
      exact ⟨w.isPrime, ⟨hpw⟩⟩
  · intro v₁ hv₁ v₂ hv₂ h
    simp only [Finset.mem_filter, pred] at hv₁ hv₂ ⊢
    match v₁ with
    | Sum.inl _ => simp at hv₁
    | Sum.inr w₁ =>
      match v₂ with
      | Sum.inl _ => simp at hv₂
      | Sum.inr w₂ =>
        simp only [inftyIdealOfPlace] at h
        exact congrArg Sum.inr (IsDedekindDomain.HeightOneSpectrum.ext h)
  · intro P hP
    have hmem := (IsDedekindDomain.mem_primesOverFinset_iff hp (P := P)).mp hP
    have hprime : P.IsPrime := hmem.1
    have hbot : P ≠ ⊥ := Ideal.ne_bot_of_mem_primesOver hp hmem
    let w : IsDedekindDomain.HeightOneSpectrum S := ⟨P, hprime, hbot⟩
    refine ⟨Sum.inr w, ?_, rfl⟩
    · simp only [Finset.mem_filter, pred, Finsupp.mem_support_iff]
      refine And.intro ?_ (by simp)
      rw [polarDivisor_XK_at_infinite]
      norm_cast
      exact (ramificationIdx_pos_over_infty k K w).ne'
  · intro v hv
    simp only [Finset.mem_filter, pred, inftyIdealOfPlace] at hv ⊢
    rcases v with v | v
    · simp at hv
    · rw [polarDivisor_XK_at_infinite k K v, ramIdxInfty, placeDegree_infinite_eq_inertiaDeg]
/-- Stichtenoth 1.4.11 ramification half for the chart variable: `deg (X_K)_∞ ≤ [K : k(X)]`. -/
theorem deg_polarX_le_finrank :
    deg k K (polarDivisor k K (XK k K)) ≤ Module.finrank k⟮X⟯ K := by
  rw [deg_polarDivisor_XK_eq_primesOverFinset_sum k K]
  let A := inftyValuationSubring k
  let S := infiniteIntegers k K
  let p := IsLocalRing.maximalIdeal A
  have hp : p ≠ ⊥ :=
    Ring.ne_bot_of_isMaximal_of_not_isField (IsLocalRing.maximalIdeal.isMaximal A)
      (IsDiscreteValuationRing.not_isField A)
  let : p.IsMaximal := IsLocalRing.maximalIdeal.isMaximal A
  have hsum := Ideal.sum_ramificationIdx'_mul_inertiaDeg' (R := A) (S := S) k⟮X⟯ K hp
  have heq :
      (∑ P ∈ IsDedekindDomain.primesOverFinset p S,
          (ramIdxInfty k K P : ℤ) * (P.inertiaDeg A : ℤ)) =
        Module.finrank k⟮X⟯ K := by
    dsimp [ramIdxInfty]
    norm_cast
  exact le_of_eq heq
end
open scoped nonZeroDivisors Polynomial RatFunc WithZero
noncomputable section
variable (k K : Type*) [Field k] [Field K]
variable [Algebra k K] [Algebra k[X] K] [Algebra k⟮X⟯ K] [IsScalarTower k k[X] K]
  [IsScalarTower k[X] k⟮X⟯ K] [_root_.FunctionField k K]
  [Algebra.IsSeparable k⟮X⟯ K]
local instance instDecidableEqRatFuncGenus : DecidableEq k⟮X⟯ := Classical.decEq _
/-- The defect `deg D + 1 − ℓ(D)`. -/
noncomputable def defect (D : DivisorA k K) : ℤ :=
  deg k K D + 1 - ell k K D
section RiemannFamily
attribute [local instance] finiteDimensional_RRspace
/-- Monotonicity of the defect along divisor domination. -/
theorem defect_mono' {D D' : DivisorA k K} (h : D ≤ D') :
    defect k K D ≤ defect k K D' := by
  dsimp only [defect]
  have := defect_mono (k := k) (K := K) h
  omega
/-- Defect is unchanged by adding a principal divisor. -/
theorem defect_add_principal (D : DivisorA k K) (x : Kˣ) :
    defect k K (D + principalDivisorA k K (Additive.ofMul x)) = defect k K D := by
  dsimp only [defect]
  rw [deg_add, deg_principalDivisor_eq_zero (k := k) (K := K) x, ell_add_principal, add_zero]
omit [Algebra k K] [IsScalarTower k k[X] K] in
/-- From membership in `L(D₁ - D₀)`, the pole divisor of `f` moves `D₀` below `D₁ + (f)`. -/
theorem le_add_principal_of_memRRspace {D₀ D₁ : DivisorA k K} {f : K} (hf : f ≠ 0)
    (hmem : memRRspace k K (D₁ - D₀) f) :
    D₀ ≤ D₁ + principalDivisorA k K (Additive.ofMul (Units.mk0 f hf)) := by
  rw [le_iff_sub_effective]
  intro v
  dsimp only [Finsupp.add_apply, Finsupp.sub_apply]
  have hv := hmem v
  have hxval := placeValuation_eq_exp_neg_principalDivisor k K (Additive.ofMul (Units.mk0 f hf)) v
  change placeValuation k K v f ≤ WithZero.exp ((D₁ - D₀) v) at hv
  change placeValuation k K v f =
    WithZero.exp (-(principalDivisorA k K (Additive.ofMul (Units.mk0 f hf)) v)) at hxval
  rw [hxval] at hv
  have hexp := WithZero.exp_le_exp.mp hv
  have hsubv : (D₁ - D₀) v = D₁ v - D₀ v := rfl
  have hexp' :
      -(principalDivisorA k K (Additive.ofMul (Units.mk0 f hf)) v) ≤ D₁ v - D₀ v := by
    simpa [hsubv] using hexp
  linarith
/-- `ℓ(D + E) − deg E ≤ ℓ(D)` for effective `E`. -/
theorem ell_sub_effective_sub_ge {D E : DivisorA k K} (hE : IsEffective k K E) :
    (ell k K (D + E) : ℤ) - deg k K E ≤ ell k K D := by
  have hle : D ≤ D + E := by
    intro v
    simp only [Finsupp.add_apply]
    linarith [hE v]
  have hsum := finrankRRspaceDiff_add_ell (k := k) (K := K) hle
  have hq := finrankRRspaceDiff_add_effective_le (k := k) (K := K) D E hE
  have hdeg : 0 ≤ deg k K E := deg_nonneg (k := k) (K := K) hE
  have htoNat : ((deg k K E).toNat : ℤ) = deg k K E := Int.toNat_of_nonneg hdeg
  have hqZ : (finrankRRspaceDiff k K D (D + E) : ℤ) ≤ deg k K E := by
    rw [← htoNat]
    exact_mod_cast hq
  have hsum' : (finrankRRspaceDiff k K D (D + E) : ℤ) + ell k K D = ell k K (D + E) := by
    exact_mod_cast hsum
  omega
/-- Every defect is bounded by `c₀` once the pole family has defect `≤ c₀` and grows in
rank. -/
theorem defect_le_of_family (B C : DivisorA k K) (c₀ : ℤ)
    (hmono : ∀ r : ℕ, defect k K (C + r • B) ≤ c₀)
    (hgrow : ∀ m : ℤ, ∃ r : ℕ, m ≤ ell k K (C + r • B)) :
    ∀ D : DivisorA k K, defect k K D ≤ c₀ := by
  intro D
  let Dpos := D ⊔ (0 : DivisorA k K)
  have hDle : D ≤ Dpos := le_sup_left (a := D) (b := 0)
  have hDposeff : IsEffective k K Dpos := fun v => le_max_right (D v) 0
  obtain ⟨r, hr⟩ := hgrow (deg k K Dpos + 1)
  let Dr := C + r • B
  have hsub := ell_sub_effective_sub_ge (k := k) (K := K) (D := Dr - Dpos) (E := Dpos) hDposeff
  rw [sub_add_cancel] at hsub
  have hellpos : 0 < ell k K (Dr - Dpos) := by
    linarith
  obtain ⟨f, hfne⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := k)).1 hellpos
  let fK : K := f.val
  have hfKne : fK ≠ 0 := fun h => hfne (Subtype.ext h)
  have hmem : memRRspace k K (Dr - Dpos) fK := f.property
  have hDposle : Dpos ≤ Dr + principalDivisorA k K (Additive.ofMul (Units.mk0 fK hfKne)) :=
    le_add_principal_of_memRRspace (k := k) (K := K) hfKne hmem
  have hDle' : D ≤ Dr + principalDivisorA k K (Additive.ofMul (Units.mk0 fK hfKne)) :=
    le_trans hDle hDposle
  calc
    defect k K D ≤
        defect k K (Dr + principalDivisorA k K (Additive.ofMul (Units.mk0 fK hfKne))) :=
      defect_mono' (k := k) (K := K) hDle'
    _ = defect k K Dr := defect_add_principal (k := k) (K := K) Dr _
    _ ≤ c₀ := hmono r
end RiemannFamily
/-- Along the chart pole family, every defect is at most `deg C + 1 − n`. -/
theorem defect_le_chart_family (D : DivisorA k K) :
    defect k K D ≤
      deg k K (basisPoleBound k K (Module.finBasis k⟮X⟯ K)) + 1 -
        Module.finrank k⟮X⟯ K := by
  let b := Module.finBasis k⟮X⟯ K
  let n := Module.finrank k⟮X⟯ K
  let C := basisPoleBound k K b
  let B := polarDivisor k K (XK k K)
  let c₀ := deg k K C + 1 - n
  have hmono : ∀ r : ℕ, defect k K (C + r • B) ≤ c₀ := by
    intro r
    have hdeg : deg k K (C + r • B) = deg k K C + (r : ℤ) * deg k K B := by
      rw [add_comm, ← nsmul_eq_mul, deg_add, deg_nsmul, nsmul_eq_mul, add_comm]
    have hell := ell_family_ge (k := k) (K := K) (n := n) (r := r) b
    have hBdeg : deg k K B ≤ (n : ℤ) := deg_polarX_le_finrank (k := k) (K := K)
    have hcast : (n * (r + 1) : ℤ) ≤ ell k K (C + r • B) := Nat.cast_le.mpr hell
    dsimp only [defect]
    rw [hdeg]
    dsimp only [c₀]
    linarith [mul_le_mul_of_nonneg_left hBdeg (Int.natCast_nonneg r)]
  have hn : 0 < n := Module.finrank_pos
  have hgrow : ∀ m : ℤ, ∃ r : ℕ, m ≤ ell k K (C + r • B) := by
    intro m
    by_cases hm : m ≤ 0
    · refine ⟨0, ?_⟩
      exact hm.trans (Int.natCast_nonneg _)
    · have hmpos : 0 < m := by omega
      let mnat := Int.toNat m
      have hmNat : (mnat : ℤ) = m := Int.toNat_of_nonneg (le_of_lt hmpos)
      refine ⟨mnat, ?_⟩
      have hge := ell_family_ge (k := k) (K := K) (n := n) (r := mnat) b
      have hcast : (n * (mnat + 1) : ℤ) ≤ ell k K (C + mnat • B) := Nat.cast_le.mpr hge
      have hbound : m ≤ (n * (mnat + 1) : ℤ) := by
        rw [← hmNat]
        have hn1 : (1 : ℤ) ≤ n := by exact_mod_cast hn
        nlinarith [show (0 : ℤ) < m from hmpos]
      linarith
  exact defect_le_of_family (k := k) (K := K) B C c₀ hmono hgrow D
/-- All divisors of sufficiently high degree have an effective representative in
their linear equivalence class. The bound depends only on the function field. -/
theorem exists_effective_bound : ∃ N : ℕ, ∀ D : DivisorA k K,
    (N : ℤ) ≤ deg k K D →
    ∃ f : Kˣ, 0 ≤ D + principalDivisorA k K (Additive.ofMul f) := by
  let bound := deg k K (basisPoleBound k K (Module.finBasis k⟮X⟯ K)) + 1 -
    Module.finrank k⟮X⟯ K
  refine ⟨bound.toNat, fun D hD => ?_⟩
  have h := defect_le_chart_family k K D
  change deg k K D + 1 - (ell k K D : ℤ) ≤ bound at h
  have hb := Int.self_le_toNat bound
  have hp : 0 < ell k K D := by omega
  let := finiteDimensional_RRspace k K D
  obtain ⟨g, hg⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := k)).mp hp
  have hg' : (g : K) ≠ 0 := fun hz => hg (Subtype.ext hz)
  refine ⟨Units.mk0 _ hg', le_add_principal_of_memRRspace k K hg' ?_⟩
  rw [sub_zero]
  exact g.property
end
end Submission.Obl.Mazur__pointed_proper_curve_jacobian_at_five.RiemannRoch
