import Submission.Lib.LegendreCover.LegendreJ
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Localization.Algebra
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.Polynomial.IntegralNormalization
import Mathlib.RingTheory.Polynomial.IsIntegral
/-! Adapted from: here:root (a45f0b9). -/
namespace Submission.Lib.LegendreCover
open Polynomial
open scoped nonZeroDivisors
noncomputable section
variable (R : Type*) [CommRing R]
/-- The Legendre line with its three cusps removed. -/
abbrev denominator : R[X] := X * (X - 1)
abbrev chart := Localization.Away (denominator R)
def tLineMap : R[X] →+* chart R := algebraMap R[X] (chart R)
abbrev chartT := tLineMap R X
abbrev v := tLineMap R (denominator R)
def invV : chart R := IsLocalization.Away.invSelf (denominator R)
def normalizedJ := (v R + 1)^3 * invV R ^ 2
def chartJ := 256 * normalizedJ R
def jLineMap : R[X] →+* chart R :=
  eval₂RingHom ((tLineMap R).comp C) (chartJ R)
@[simp] theorem jLineMap_X : jLineMap R X = chartJ R := eval₂_X ..
@[simp] theorem jLineMap_C (r : R) : jLineMap R (C r) = tLineMap R (C r) := eval₂_C ..
theorem v_eq : v R = chartT R * (chartT R - 1) := by simp only [v, denominator, map_mul, map_sub, map_one, chartT]
theorem v_mul_invV : v R * invV R = 1 := IsLocalization.Away.mul_invSelf _
theorem normalizedJ_mul_v_sq : normalizedJ R * v R ^ 2 = (v R+1)^3 := by
  rw [normalizedJ, mul_assoc, ← mul_pow, mul_comm (invV R), v_mul_invV, one_pow, mul_one]
theorem invV_eq_polynomial : invV R = normalizedJ R * v R - v R ^ 2 - 3*v R - 3 := by
  have h : v R * (normalizedJ R * v R - v R ^ 2 - 3*v R - 3) = 1 := by
    linear_combination normalizedJ_mul_v_sq R
  calc invV R = invV R * (v R * _) := (by rw [h, mul_one])
       _ = (v R * invV R) * (normalizedJ R * v R - v R ^ 2 - 3*v R - 3) := by ring
       _ = _ := by rw [v_mul_invV, one_mul]
private theorem chart_fraction (x : chart R) : ∃ (n : ℕ) (p : R[X]), x * v R^n = tLineMap R p :=
  IsLocalization.Away.surj (denominator R) x
private theorem recover_normalized (k : R) (hk : k * 256 = 1) :
    tLineMap R (C k) * chartJ R = normalizedJ R := by
  rw [chartJ, ← mul_assoc, ← map_ofNat (tLineMap R) 256, ← map_mul, ← C_ofNat, ← C_mul, hk, C_1, map_one, one_mul]
private theorem chartT_integral [Nontrivial R] (k : R) (hk : k*256 = 1) :
    letI := (jLineMap R).toAlgebra
    IsIntegral R[X] (chartT R) := by
  let := (jLineMap R).toAlgebra
  refine ⟨sextic (C k * X : R[X]), sextic_monic _, ?_⟩
  simp only [sextic, eval₂_sub, eval₂_pow, eval₂_add, eval₂_mul, eval₂_X, eval₂_one, eval₂_C,
    RingHom.algebraMap_toAlgebra, map_mul, jLineMap_X, jLineMap_C, ← v_eq]
  rw [recover_normalized R k hk, ← map_mul, normalizedJ_mul_v_sq, sub_self]
private theorem chartT_generates (k : R) (hk : k * 256 = 1) :
    letI := (jLineMap R).toAlgebra
    Algebra.adjoin R[X] ({chartT R} : Set (chart R)) = ⊤ := by
  let := (jLineMap R).toAlgebra
  let B := Algebra.adjoin R[X] ({chartT R} : Set (chart R))
  have ht : chartT R ∈ B := Algebra.subset_adjoin (Set.mem_singleton _)
  have hconst (r : R) : tLineMap R (C r) ∈ B := jLineMap_C R r ▸ B.algebraMap_mem (C r)
  have hv : v R ∈ B := v_eq R ▸ B.mul_mem ht (B.sub_mem ht B.one_mem)
  have hj : chartJ R ∈ B := jLineMap_X R ▸ B.algebraMap_mem X
  have hnormalized : normalizedJ R ∈ B := recover_normalized R k hk ▸ B.mul_mem (hconst k) hj
  have hi : invV R ∈ B := by
    rw [invV_eq_polynomial]
    exact B.sub_mem (B.sub_mem (B.sub_mem (B.mul_mem hnormalized hv) (B.pow_mem hv _))
      (B.mul_mem (B.natCast_mem 3) hv)) (B.natCast_mem 3)
  have hp (p : R[X]) : tLineMap R p ∈ B := by
    induction p using Polynomial.induction_on with
    | C r => exact hconst r
    | add _ _ hp hq => rw [map_add]; exact B.add_mem hp hq
    | monomial n r _ => rw [map_mul, map_pow]; exact B.mul_mem (hconst r) (B.pow_mem ht _)
  apply top_unique
  intro x _
  obtain ⟨n,p,e⟩ := chart_fraction R x
  change x * v R ^ n = tLineMap R p at e
  have ex : x = tLineMap R p * invV R ^ n := by
    rw [← e, mul_assoc, ← mul_pow, v_mul_invV, one_pow, mul_one]
  exact ex ▸ B.mul_mem (hp p) (B.pow_mem hi n)
/-- The morphism from the ordered Legendre chart to the finite j-line is finite
whenever 2 is invertible in the coefficient ring. -/
theorem jLineMap_finite [Nontrivial R] (h : IsUnit (256 : R)) : (jLineMap R).Finite := by
  obtain ⟨k, hk⟩ := isUnit_iff_exists_inv.mp h
  have hk' : k * 256 = 1 := by rwa [mul_comm]
  let := (jLineMap R).toAlgebra
  let : Module R[X] (chart R) := (jLineMap R).toAlgebra.toModule
  let B := Algebra.adjoin R[X] ({chartT R} : Set (chart R))
  have : Module.Finite R[X] B := Algebra.finite_adjoin_simple_of_isIntegral (chartT_integral R k hk')
  exact Module.Finite.of_surjective B.val.toLinearMap (fun x => ⟨⟨x, by
    change x ∈ Algebra.adjoin R[X] ({chartT R} : Set (chart R))
    rw [chartT_generates R k hk']; trivial⟩, rfl⟩)
variable [IsDomain R]
private theorem denominator_ne : denominator R ≠ 0 :=
  mul_ne_zero X_ne_zero (by simpa only [C_1] using X_sub_C_ne_zero (1 : R))
theorem chart_domain : IsDomain (chart R) := IsLocalization.Away.isDomain (chart R) (denominator_ne R)
theorem chart_integrallyClosed [IsIntegrallyClosed R] : IsIntegrallyClosed (chart R) :=
  isIntegrallyClosed_of_isLocalization (chart R) (Submonoid.powers (denominator R))
    (powers_le_nonZeroDivisors_of_noZeroDivisors (denominator_ne R))
section FractionField
variable [Algebra R ℚ] [IsFractionRing R ℚ]
def tFieldMap : R[X] →+* F := (algebraMap ℚ[X] F).comp (mapRingHom (algebraMap R ℚ))
omit [IsDomain R] in
theorem tFieldMap_injective : Function.Injective (tFieldMap R) :=
  (IsFractionRing.injective ℚ[X] F).comp (Polynomial.map_injective _ (IsFractionRing.injective R ℚ))
theorem tFieldMap_fractionRing :
    letI := (tFieldMap R).toAlgebra
    IsFractionRing R[X] F := by
  let := (tFieldMap R).toAlgebra
  let := Polynomial.algebra R ℚ
  let : SMul R[X] F := (tFieldMap R).toAlgebra.toSMul
  let : SMul ℚ[X] F := (inferInstance : Algebra ℚ[X] F).toSMul
  have : IsScalarTower R[X] ℚ[X] F := IsScalarTower.of_algebraMap_eq' rfl
  have := Polynomial.isLocalization (nonZeroDivisors R) ℚ
  let M := (nonZeroDivisors R).map (C (R := R))
  have := IsLocalization.localization_localization_isLocalization M (nonZeroDivisors ℚ[X]) F
  exact IsFractionRing.of_semifield_isLocalization
    (IsLocalization.localizationLocalizationSubmodule M (nonZeroDivisors ℚ[X])) F
private theorem denominator_unit : IsUnit (tFieldMap R (denominator R)) :=
  isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (tFieldMap_injective R)).mpr (denominator_ne R))
/-- The inclusion of the Legendre chart in its rational function field. -/
def chartToField : chart R →+* F := IsLocalization.Away.lift (denominator R) (denominator_unit R)
@[simp] theorem chartToField_tLine (p : R[X]) : chartToField R (tLineMap R p) = tFieldMap R p :=
  IsLocalization.Away.lift_eq _ _ _
@[simp] theorem chartToField_T : chartToField R (chartT R) = t := by
  rw [chartT, chartToField_tLine]
  change algebraMap ℚ[X] F (X.map (algebraMap R ℚ)) = t
  rw [Polynomial.map_X, RatFunc.algebraMap_X]
theorem chart_fractionRing :
    letI := (chartToField R).toAlgebra
    IsFractionRing (chart R) F := by
  let := (tFieldMap R).toAlgebra
  let := (chartToField R).toAlgebra
  have : IsFractionRing R[X] F := tFieldMap_fractionRing R
  have : IsScalarTower R[X] (chart R) F := IsScalarTower.of_algebraMap_eq fun p =>
    (chartToField_tLine R p).symm
  exact IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (Submonoid.powers (denominator R)) (chart R) F
/-- The generic finite-j morphism on the chart is the anharmonic invariant. -/
theorem chartToField_J : chartToField R (chartJ R) = j := by
  have hv : chartToField R (v R) = t*(t-1) := by rw [v_eq, map_mul, map_sub, chartToField_T, map_one]
  have he := congrArg (chartToField R) (v_mul_invV R)
  rw [map_mul, map_one, hv] at he
  have hn : t*(t-1) ≠ 0 := left_ne_zero_of_mul_eq_one he
  have hi : chartToField R (invV R) = (t*(t-1))⁻¹ := by rw [← one_div, eq_div_iff hn]; rwa [mul_comm]
  rw [chartJ, normalizedJ, map_mul, map_mul, map_pow, map_pow, map_add, map_one, map_ofNat, hv, hi]
  unfold j jValue
  have h1 : t-1 ≠ 0 := right_ne_zero_of_mul hn
  have h0 : t ≠ 0 := left_ne_zero_of_mul hn
  field_simp [h0, h1, neg_ne_zero.mpr h1, show (1:F)-t ≠ 0 from sub_ne_zero.mpr (Ne.symm <| sub_ne_zero.mp h1)]
  ring
/-- Evaluating j embeds the polynomial base in the field of the Legendre chart. -/
def jFieldMap : R[X] →+* F := (chartToField R).comp (jLineMap R)
end FractionField
end
end Submission.Lib.LegendreCover
