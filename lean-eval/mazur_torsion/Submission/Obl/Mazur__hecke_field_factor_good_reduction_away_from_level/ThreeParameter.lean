-- Adapted from o093/x0210 and x0211 at 76d217c.
import Mathlib
namespace Submission.Obl.Mazur__hecke_field_factor_good_reduction_away_from_level.ThreeParameter
open Polynomial
open scoped TensorProduct nonZeroDivisors
noncomputable section
variable (R : Type*) [CommRing R]
abbrev denominator : R[X] := X ^ 3 - 27
abbrev Chart := Localization.Away (denominator R)
def parameterMap : R[X] →+* Chart R := algebraMap R[X] _
abbrev t := parameterMap R X
def delta := parameterMap R (denominator R)
def invDelta : Chart R := IsLocalization.Away.invSelf (denominator R)
def j := t R ^ 3 * (t R ^ 3 - 24) ^ 3 * invDelta R
theorem delta_eq : delta R = t R ^ 3 - 27 := by
  simp only [delta, denominator, t, map_sub, map_pow, map_ofNat]
theorem delta_mul_inv : delta R * invDelta R = 1 := IsLocalization.Away.mul_invSelf _
theorem j_mul_delta : j R * delta R = t R ^ 3 * (t R ^ 3 - 24) ^ 3 := by
  rw [j, mul_assoc, mul_comm (invDelta R), delta_mul_inv, mul_one]
/-- The map to the finite j-line. -/
def jLineMap : R[X] →+* Chart R := eval₂RingHom ((parameterMap R).comp C) (j R)
@[simp] theorem jLineMap_X : jLineMap R X = j R := eval₂_X ..
@[simp] theorem jLineMap_C (r : R) : jLineMap R (C r) = parameterMap R (C r) := eval₂_C ..
/-- The chart carries the equation y²+txy+y=x³. -/
def curve : WeierstrassCurve (Chart R) := ⟨t R, 0, 1, 0, 0⟩
theorem curve_delta : (curve R).Δ = delta R := by
  rw [delta_eq]
  simp only [curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring
scoped instance : (curve R).IsElliptic := ⟨curve_delta R ▸ isUnit_iff_exists_inv.mpr
  ⟨invDelta R, delta_mul_inv R⟩⟩
theorem curve_j : (curve R).j = j R := by
  apply (show IsUnit (delta R) from (curve_delta R) ▸ (curve R).isUnit_Δ).mul_left_inj.mp
  rw [j_mul_delta, ← curve_delta]
  change ↑(curve R).Δ'⁻¹ * (curve R).c₄ ^ 3 * ↑(curve R).Δ' = _
  rw [mul_right_comm, Units.inv_mul, one_mul]
  simp [curve, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  ring
def equation {B : Type*} [CommRing B] (c : B) : B[X] :=
  X ^ 3 * (X ^ 3 - 24) ^ 3 - C c * (X ^ 3 - 27)
theorem equation_monic {B : Type*} [CommRing B] [Nontrivial B] (c : B) : (equation c).Monic := by
  apply monic_of_natDegree_le_of_coeff_eq_one 12
  · unfold equation
    compute_degree
  · unfold equation
    compute_degree <;> norm_num
private theorem parameter_integral [Nontrivial R] :
    letI := (jLineMap R).toAlgebra
    IsIntegral R[X] (t R) := by
  let := (jLineMap R).toAlgebra
  refine ⟨equation (X : R[X]), equation_monic _, ?_⟩
  simp only [equation, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, eval₂_ofNat,
    eval₂_C, RingHom.algebraMap_toAlgebra, jLineMap_X, ← delta_eq, j_mul_delta, sub_self]
private theorem chart_fraction (x : Chart R) :
    ∃ n : ℕ, ∃ p : R[X], x * delta R ^ n = parameterMap R p :=
  IsLocalization.Away.surj (denominator R) x
private theorem chart_generates (h3 : IsUnit (3 : R)) :
    letI := (jLineMap R).toAlgebra
    Algebra.adjoin R[X] {t R} = ⊤ := by
  let := (jLineMap R).toAlgebra
  let B := Algebra.adjoin R[X] {t R}
  have ht : t R ∈ B := Algebra.self_mem_adjoin_singleton _ _
  have hd : delta R ∈ B := delta_eq R ▸ B.sub_mem (B.pow_mem ht 3) (B.natCast_mem 27)
  have hj : j R ∈ B := jLineMap_X R ▸ B.algebraMap_mem X
  have hc (r : R) : parameterMap R (C r) ∈ B := jLineMap_C R r ▸ B.algebraMap_mem (C r)
  have h729 : IsUnit (729 : R) := by convert h3.pow 6 using 1; norm_num
  obtain ⟨c, hc729⟩ := isUnit_iff_exists_inv.mp h729
  let b := j R - delta R ^ 3 - 36 * delta R ^ 2 - 270 * delta R - 756
  have hb : b ∈ B := B.sub_mem (B.sub_mem (B.sub_mem (B.sub_mem hj (B.pow_mem hd 3))
    (B.mul_mem (B.natCast_mem 36) (B.pow_mem hd 2))) (B.mul_mem (B.natCast_mem 270) hd))
    (B.natCast_mem 756)
  have hb' : b * delta R = 729 := by
    dsimp only [b]
    have h := j_mul_delta R
    rw [delta_eq] at h ⊢
    linear_combination h
  have hconst : (729 : Chart R) * parameterMap R (C c) = 1 := by
    simpa only [map_mul, map_ofNat, map_one, RingHom.comp_apply] using congrArg ((parameterMap R).comp C) hc729
  have hi : invDelta R ∈ B := by
    have eq : invDelta R = b * parameterMap R (C c) := by
      apply (isUnit_iff_exists_inv.mpr ⟨invDelta R, delta_mul_inv R⟩).mul_left_inj.mp
      rw [mul_comm (invDelta R), delta_mul_inv, mul_right_comm, hb', hconst]
    exact eq ▸ B.mul_mem hb (hc c)
  have hp (p : R[X]) : parameterMap R p ∈ B := by
    induction p using Polynomial.induction_on with
    | C r => exact hc r
    | add _ _ hp hq => rw [map_add]; exact B.add_mem hp hq
    | monomial n r _ => rw [map_mul, map_pow]; exact B.mul_mem (hc r) (B.pow_mem ht _)
  apply top_unique
  intro x _
  obtain ⟨n, p, he⟩ := chart_fraction R x
  have hx : x = parameterMap R p * invDelta R ^ n := by
    rw [← he, mul_assoc, ← mul_pow, delta_mul_inv, one_pow, mul_one]
  exact hx ▸ B.mul_mem (hp p) (B.pow_mem hi n)
/-- The displayed j-map is finite over any base in which 3 is a unit. -/
theorem jLineMap_finite [Nontrivial R] (h3 : IsUnit (3 : R)) : (jLineMap R).Finite := by
  let := (jLineMap R).toAlgebra
  let : Module R[X] (Chart R) := (jLineMap R).toAlgebra.toModule
  let B := Algebra.adjoin R[X] {t R}
  have : Module.Finite R[X] B := Algebra.finite_adjoin_simple_of_isIntegral (parameter_integral R)
  exact Module.Finite.of_surjective B.val.toLinearMap fun x ↦ ⟨⟨x, by
    change x ∈ Algebra.adjoin R[X] {t R}
    rw [chart_generates R h3]
    trivial⟩, rfl⟩
theorem denominator_ne [Nontrivial R] : denominator R ≠ 0 := by
  have : (denominator R).natDegree = 3 := by unfold denominator; compute_degree; simp
  exact fun h ↦ by simp [h] at this
theorem chart_domain [IsDomain R] : IsDomain (Chart R) := IsLocalization.Away.isDomain _ (denominator_ne R)
theorem chart_normal [IsDomain R] [IsIntegrallyClosed R] : IsIntegrallyClosed (Chart R) :=
  isIntegrallyClosed_of_isLocalization _ (Submonoid.powers (denominator R))
    (powers_le_nonZeroDivisors_of_noZeroDivisors (denominator_ne R))
/-- Scalar extension of the parameter chart commutes with the open immersion into the t-line. -/
def fiberEquiv (k : Type*) [CommRing k] [Algebra R k] : k ⊗[R] Chart R ≃+* Chart k := by
  let g := (1 : k) ⊗ₜ[R] denominator R
  let e := (polyEquivTensor R k).symm.toRingEquiv
  have hg : e g = denominator k := by
    change (polyEquivTensor R k).symm ((1 : k) ⊗ₜ[R] denominator R) = _
    simp [polyEquivTensor_symm_apply_tmul_eq_smul, denominator]
  refine (IsLocalization.Away.tensorProductEquivTMulRight R k (denominator R) (Chart R)).toRingEquiv.trans ?_
  exact IsLocalization.ringEquivOfRingEquiv (M := Submonoid.powers g)
    (T := Submonoid.powers (denominator k)) (Localization.Away g) (Chart k) e
    (by rw [Submonoid.map_powers]; exact congrArg Submonoid.powers hg)
theorem chart_fiber_dedekind (k : Type*) [Field k] [Algebra R k] :
    IsDedekindDomain (Chart R ⊗[R] k) := by
  let e := ((Algebra.TensorProduct.comm R (Chart R) k).toRingEquiv.trans (fiberEquiv R k)).symm
  have := chart_domain k
  have : IsDomain (Chart R ⊗[R] k) := e.toMulEquiv.isDomain_iff.mp inferInstance
  have : IsPrincipalIdealRing (Chart k) := ⟨fun I ↦ by
    rw [← IsLocalization.map_under (Submonoid.powers (denominator k)) (Chart k) I]
    infer_instance⟩
  have : IsPrincipalIdealRing (Chart R ⊗[R] k) := IsPrincipalIdealRing.of_surjective e e.surjective
  infer_instance
end
end Submission.Obl.Mazur__hecke_field_factor_good_reduction_away_from_level.ThreeParameter
