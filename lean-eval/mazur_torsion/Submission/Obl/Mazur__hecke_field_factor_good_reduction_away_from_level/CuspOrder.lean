import Submission.Obl.Mazur__hecke_field_factor_good_reduction_away_from_level.SimpleBranch
import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.MarkedModularOrders
import Submission.Obl.Mazur__x0_section_reducing_to_infinity.Coordinate
namespace Submission.Obl.Mazur__hecke_field_factor_good_reduction_away_from_level
open Polynomial
open Submission.Lib.ModularCuspChart Submission.Lib.PrimeChartCusps
open Submission.Lib.ModularPolynomialChart Submission.Lib.PrimeModularPolynomial
open Submission.Obl.Mazur__x0_section_reducing_to_infinity
open Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.MarkedModularOrders
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
/-- Either orientation of the pair of reciprocal invariants. -/
structure CuspPair (p : ℕ) [Fact p.Prime] (F : Type) [Field F] where
  x : F
  y : F
  trans : Transcendental ℤ x
  other_trans : Transcendental ℤ y
  generates : ∀ M : Subfield F, x ∈ M → y ∈ M → M = ⊤
  equation : bivarEval (phi p) x⁻¹ y⁻¹ = 0
  other_equation : bivarEval (phi p) y⁻¹ x⁻¹ = 0
namespace CuspPair
variable (D : CuspPair p F)
def flip : CuspPair p F where
  x := D.y
  y := D.x
  trans := D.other_trans
  other_trans := D.trans
  generates M h₁ h₂ := D.generates M h₂ h₁
  equation := D.other_equation
  other_equation := D.equation
abbrev A := order D.x
abbrev t : D.A := polynomialMap D.x X
abbrev z : D.A := by
  let := (lineMap D.x).toAlgebra
  refine ⟨D.x^p * D.y⁻¹, cuspEquation p (X : ℤ[X]), cuspEquation_monic .., ?_⟩
  rw [eval₂_eq_eval_map, map_cuspEquation]
  change (cuspEquation p ((lineMap D.x) X)).eval _ = _
  rw [show lineMap D.x X = D.x from eval₂_X .., eval_cuspEquation p D.trans.ne_zero, D.equation,mul_zero]
private abbrev K := FractionRing ℤ[X]
private def genericMap : K →+* F :=
  IsFractionRing.lift (transcendental_iff_injective.mp D.trans : Function.Injective (lineMap D.x))
private theorem genericMap_scalar (a : ℤ[X]) :
    D.genericMap (algebraMap ℤ[X] K a) = lineMap D.x a := IsFractionRing.lift_algebraMap _ _
/-- The scalar extension to the function field of the reciprocal line. -/
abbrev genericAlgebra := D.genericMap.toAlgebra
private theorem primitive :
    letI := D.genericAlgebra
    Algebra.adjoin K {D.z.val} = ⊤ := by
  let := (lineMap D.x).toAlgebra
  let := D.genericAlgebra
  have : IsScalarTower ℤ[X] K F := IsScalarTower.of_algebraMap_eq fun a ↦ (D.genericMap_scalar a).symm
  let E := IntermediateField.adjoin K {D.z.val}
  have hz : D.z.val ∈ E := IntermediateField.subset_adjoin _ _ rfl
  have hx : D.x ∈ E := by
    have he : algebraMap K F (algebraMap ℤ[X] K X) = D.x :=
      (D.genericMap_scalar X).trans (eval₂_X ..)
    exact he ▸ E.algebraMap_mem _
  have hy : D.y ∈ E := by
    have he : D.y = D.x^p / D.z.val := by
      change D.y = D.x^p / (D.x^p * D.y⁻¹)
      field_simp [D.trans.ne_zero,D.other_trans.ne_zero]
    rw [he]
    exact E.div_mem (pow_mem hx p) hz
  have ht : E = ⊤ := top_unique fun z _ ↦
    show z ∈ E.toSubfield from (D.generates E.toSubfield hx hy).symm ▸ Set.mem_univ z
  exact (IntermediateField.adjoin_eq_top_iff_of_isAlgebraic (by
    rintro a (rfl : a = D.z.val)
    exact D.z.property.tower_top.isAlgebraic)).mp ht
private theorem finiteField :
    letI := D.genericAlgebra
    FiniteDimensional K F := by
  let := (lineMap D.x).toAlgebra
  let := D.genericAlgebra
  have : IsScalarTower ℤ[X] K F := IsScalarTower.of_algebraMap_eq fun a ↦ (D.genericMap_scalar a).symm
  have := Algebra.finite_adjoin_simple_of_isIntegral (D.z.property.tower_top (A := K))
  exact Module.Finite.of_surjective (Algebra.adjoin K {D.z.val}).val.toLinearMap
    fun a ↦ ⟨⟨a, D.primitive ▸ Algebra.mem_top⟩, rfl⟩
theorem fractions : IsFractionRing D.A F := by
  let := (lineMap D.x).toAlgebra
  let := D.genericAlgebra
  have : IsScalarTower ℤ[X] K F := IsScalarTower.of_algebraMap_eq fun a ↦ (D.genericMap_scalar a).symm
  have := D.finiteField
  exact integralClosure.isFractionRing_of_finite_extension K F
theorem normal : IsIntegrallyClosed D.A := by
  let := (lineMap D.x).toAlgebra
  let := D.genericAlgebra
  have : IsScalarTower ℤ[X] K F := IsScalarTower.of_algebraMap_eq fun a ↦ (D.genericMap_scalar a).symm
  have := D.finiteField
  exact integralClosure.isIntegrallyClosedOfFiniteExtension K
private theorem z_equation : (cuspEquation p D.t).eval D.z = 0 := by
  let := (lineMap D.x).toAlgebra
  apply Subtype.ext
  change D.A.val.toRingHom ((cuspEquation p D.t).eval D.z) = 0
  rw [← eval₂_at_apply, ← eval_map, map_cuspEquation]
  change (cuspEquation p ((lineMap D.x) X)).eval (D.x^p * D.y⁻¹) = 0
  rw [show lineMap D.x X = D.x from eval₂_X .., eval_cuspEquation p D.trans.ne_zero, D.equation,mul_zero]
set_option backward.isDefEq.respectTransparency true in
private theorem simple_residue {B k : Type*} [CommRing B] [Field k] (e : B →+* k) (t z : B)
    (hr : (cuspEquation p t).eval z = 0) (ht : e t = 0) (hz : e z ≠ 0) :
    e ((cuspEquation p t).derivative.eval z) ≠ 0 := by
  have h := congrArg e hr
  change e ((cuspEquation p t).eval z) = e 0 at h
  rw [← eval₂_at_apply, ← eval_map, map_cuspEquation, ht, cuspEquation_zero, phi_corner, map_zero] at h
  simp only [eval_add,eval_pow,eval_mul,eval_X,eval_C,Int.cast_neg,Int.cast_one,
    neg_one_mul,← sub_eq_add_neg,pow_succ] at h
  have he : e z = 1 := mul_left_cancel₀ (pow_ne_zero p hz) (by simpa only [mul_one] using sub_eq_zero.mp h)
  rw [← eval₂_at_apply, ← eval_map, ← derivative_map, map_cuspEquation, ht, he,
    cuspEquation_zero, phi_corner]
  rw [show (X^(p+1) + C ((-1 : ℤ) : k) * X^p : k[X]) = X^p * (X - 1) by
    simp only [pow_succ,Int.cast_neg,Int.cast_one, map_neg C, map_one C]; ring, derivative_mul, eval_add, eval_mul, eval_mul]
  simp
set_option backward.isDefEq.respectTransparency true in
/-- The branch on which the scaled second j-invariant is a unit is smooth
at every cusp prime, in every residue characteristic. -/
theorem smooth_of_unit (P : Ideal D.A) [P.IsPrime] (ht : D.t ∈ P) (hz : D.z ∉ P) :
    Algebra.IsSmoothAt ℤ P := by
  let := (lineMap D.x).toAlgebra
  let := D.genericAlgebra
  have : IsScalarTower ℤ[X] K F := IsScalarTower.of_algebraMap_eq fun a ↦ (D.genericMap_scalar a).symm
  have := D.finiteField
  have : CharZero K := IsFractionRing.charZero ℤ[X]
  have : Algebra.IsSeparable K F := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have := IsIntegralClosure.finite ℤ[X] K F D.A
  have : Algebra.FinitePresentation ℤ[X] D.A := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  let k := P.ResidueField
  let e := algebraMap D.A k
  have he : e D.t = 0 := (Ideal.algebraMap_residueField_eq_zero (I := P)).mpr ht
  have hez : e D.z ≠ 0 := fun h ↦ hz ((Ideal.algebraMap_residueField_eq_zero (I := P)).mp h)
  let g : (ℤ[X])[X] := cuspEquation p (X : ℤ[X])
  have hgm : g.map (algebraMap ℤ[X] D.A) = cuspEquation p D.t := map_cuspEquation p (algebraMap ℤ[X] D.A) X
  have H := smoothAt_normal_primitive (K := K) D.z D.primitive P g (by
    rw [aeval_def, eval₂_eq_eval_map,hgm]; exact D.z_equation) (by
    intro hd
    have h := (Ideal.algebraMap_residueField_eq_zero (I := P)).mpr hd
    change e (aeval D.z g.derivative) = 0 at h
    rw [aeval_def,eval₂_eq_eval_map,← derivative_map,hgm] at h
    exact simple_residue e _ _ D.z_equation he hez h)
  exact Algebra.FormallySmooth.comp ℤ ℤ[X] (Localization.AtPrime P)
end CuspPair
end
end Submission.Obl.Mazur__hecke_field_factor_good_reduction_away_from_level
