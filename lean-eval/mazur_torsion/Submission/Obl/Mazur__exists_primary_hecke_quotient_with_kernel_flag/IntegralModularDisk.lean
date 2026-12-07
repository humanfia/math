import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.MarkedModularOrders
import Submission.Lib.CuspidalRootObstruction.Rational
namespace Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.IntegralModularDisk
open PowerSeries
open Submission.Lib.ModularCuspChart Submission.Lib.PrimeChartCusps Submission.Lib.PrimeChartNormalization
open Submission.Lib.CuspidalRootObstruction Submission.Lib.PrimeModularPolynomial Submission.Lib.ModularPolynomialChart
open MarkedModularOrders
open scoped PowerSeries Polynomial
noncomputable section
set_option backward.isDefEq.respectTransparency false
abbrev ZSeries := ℤ⟦X⟧
abbrev ZFrac := FractionRing ZSeries
abbrev seriesToBase := PowerSeries.map (Int.castRingHom BaseRing)
private def liftRange {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* C) (g : B →+* C) (hg : Function.Injective g) (h : ∀ x, f x ∈ g.range) :
    A →+* B :=
  let e := RingEquiv.ofBijective g.rangeRestrict
    ⟨fun _ _ eqn ↦ hg (congrArg Subtype.val eqn),g.rangeRestrict_surjective⟩
  e.symm.toRingHom.comp (f.codRestrict g.range h)
private theorem apply_liftRange {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* C) (g : B →+* C) (hg : Function.Injective g) (h : ∀ x, f x ∈ g.range) (x : A) :
    g (liftRange f g hg h x) = f x :=
  let e := RingEquiv.ofBijective g.rangeRestrict
    ⟨fun _ _ eqn ↦ hg (congrArg Subtype.val eqn),g.rangeRestrict_surjective⟩
  congrArg Subtype.val (e.apply_symm_apply ⟨f x,h x⟩)
variable (p : ℕ) [NeZero p]
/-- The original q-expansion field inside fractions of integral series. -/
def integerFraction : functionField p →+* ZFrac :=
  liftRange (functionField p).subtype intSeriesEmbedding intSeriesEmbedding.injective
    (fun x ↦ functionField_le_intSeries p x.property)
theorem integerFraction_spec (x : functionField p) :
    intSeriesEmbedding (integerFraction p x) = x.val := apply_liftRange ..
/-- The reciprocal invariant has integral coefficients and linear term one. -/
def reciprocal : ZSeries := X * jqInt.invOfUnit 1
theorem reciprocal_spec : seriesToBase reciprocal = invJ := by
  have h := congrArg seriesToBase (mul_invOfUnit jqInt 1 constantCoeff_jqInt)
  rw [map_mul, map_one] at h
  rw [reciprocal, map_mul, map_X, ← invJ_mul_jq, mul_assoc, h, mul_one]
theorem reciprocal_linear : coeff 1 reciprocal = 1 := by
  rw [reciprocal,coeff_one_mul,constantCoeff_X,coeff_one_X,constantCoeff_invOfUnit]
  simp
theorem fraction_parameter : integerFraction p (sourceParameter p) = algebraMap ZSeries ZFrac reciprocal := by
  apply intSeriesEmbedding.injective
  rw [integerFraction_spec, intSeriesEmbedding_apply, reciprocal_spec]
  rfl
private abbrev seriesEval : ℤ[X] →+* ZSeries := Polynomial.eval₂RingHom (Int.castRingHom ZSeries) reciprocal
private theorem integral_functions (x : order (sourceParameter p)) :
    integerFraction p x.val ∈ (algebraMap ZSeries ZFrac).range := by
  let F := functionField p
  let t := sourceParameter p
  let := (lineMap t).toAlgebra
  let := seriesEval.toAlgebra
  let u := integerFraction p
  let v := algebraMap ZSeries ZFrac
  have hc : u.comp (lineMap t) = v.comp seriesEval := by
    apply Polynomial.ringHom_ext' (Subsingleton.elim _ _)
    change u (Polynomial.eval₂ _ _ Polynomial.X) = v (Polynomial.eval₂ _ _ Polynomial.X)
    rw [Polynomial.eval₂_X, Polynomial.eval₂_X, fraction_parameter]
  let f : F →ₐ[ℤ[X]] ZFrac := ⟨u, RingHom.congr_fun hc⟩
  have hi : _root_.IsIntegral ZSeries (u x.val) := (x.property.map f).tower_top
  exact IsIntegrallyClosed.isIntegral_iff.mp hi
/-- An exact point of the full normalized integral chart on the formal disk. -/
def disk : order (sourceParameter p) →+* ZSeries :=
  letI := (lineMap (sourceParameter p)).toAlgebra
  liftRange ((integerFraction p).comp (order (sourceParameter p)).val.toRingHom)
    (algebraMap ZSeries ZFrac) (IsFractionRing.injective _ _) (integral_functions p)
theorem disk_spec (x : order (sourceParameter p)) :
    algebraMap ZSeries ZFrac (disk p x) = integerFraction p x.val := apply_liftRange ..
theorem disk_injective : Function.Injective (disk p) := by
  intro x y e
  apply Subtype.ext
  apply (integerFraction p).injective
  rw [← disk_spec,← disk_spec,e]
theorem disk_parameter :
    disk p (polynomialMap (sourceParameter p) Polynomial.X) = reciprocal := by
  apply IsFractionRing.injective ZSeries ZFrac
  rw [disk_spec]
  change integerFraction p (Polynomial.eval₂ _ _ Polynomial.X) = _
  rw [Polynomial.eval₂_X, fraction_parameter]
end
end Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.IntegralModularDisk
