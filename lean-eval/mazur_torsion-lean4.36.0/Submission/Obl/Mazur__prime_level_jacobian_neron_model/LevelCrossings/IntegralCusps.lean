-- Adapted from this LOT tree, o098/x0233 at 5ba9177, Submission/Obl/Mazur__prime_level_jacobian_split_toric_reduction/LevelCrossings/IntegralCusps.lean.
-- Adapted from this tree, o097/x0221, NodalCurve/IntegralCusps.lean at 8059307.
import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ArithmeticMark
import Submission.Obl.Mazur__hecke_field_factor_good_reduction_away_from_level.CuspSmooth
namespace Submission.Obl.Mazur__prime_level_jacobian_neron_model.LevelCrossings.IntegralCusps
open AlgebraicGeometry CategoryTheory Limits Polynomial
open Submission.Lib.ModularCuspChart Submission.Lib.PrimeChartCusps Submission.Lib.PrimeChartNormalization
open Submission.Lib.GeometricDivisors
open Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag
open Submission.Obl.Mazur__hecke_field_factor_good_reduction_away_from_level
open Submission.Obl.Mazur__x0_section_reducing_to_infinity
open Submission.Lib.CuspDivisorFiber (pullSection_fst)
open Submission.Obl.Mazur__hecke_translate_unramified_stalk.MarkedRestriction
open ArithmeticCurve MarkedModularOrders
open scoped TensorProduct
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable (p : ℕ) [Fact p.Prime]
abbrev A := order (sourceParameter p)
abbrev t : A p := polynomialMap (sourceParameter p) X
abbrev infinityChar : A p →+* ℤ := PowerSeries.constantCoeff.comp (IntegralModularDisk.disk p)
abbrev rationalZero : A p →+* ℚ :=
  (algebraMap BaseRing ℚ).comp ((zeroCuspChar p).toRingHom.comp (GenericOrderComparison.toChart p))
private theorem toChart_t : GenericOrderComparison.toChart p (t p) = parameter p := by
  apply Subtype.ext
  change IntegralModularDisk.seriesToBase (IntegralModularDisk.disk p (t p)) = invJ
  rw [IntegralModularDisk.disk_parameter, IntegralModularDisk.reciprocal_spec]
theorem rationalZero_t : rationalZero p (t p) = 0 := by
  change algebraMap BaseRing ℚ (zeroCuspChar p (GenericOrderComparison.toChart p (t p))) = _
  rw [toChart_t,zeroCuspChar_parameter,map_zero]
private theorem integer_values (a : A p) : rationalZero p a ∈ (Int.castRingHom ℚ).range := by
  let := (lineMap (sourceParameter p)).toAlgebra
  have eq : (algebraMap ℤ ℚ).comp (evalRingHom (0:ℤ)) =
      (rationalZero p).comp (algebraMap ℤ[X] (A p)) := by
    apply Polynomial.ringHom_ext' (Subsingleton.elim _ _)
    change (Int.castRingHom ℚ) (X.eval 0) = rationalZero p (t p)
    rw [eval_X,map_zero,rationalZero_t]
  exact IsIntegrallyClosed.isIntegral_iff.mp <| IsIntegral.map_of_comp_eq (evalRingHom (0:ℤ)) _ eq
    (IsIntegralClosure.isIntegral ℤ[X] (functionField p) a)
/-- Width-p cusp on the integral reciprocal chart. -/
def zeroChar : A p →+* ℤ :=
  let i := Int.castRingHom ℚ
  let e := RingEquiv.ofLeftInverse (f := i) (Function.leftInverse_invFun (Int.cast_injective (α := ℚ)))
  e.symm.toRingHom.comp ((rationalZero p).codRestrict i.range (integer_values p))
theorem zeroChar_spec (a : A p) : (zeroChar p a : ℚ) = rationalZero p a := by
  let i := Int.castRingHom ℚ
  let e := RingEquiv.ofLeftInverse (f := i) (Function.leftInverse_invFun (Int.cast_injective (α := ℚ)))
  exact congrArg Subtype.val (e.apply_symm_apply ⟨_,integer_values p a⟩)
theorem toChart_zero (a : A p) :
    (zeroChar p a : BaseRing) = zeroCuspChar p (GenericOrderComparison.toChart p a) :=
  Subtype.ext (zeroChar_spec p a)
theorem zeroChar_t : zeroChar p (t p) = 0 := by
  apply Int.cast_injective (α := ℚ)
  rw [zeroChar_spec,rationalZero_t,Int.cast_zero]
theorem infinityChar_t : infinityChar p (t p) = 0 := by
  change PowerSeries.constantCoeff (IntegralModularDisk.disk p (t p)) = _
  rw [IntegralModularDisk.disk_parameter,IntegralModularDisk.reciprocal,map_mul,PowerSeries.constantCoeff_X,zero_mul]
private abbrev pair : CuspPair p (functionField p) := by
  let : CharZero (PowerSeries BaseRing) := PowerSeries.constantCoeff.charZero
  let : CharZero (FractionRing (PowerSeries BaseRing)) := IsFractionRing.charZero ..
  let : CharZero (functionField p) := (functionField p).subtype.charZero
  have hj := Submission.Obl.Mazur__normalized_finite_j_open_smooth.source_j_transcendental p
  have ht := (show Transcendental ℚ (sourceParameter p) from fun h ↦ hj h.inv).restrictScalars (by exact Int.cast_injective (α := ℚ))
  have hu : Transcendental ℤ (targetParameter p) := by
    obtain ⟨w,hw,_,_⟩ := exists_fricke p
    rw [← hw]
    exact fun h ↦ ht ((isAlgebraic_algHom_iff (f := w.toIntAlgEquiv.toAlgHom) w.injective).mp h)
  have he : Submission.Lib.ModularPolynomialChart.bivarEval (Submission.Lib.PrimeModularPolynomial.phi p)
      (sourceParameter p)⁻¹ (targetParameter p)⁻¹ = 0 :=
    (functionField p).subtype.injective (by rw [Submission.Lib.ModularPolynomialChart.map_bivarEval,map_zero]; exact Submission.Lib.ModularPolynomialChart.chart_modular_equation p)
  exact ⟨_,_,ht,hu,parameter_generators p,he,(fricke_relation p _).mp he⟩
/-- The integral primitive cusp coordinate, in the same integer normalization
used to construct the complete curve. -/
def primitive : A p := (pair p).z
private theorem primitive_chart : GenericOrderComparison.toChart p (primitive p) = cuspCoordinate p := by
  apply Subtype.ext
  apply IsFractionRing.injective (PowerSeries BaseRing) (FractionRing (PowerSeries BaseRing))
  have e := congrArg Subtype.val (GenericOrderComparison.toChart_field p (primitive p))
  refine e.trans ?_
  let ι := algebraMap (PowerSeries BaseRing) (FractionRing (PowerSeries BaseRing))
  change (ι invJ)^p * (ι (PowerSeries.subst (PowerSeries.X ^ p) invJ))⁻¹ = ι (cuspCoordinate p : PowerSeries BaseRing)
  have eq := congrArg ι (cuspCoordinate_mul p)
  rw [map_mul,map_pow] at eq
  have hi : ι invJ ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective ..)).mpr invJ_ne
  have hn := right_ne_zero_of_mul (eq.trans_ne (pow_ne_zero p hi))
  exact ((eq_mul_inv_iff_mul_eq₀ hn).mpr eq).symm
theorem zeroChar_primitive : zeroChar p (primitive p) = 0 := by
  apply Int.cast_injective (α := BaseRing)
  rw [toChart_zero,primitive_chart,zeroCuspChar_of_mul p _ (cuspCoordinate_mul p),Int.cast_zero]
theorem infinityChar_primitive : infinityChar p (primitive p) = 1 := by
  apply Int.cast_injective (α := BaseRing)
  rw [Int.cast_one]
  have h := congrArg (fun z : chartAlgebra p ↦ PowerSeries.constantCoeff (z : PowerSeries BaseRing)) (primitive_chart p)
  exact h.trans (cuspCoordinate_const p)
/-- The width-p integral section of the arithmetic curve and its scalar extensions. -/
def zeroSection : Over.mk (𝟙 (Spec (.of ℤ))) ⟶ model p :=
  Over.homMk (Spec.map (CommRingCat.ofHom (zeroChar p)) ≫ (inclusion p 1).left) (over_int _ _)
def zeroOver (S : Type) [CommRing S] := pullSection (scalarMap ℤ S) (zeroSection p)
private theorem chart_zero :
    (zeroCusp p).left ≫ chartToIntegral p = scalarMap ℤ BaseRing ≫ (zeroSection p).left := by
  change Spec.map _ ≫ Spec.map _ ≫ _ = Spec.map _ ≫ Spec.map _ ≫ _
  simp only [← Category.assoc, ← Spec.map_comp]
  congr 1
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a ↦ (toChart_zero p a).symm))
theorem rational_zero :
    pullSection Submission.Lib.PrimeChartGenericFiber.genericInclusion (zeroCusp p) ≫ rationalInclusion p = zeroOver p ℚ := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · rw [Over.comp_left, Category.assoc, rationalInclusion_fst, ← Category.assoc, pullSection_fst,
      Category.assoc, chart_zero, ← Category.assoc]
    exact (congrArg (· ≫ (zeroSection p).left) (over_int _ _)).trans (pullSection_fst _ _).symm
  · exact (pullSection _ (zeroCusp p) ≫ rationalInclusion p).w.trans (zeroOver p ℚ).w.symm
/-- The cusps remain distinct after reduction in every characteristic. -/
theorem distinct_fiber (S : Type) [CommRing S] [Nontrivial S] : zeroOver p S ≠ sectionOver p S := by
  intro h
  have e := congrArg (fun q : Over.mk (𝟙 (Spec (.of S))) ⟶ fiber p S ↦ q.left ≫ pullback.fst _ _) h
  change (pullSection _ _).left ≫ _ = (pullSection _ _).left ≫ _ at e
  simp only [pullSection_fst] at e
  have := open_inclusion p 1
  change scalarMap ℤ S ≫ Spec.map _ ≫ (inclusion p 1).left =
    scalarMap ℤ S ≫ Spec.map _ ≫ Spec.map _ ≫ (inclusion p 1).left at e
  simp only [← Category.assoc, ← Spec.map_comp, cancel_mono, Spec.map_inj] at e
  have v := congrArg (fun g : CommRingCat.of (A p) ⟶ CommRingCat.of S ↦ g (primitive p)) e
  change (zeroChar p (primitive p) : S) = (infinityChar p (primitive p) : S) at v
  simp only [zeroChar_primitive,infinityChar_primitive,Int.cast_zero,Int.cast_one,zero_ne_one] at v
end
end Submission.Obl.Mazur__prime_level_jacobian_neron_model.LevelCrossings.IntegralCusps
