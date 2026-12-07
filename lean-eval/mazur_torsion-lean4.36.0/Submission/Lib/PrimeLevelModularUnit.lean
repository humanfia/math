-- Adapted from: here:root
import Submission.Lib.PrimeLevelModularUnit.CuspidalIntegrality
import Submission.Lib.CuspidalDivisorCriterion
namespace Submission.Lib.PrimeLevelModularUnit
open Lib.ModularCuspChart Lib.CuspidalRootObstruction Lib.CuspidalDivisorCriterion
open AlgebraicGeometry CategoryTheory Limits
open scoped PowerSeries
noncomputable section
variable (p : ℕ) [Fact p.Prime]
theorem fieldUnit_ne_zero : fieldUnit p ≠ 0 := by
  obtain ⟨e,_,_,he⟩ := exists_analytic_embedding p
  intro h
  have hu : IsUnit (holInclusion (analyticUnit p)) := (holomorphicDiscriminantUnit p).isUnit.map holInclusion
  exact hu.ne_zero (he.symm.trans (by rw [h,map_zero]))
open AlgebraicGeometry in
/-- At any valuation stalk over ℚ where j is regular, the geometric divisor
coefficient of the extended discriminant ratio is zero. -/
theorem ord_unit_eq_zero_at_finite_j {X : Scheme} [IsIntegral X] [IsLocallyNoetherian X]
    (x : X) [ValuationRing (X.presheaf.stalk x)] (e : functionField p →+* X.functionField)
    (q : ℚ →+* X.presheaf.stalk x)
    (hj : e (jBase p) ∈ (algebraMap (X.presheaf.stalk x) X.functionField).range) :
    X.ord (e (fieldUnit p)) x = 0 := by
  let S := X.presheaf.stalk x
  let t := algebraMap S X.functionField
  let V : ValuationSubring X.functionField := ⟨t.range,ValuationRing.isInteger_or_isInteger S⟩
  have hq : t.comp q = e.comp (Rat.castHom (functionField p)) := Subsingleton.elim _ _
  have hc (r : ℚ) : e (r : functionField p) ∈ V := ⟨q r,RingHom.congr_fun hq r⟩
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := discriminant_ratio_unit_after_base_change p e V hc hj
  change t a = e (fieldUnit p) at ha
  change t b = e ((fieldUnit p)⁻¹) at hb
  have hab : a*b = 1 := by
    apply IsFractionRing.injective S X.functionField
    change t (a*b) = t 1
    rw [map_mul,map_one,ha,hb,← map_mul,mul_inv_cancel₀ (fieldUnit_ne_zero p),map_one]
  rw [← ha]
  exact X.ord_algebraMap_eq_zero_of_isUnit (Units.mkOfMulEqOne a b hab).isUnit
theorem reverse_unit_product :
    (p : FractionRing BaseRing⟦X⟧)^12 * (fieldUnit p).val *
      Lib.PrimeChartCusps.frickeExpansion p (fieldUnit p) = 1 := by
  let w := (Lib.PrimeChartCusps.exists_fricke p).choose
  have hs := (Lib.PrimeChartCusps.exists_fricke p).choose_spec
  have hx : w (jBase p) = jTarget p := by
    change w (Lib.PrimeChartCusps.sourceParameter p)⁻¹ = (Lib.PrimeChartCusps.targetParameter p)⁻¹
    rw [map_inv₀,hs.1]
  have hy : w (jTarget p) = jBase p := by
    change w (Lib.PrimeChartCusps.targetParameter p)⁻¹ = (Lib.PrimeChartCusps.sourceParameter p)⁻¹
    rw [map_inv₀,hs.2.1]
  change (p : FractionRing BaseRing⟦X⟧)^12 * (functionField p).subtype (fieldUnit p) *
    (functionField p).subtype (w (fieldUnit p)) = 1
  simpa only [map_mul,map_pow,map_natCast,map_one] using congrArg (functionField p).subtype (fricke_fieldUnit p w hx hy)
theorem unit_integral_expansion : intSeriesEmbedding (discrRatio p) = (fieldUnit p).val := by
  change intSeriesEmbedding (_ / _) = _
  rw [map_div₀,intSeriesEmbedding_apply,intSeriesEmbedding_apply,PowerSeries.map_expand]
  rfl
private local instance : CharZero BaseRing⟦X⟧ := PowerSeries.constantCoeff.charZero
private local instance : CharZero (FractionRing BaseRing⟦X⟧) := IsFractionRing.charZero BaseRing⟦X⟧
/-- The reverse cusp expansion, with its rational normalization explicit. -/
theorem fricke_unit_expansion :
    Lib.PrimeChartCusps.frickeExpansion p (fieldUnit p) =
      ((((p : ℚ)^12)⁻¹ : ℚ) : FractionRing BaseRing⟦X⟧) / intSeriesEmbedding (discrRatio p) := by
  let F := FractionRing BaseRing⟦X⟧
  have hp : (p : F) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hu : (fieldUnit p).val ≠ 0 := fun h => fieldUnit_ne_zero p (Subtype.ext h)
  rw [unit_integral_expansion, Rat.cast_inv, Rat.cast_pow, Rat.cast_natCast, eq_div_iff hu]
  apply mul_left_cancel₀ (pow_ne_zero 12 hp)
  rw [mul_inv_cancel₀ (pow_ne_zero 12 hp), ← mul_assoc, mul_right_comm, mul_assoc]
  simpa only [mul_assoc] using reverse_unit_product p
section Model
variable {p : ℕ} [Fact p.Prime] (K : Type) [Field K] [CharZero K]
    {C : Over (Spec (.of ℚ))} (i : (Over.pullback Lib.PrimeChartGenericFiber.genericInclusion).obj (chart p) ⟶ C)
    [IsOpenImmersion i.left] [IsIntegral (pullback C.hom (baseExtension K))]
/-- On any model, the discriminant ratio is invertible at points where the source j-invariant is finite. -/
theorem model_unit_order_zero [IsLocallyNoetherian (pullback C.hom (baseExtension K))]
    (x : ↥(pullback C.hom (baseExtension K) : Scheme)) [ValuationRing ((pullback C.hom (baseExtension K)).presheaf.stalk x)]
    (q : ℚ →+* (pullback C.hom (baseExtension K)).presheaf.stalk x)
    (h : (chartFunctionOnModel K i (Lib.PrimeChartCusps.sourceParameter p))⁻¹ ∈
      (algebraMap ((pullback C.hom (baseExtension K)).presheaf.stalk x)
        (pullback C.hom (baseExtension K)).functionField).range) :
    (pullback C.hom (baseExtension K)).ord (chartFunctionOnModel K i (fieldUnit p)) x = 0 := by
  apply ord_unit_eq_zero_at_finite_j p x _ q
  change chartFunctionOnModel K i (Lib.PrimeChartCusps.sourceParameter p)⁻¹ ∈ _
  rwa [map_inv₀]
end Model
end
end Submission.Lib.PrimeLevelModularUnit
