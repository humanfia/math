import Submission.Lib.CuspidalRootObstruction
namespace Submission.Lib.CuspidalDivisorCriterion
open AlgebraicGeometry CategoryTheory Limits PowerSeries
open Submission.Lib.CuspidalRootObstruction Submission.Lib.ModularCuspChart
open Submission.Lib.PrimeChartGenericFiber Submission.Lib.PrimeChartNormalization
open scoped TensorProduct PowerSeries Submission.Lib.PrimeChartNormalization
noncomputable section
private abbrev iF (R : Type*) [CommRing R] := algebraMap R⟦X⟧ (FractionRing R⟦X⟧)
private abbrev constants (K : Type*) [Field K] [CharZero K] : BaseRing →+* K :=
  (algebraMap ℚ K).comp (algebraMap BaseRing ℚ)
/-- Extension of the coefficients of a rational chart expansion. -/
def mapBaseFraction (K : Type*) [Field K] [CharZero K] :
    FractionRing BaseRing⟦X⟧ →+* FractionRing K⟦X⟧ :=
  IsFractionRing.lift (A := BaseRing⟦X⟧) (K := FractionRing BaseRing⟦X⟧)
    (g := (iF K).comp (PowerSeries.map (constants K))) (by
      intro a b h
      apply PowerSeries.map_injective (constants K) (fun x y e =>
        IsFractionRing.injective BaseRing ℚ ((algebraMap ℚ K).injective e))
      exact IsFractionRing.injective K⟦X⟧ (FractionRing K⟦X⟧) h)
theorem mapBaseFraction_apply (K : Type*) [Field K] [CharZero K] (s : BaseRing⟦X⟧) :
    mapBaseFraction K (iF BaseRing s) = iF K (PowerSeries.map (constants K) s) :=
  IsFractionRing.lift_algebraMap (g := (iF K).comp (PowerSeries.map (constants K))) _ _
theorem mapBaseFraction_int (K : Type*) [Field K] [CharZero K] (v : FractionRing ℤ⟦X⟧) :
    mapBaseFraction K (intSeriesEmbedding v) = mapIntFraction K v := by
  have h (s : ℤ⟦X⟧) : mapBaseFraction K (intSeriesEmbedding (iF ℤ s)) =
      mapIntFraction K (iF ℤ s) := by
    rw [intSeriesEmbedding_apply, mapBaseFraction_apply, intFraction_apply]
    congr 1
    ext n
    simp [coeff_map]
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective ℤ⟦X⟧ v
  rw [map_div₀, map_div₀, map_div₀, h, h]
variable {p : ℕ} (K : Type) [Field K] [CharZero K]
private abbrev toGeometry : chartAlgebra p →+* geometricChartRing p K :=
  Algebra.TensorProduct.includeRight.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom
private theorem expand_toGeometry (x : chartAlgebra p) :
    geometricExpansion p K (toGeometry K x) = PowerSeries.map (constants K) x.val := by
  change geometricExpansion p K (1 ⊗ₜ[ℚ] (1 ⊗ₜ[BaseRing] x)) = _
  simp [geometricExpansion, extendCoefficients, PowerSeries.mapAlgHom_apply, PowerSeries.map_comp]
variable {Y : Over (Spec (.of ℚ))} (i : (Over.pullback genericInclusion).obj (chart p) ⟶ Y)
    [IsOpenImmersion i.left] [IsIntegral (pullback Y.hom (baseExtension K))]
private local instance geomDomain : IsDomain (geometricChartRing p K) :=
  Function.Injective.isDomain (geometricExpansion p K).toRingHom (geometricExpansion_injective p K)
private local instance geomAlg :
    Algebra (geometricChartRing p K) (Spec (.of (geometricChartRing p K))).functionField :=
  instAlgebraCarrierFunctionFieldSpec (.of (geometricChartRing p K))
private local instance geomFrac :
    IsFractionRing (geometricChartRing p K) (Spec (.of (geometricChartRing p K))).functionField :=
  functionField_isFractionRing_of_affine (.of (geometricChartRing p K))
private local instance geomOpen : IsOpenImmersion (geometricInclusion K i) := by
  have : IsOpenImmersion ((Over.pullback (baseExtension K)).map i).left :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion)
      (Submission.Lib.GroupHomExtension.base_change_square (baseExtension K) i).flip inferInstance
  have : IsIso (geometricChartIso p K).inv.left :=
    inferInstanceAs (IsIso ((Over.forget _).map (geometricChartIso p K).inv))
  dsimp only [geometricInclusion, Over.comp_left]
  infer_instance
private abbrev affineField (p : ℕ) (K : Type) [Field K] [CharZero K] :=
  (Spec (.of (geometricChartRing p K))).functionField
private abbrev chartToGeom : chartAlgebra p →+* affineField p K :=
  (@algebraMap (geometricChartRing p K) (affineField p K) inferInstance inferInstance inferInstance).comp (toGeometry (p := p) K)
private theorem chartToGeom_spec (x : chartAlgebra p) :
    geometricFractionExpansion p K (affineField p K) (chartToGeom K x) =
      mapBaseFraction K (iF BaseRing x.val) := by
  rw [mapBaseFraction_apply, ← expand_toGeometry]
  exact geometricFractionExpansion_apply p K (affineField p K) (toGeometry K x)
private def chartFunctionToAffine [Fact p.Prime] : functionField p →+* affineField p K := by
  letI := chart_isFractionRing p
  apply IsFractionRing.lift (A := chartAlgebra p) (K := functionField p) (L := affineField p K)
    (g := chartToGeom K)
  intro a b hab
  have h := congrArg (geometricFractionExpansion p K (affineField p K)) hab
  rw [chartToGeom_spec, chartToGeom_spec] at h
  exact Subtype.ext (IsFractionRing.injective _ _ ((mapBaseFraction K).injective h))
private theorem chartFunctionToAffine_apply [Fact p.Prime] (x : chartAlgebra p) :
    chartFunctionToAffine K (algebraMap (chartAlgebra p) (functionField p) x) = chartToGeom K x := by
  let := chart_isFractionRing p
  unfold chartFunctionToAffine
  apply IsFractionRing.lift_algebraMap
/-- Extend a rational function in the original chart field to any geometric
model containing the chart as an open subscheme. -/
def chartFunctionOnModel [Fact p.Prime] :
    functionField p →+* (pullback Y.hom (baseExtension K)).functionField :=
  (restrictFunctionField (geometricInclusion K i)).symm.toRingHom.comp (chartFunctionToAffine K)
/-- This transport of functions agrees with coefficient extension on q-expansions. -/
theorem chartFunctionOnModel_expansion [Fact p.Prime] (f : functionField p) :
    modelExpansion K i (chartFunctionOnModel K i f) = mapBaseFraction K f.val := by
  let := chart_isFractionRing p
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective (chartAlgebra p) f
  have h (x : chartAlgebra p) :
      modelExpansion K i (chartFunctionOnModel K i (algebraMap _ (functionField p) x)) =
      mapBaseFraction K (iF BaseRing x.val) := by
    let e := restrictFunctionField (geometricInclusion K i)
    change geometricFractionExpansion p K (affineField p K)
      (e (e.symm (chartFunctionToAffine K (algebraMap _ _ x)))) = _
    rw [RingEquiv.apply_symm_apply, chartFunctionToAffine_apply, chartToGeom_spec]
  rw [map_div₀, map_div₀, h, h]
  exact (map_div₀ (mapBaseFraction K) _ _).symm
end
end Submission.Lib.CuspidalDivisorCriterion
