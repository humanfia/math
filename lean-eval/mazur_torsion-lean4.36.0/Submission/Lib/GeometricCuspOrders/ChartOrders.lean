import Submission.Lib.GeometricCuspOrders.DiskOrders
namespace Submission.Lib.GeometricCuspOrders
open AlgebraicGeometry CategoryTheory Limits PowerSeries
open Submission.Lib.ModularCuspChart Submission.Lib.PrimeChartGenericFiber
open Submission.Lib.PrimeChartNormalization Submission.Lib.PrimeChartCusps
open Submission.Lib.CuspidalRootObstruction Submission.Lib.CuspidalDivisorCriterion
open scoped TensorProduct PowerSeries Submission.Lib.PrimeChartNormalization
noncomputable section
private abbrev ι (R : Type*) [CommRing R] := algebraMap R⟦X⟧ (FractionRing R⟦X⟧)
/-- An expansion of the chart compatible with its function field and normalized
by a rational function with first coefficient one. -/
structure CuspBranch (p : ℕ) where
  series : chartAlgebra p →ₐ[BaseRing] BaseRing⟦X⟧
  fraction : functionField p →+* FractionRing BaseRing⟦X⟧
  on_chart (x : chartAlgebra p) : ι BaseRing (series x) = fraction (chartToFunction p x)
  uniformizer : functionField p
  uniformizer_expansion : fraction uniformizer = ι BaseRing invJ
def infinityBranch (p : ℕ) : CuspBranch p where
  series := (chartAlgebra p).val
  fraction := (functionField p).subtype
  on_chart _ := rfl
  uniformizer := sourceParameter p
  uniformizer_expansion := rfl
def frickeBranch (p : ℕ) [NeZero p] : CuspBranch p where
  series := zeroCuspSeries p
  fraction := frickeExpansion p
  on_chart := (exists_fricke_series p).choose_spec
  uniformizer := targetParameter p
  uniformizer_expansion := fricke_target p
variable {p : ℕ} (b : CuspBranch p) (K : Type) [Field K] [CharZero K]
def CuspBranch.geometricSeries : geometricChartRing p K →ₐ[K] K⟦X⟧ :=
  extendCoefficients (extendCoefficients b.series ℚ) K
private theorem branchSeries_injective : Function.Injective (b.geometricSeries K) := by
  apply fieldExtension_injective
  apply fractionExtension_injective
  intro x y h
  have h' := congrArg (ι BaseRing) h
  rw [b.on_chart, b.on_chart] at h'
  exact Subtype.ext (IsFractionRing.injective _ _ (congrArg Subtype.val (b.fraction.injective h')))
private local instance geomDomain : IsDomain (geometricChartRing p K) :=
  Function.Injective.isDomain (geometricExpansion p K).toRingHom (geometricExpansion_injective p K)
private abbrev AF (p : ℕ) (K : Type) [Field K] [CharZero K] :=
  (Spec (.of (geometricChartRing p K))).functionField
private local instance geomAlg : Algebra (geometricChartRing p K) (AF p K) :=
  instAlgebraCarrierFunctionFieldSpec (.of (geometricChartRing p K))
private local instance geomFrac : IsFractionRing (geometricChartRing p K) (AF p K) :=
  functionField_isFractionRing_of_affine (.of (geometricChartRing p K))
private def branchAffineField : AF p K →+* FractionRing K⟦X⟧ := by
  apply IsFractionRing.lift (A := geometricChartRing p K) (K := AF p K) (L := FractionRing K⟦X⟧)
    (g := (ι K).comp (b.geometricSeries K).toRingHom)
  intro x y h
  apply branchSeries_injective b K
  exact IsFractionRing.injective K⟦X⟧ (FractionRing K⟦X⟧) h
private theorem branchAffineField_apply (a : geometricChartRing p K) :
    branchAffineField b K ((@algebraMap (geometricChartRing p K) (AF p K)
      inferInstance inferInstance inferInstance) a) = ι K (b.geometricSeries K a) := by
  unfold branchAffineField
  apply IsFractionRing.lift_algebraMap
variable {Y : Over (Spec (.of ℚ))} (i : (Over.pullback genericInclusion).obj (chart p) ⟶ Y)
    [IsOpenImmersion i.left] [IsIntegral (pullback Y.hom (baseExtension K))]
private local instance geomOpen : IsOpenImmersion (geometricInclusion K i) := by
  have : IsOpenImmersion ((Over.pullback (baseExtension K)).map i).left :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion)
      (Submission.Lib.GroupHomExtension.base_change_square (baseExtension K) i).flip inferInstance
  have : IsIso (geometricChartIso p K).inv.left :=
    inferInstanceAs (IsIso ((Over.forget _).map (geometricChartIso p K).inv))
  dsimp only [geometricInclusion, Over.comp_left]
  infer_instance
def CuspBranch.disk : Spec (.of K⟦X⟧) ⟶ pullback Y.hom (baseExtension K) :=
  Spec.map (CommRingCat.ofHom (b.geometricSeries K).toRingHom) ≫ geometricInclusion K i
def CuspBranch.expansion : (pullback Y.hom (baseExtension K)).functionField →+* FractionRing K⟦X⟧ :=
  (branchAffineField b K).comp (restrictFunctionField (geometricInclusion K i)).toRingHom
private theorem branch_disk_generic :
    Spec.map (CommRingCat.ofHom (b.expansion K i)) ≫
      (pullback Y.hom (baseExtension K)).fromSpecStalk (genericPoint _) =
    Spec.map (CommRingCat.ofHom (ι K)) ≫ b.disk K i := by
  apply affine_disk_generic (.of (geometricChartRing p K)) (b.geometricSeries K).toRingHom
    (branchAffineField b K) _ (geometricInclusion K i)
  exact branchAffineField_apply b K
private abbrev jA (p : ℕ) (K : Type) [Field K] [CharZero K]
    (a : chartAlgebra p) : geometricChartRing p K := 1 ⊗ₜ[ℚ] (1 ⊗ₜ[BaseRing] a)
private theorem transport_chart [Fact p.Prime] (a : chartAlgebra p) :
    restrictFunctionField (geometricInclusion K i) (chartFunctionOnModel K i (chartToFunction p a)) =
    (@algebraMap (geometricChartRing p K) (AF p K) inferInstance inferInstance inferInstance) (jA p K a) := by
  apply (geometricFractionExpansion p K (AF p K)).injective
  change modelExpansion K i (chartFunctionOnModel K i (chartToFunction p a)) = _
  rw [chartFunctionOnModel_expansion, geometricFractionExpansion_apply]
  change mapBaseFraction K (ι BaseRing a.val) = _
  rw [mapBaseFraction_apply]
  simp [jA, geometricExpansion, extendCoefficients, PowerSeries.mapAlgHom_apply, PowerSeries.map_comp]
/-- The expansion of an original chart rational function at either geometric
cusp is obtained by extending the coefficients of that same branch. -/
theorem CuspBranch.expansion_chartFunction [Fact p.Prime] (f : functionField p) :
    b.expansion K i (chartFunctionOnModel K i f) = mapBaseFraction K (b.fraction f) := by
  let := chart_isFractionRing p
  obtain ⟨x,y,_,rfl⟩ := IsFractionRing.div_surjective (chartAlgebra p) f
  have h (a : chartAlgebra p) :
      b.expansion K i (chartFunctionOnModel K i (algebraMap _ (functionField p) a)) =
      mapBaseFraction K (b.fraction (algebraMap _ (functionField p) a)) := by
    change branchAffineField b K (restrictFunctionField (geometricInclusion K i)
      (chartFunctionOnModel K i (chartToFunction p a))) = mapBaseFraction K (b.fraction (chartToFunction p a))
    rw [transport_chart, branchAffineField_apply, ← b.on_chart, mapBaseFraction_apply]
    simp [jA, CuspBranch.geometricSeries, extendCoefficients, PowerSeries.mapAlgHom_apply, PowerSeries.map_comp]
  rw [map_div₀, map_div₀, map_div₀, map_div₀, h, h]
theorem CuspBranch.order_uniformizer [Fact p.Prime] :
    diskOrd (b.expansion K i (chartFunctionOnModel K i b.uniformizer)) = 1 := by
  rw [b.expansion_chartFunction, b.uniformizer_expansion, mapBaseFraction_apply, diskOrd_series]
  suffices h : (PowerSeries.map ((algebraMap ℚ K).comp (algebraMap BaseRing ℚ)) invJ).order = 1 by
    simp [h]
  rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, PowerSeries.order_eq_nat]
  refine ⟨?_, ?_⟩
  · simp [coeff_map, Lib.CuspDiskDescent.invJ_initial.2]
  · intro m hm
    have e : m = 0 := by omega
    rw [e, coeff_map, coeff_zero_eq_constantCoeff_apply, Lib.CuspDiskDescent.invJ_initial.1, map_zero]
/-- The normalized order of a rational function at the center of either cusp
disk is its q-order in that branch. -/
theorem CuspBranch.ord_at_center [Fact p.Prime] [SmoothOfRelativeDimension 1 Y.hom]
    [PerfectField K] [IsLocallyNoetherian (pullback Y.hom (baseExtension K))]
    (f : (pullback Y.hom (baseExtension K)).functionField) :
    (pullback Y.hom (baseExtension K)).ord f
      (b.disk K i (IsLocalRing.closedPoint K⟦X⟧)) = diskOrd (b.expansion K i f) := by
  let s := pullback.snd Y.hom (baseExtension K)
  have : SmoothOfRelativeDimension 1 s := inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.snd _ _))
  have : ValuationRing ((pullback Y.hom (baseExtension K)).presheaf.stalk
      (b.disk K i (IsLocalRing.closedPoint K⟦X⟧))) :=
    Lib.SmoothCurveExtension.valuationRing_stalk_of_smooth_curve s _
  exact ord_at_disk_center (b.disk K i) (b.expansion K i) (branch_disk_generic b K i)
    _ (b.order_uniformizer K i) f
end
end Submission.Lib.GeometricCuspOrders
