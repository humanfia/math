import Submission.Obl.Mazur__normalized_finite_j_open_smooth.ChartField
import Submission.Obl.Mazur__normalized_finite_j_open_smooth.ModularField
namespace Submission.Obl.Mazur__normalized_finite_j_open_smooth
open Polynomial
open scoped nonZeroDivisors
open Submission.Lib.ModularCuspChart Submission.Lib.PrimeChartNormalization Submission.Lib.PrimeChartCusps
open Submission.Obl.Mazur__prime_chart_smooth_at_cusps
noncomputable section
variable (p : ℕ)
/-- Injectivity on the integral finite-j line follows from transcendence over the rationals. -/
theorem jLineMap_injective : Function.Injective (jLineMap p) := by
  have : CharZero (PowerSeries BaseRing) := PowerSeries.constantCoeff.charZero
  have : CharZero (FractionRing (PowerSeries BaseRing)) := IsFractionRing.charZero (PowerSeries BaseRing)
  let f := (aeval (R := ℚ) (sourceParameter p)⁻¹).toRingHom
  let c : BaseRing →+* ℚ := (@Rat.padicValuation 5 ⟨Nat.prime_five⟩).valuationSubring.toSubring.subtype
  have he : jLineMap p = f.comp (mapRingHom c) := by
    apply Polynomial.ringHom_ext
    · exact fun r ↦ RingHom.congr_fun (ratSubring_hom_ext ((jLineMap p).comp C) ((f.comp (mapRingHom c)).comp C)) r
    · change eval₂ _ _ X = aeval _ (X.map c)
      rw [eval₂_X, Polynomial.map_X, aeval_X]
  rw [he]
  exact (transcendental_iff_injective.mp (source_j_transcendental p)).comp (Polynomial.map_injective c Subtype.val_injective)
abbrev jFractionField := FractionRing BaseRing[X]
scoped instance jFractionAlgebra : Algebra jFractionField (functionField p) :=
  (IsFractionRing.lift (K := jFractionField) (jLineMap_injective p)).toAlgebra
scoped instance jFractionTower : IsScalarTower BaseRing[X] jFractionField (functionField p) :=
  .of_algebraMap_eq fun x ↦ (IsFractionRing.lift_algebraMap (jLineMap_injective p) x).symm
/-- The reciprocal-line fraction field factors through the j-line fraction field.
Adapted from the same-tree comparison of o024/x0044, FiniteJNormal.lean at ce6ac3a. -/
theorem finite_over_jFractionField [Fact p.Prime] (K : Type*) [Field K] [Algebra BaseRing[X] K]
    [IsFractionRing BaseRing[X] K] [Algebra K (functionField p)]
    [IsScalarTower BaseRing[X] K (functionField p)] : FiniteDimensional K (functionField p) := by
  let D := reciprocalLine
  let T := FractionRing D
  let L := functionField p
  let : Algebra BaseRing K := ((algebraMap BaseRing[X] K).comp (algebraMap BaseRing BaseRing[X])).toAlgebra
  let e := reciprocalLineEquiv
  let g : D →ₐ[BaseRing] K := (aeval ((algebraMap BaseRing[X] K X)⁻¹)).comp e.symm.toAlgHom
  have hc : (algebraMap K L).comp g.toRingHom = algebraMap D L := by
    have h : ((algebraMap K L).comp g.toRingHom).comp e.toRingHom = (algebraMap D L).comp e.toRingHom := by
      apply Polynomial.ringHom_ext
      · exact fun x ↦ RingHom.congr_fun (ratSubring_hom_ext
          ((((algebraMap K L).comp g.toRingHom).comp e.toRingHom).comp C)
          (((algebraMap D L).comp e.toRingHom).comp C)) x
      · change algebraMap K L (aeval _ (e.symm (e X))) = algebraMap D L (e X)
        rw [e.symm_apply_apply, aeval_X, map_inv₀, ← IsScalarTower.algebraMap_apply]
        change (eval₂ _ _ X)⁻¹ = _
        rw [eval₂_X, inv_inv, show e X = _ from algEquivOfTranscendental_apply_X invJ invJ_transcendental]
        rfl
    exact RingHom.ext (e.surjective.forall.mpr (RingHom.congr_fun h))
  have hD : Function.Injective (algebraMap D L) := by
    rw [IsScalarTower.algebraMap_eq D T L]
    exact (algebraMap T L).injective.comp (IsFractionRing.injective D T)
  have hg : Function.Injective g := by
    apply Function.Injective.of_comp (f := algebraMap K L)
    change Function.Injective ((algebraMap K L).comp g.toRingHom)
    rwa [hc]
  let ψ : T →+* K := IsFractionRing.lift hg
  let : Algebra T K := ψ.toAlgebra
  have : IsScalarTower T K L := by
    apply IsScalarTower.of_algebraMap_eq'
    apply IsLocalization.ringHom_ext D⁰
    apply RingHom.ext
    intro x
    change algebraMap T L (algebraMap D T x) = algebraMap K L (ψ (algebraMap D T x))
    rw [← IsScalarTower.algebraMap_apply, IsFractionRing.lift_algebraMap]
    exact (RingHom.congr_fun hc x).symm
  have := functionField_finite p
  exact Module.Finite.of_restrictScalars_finite T K L
/-- The j-line normalization is finite as a module over the polynomial ring. -/
theorem jIntegralAlgebra_finite [Fact p.Prime] : Module.Finite BaseRing[X] (jIntegralAlgebra p) := by
  have := baseRing_noetherian
  have := baseRing_isDiscreteValuationRing
  have := finite_over_jFractionField p jFractionField
  exact IsIntegralClosure.finite BaseRing[X] jFractionField (functionField p) (jIntegralAlgebra p)
end
end Submission.Obl.Mazur__normalized_finite_j_open_smooth
