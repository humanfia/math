import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodalCurve.FlatIntegralLine
import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ArithmeticMark
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.FinitePencilCharts
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.PencilBaseChange
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodalCurve
open AlgebraicGeometry CategoryTheory Limits Polynomial
open Submission.Lib.ModularCuspChart Submission.Lib.PrimeChartCusps
open Submission.Lib.PrimeChartCompactification.ProjectiveLine Submission.Lib.FiniteProjectiveLineFiber
open Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag
open Submission.Obl.Mazur__normalized_finite_j_open_smooth
open Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.FrameSections
open MarkedProjectiveLine MarkedModularOrders
open scoped Polynomial
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
variable {p : ℕ} [Fact p.Prime]
private theorem order_flat {t : functionField p} (ht : Transcendental ℤ t)
    (hs : t = sourceParameter p ∨ t⁻¹ = sourceParameter p) (hf : (polynomialMap t).Finite) :
    (polynomialMap t).Flat := by
  let F := functionField p
  let K := FractionRing ℤ[X]
  let m := lineMap t
  have hm : Function.Injective m := transcendental_iff_injective.mp ht
  let i := IsFractionRing.lift (K := K) hm
  let X' := algebraMap ℤ[X] K X
  have hX : i X' = t := (IsFractionRing.lift_algebraMap hm X).trans (eval₂_X ..)
  obtain ⟨x, hx⟩ : ∃ x : K, i x = sourceParameter p := by
    rcases hs with e | e
    · exact ⟨X', hX.trans e⟩
    · exact ⟨X'⁻¹, (map_inv₀ i X').trans ((congrArg Inv.inv hX).trans e)⟩
  let := m.toAlgebra
  let := i.toAlgebra
  have : IsScalarTower ℤ[X] K F :=
    IsScalarTower.of_algebraMap_eq fun a ↦ (IsFractionRing.lift_algebraMap hm a).symm
  have := finite_over_parameter i x hx
  have : Module.Finite ℤ[X] (order t) := RingHom.finite_algebraMap.mp hf
  have : FaithfulSMul ℤ[X] (order t) := (faithfulSMul_iff_algebraMap_injective ..).mpr
    fun a b hab ↦ hm (congrArg Subtype.val hab)
  exact RingHom.flat_algebraMap_iff.mpr (flat_normalization_int_line K F (order t))
/-- Both orders are locally free on the integral polynomial line. -/
theorem modular_orders_flat (p : ℕ) [Fact p.Prime] :
    (polynomialMap (sourceParameter p)).Flat ∧ (polynomialMap (sourceParameter p)⁻¹).Flat := by
  let : CharZero (PowerSeries BaseRing) := PowerSeries.constantCoeff.charZero
  let : CharZero (FractionRing (PowerSeries BaseRing)) := IsFractionRing.charZero (PowerSeries BaseRing)
  have hj := source_j_transcendental p
  have ht : Transcendental ℚ (sourceParameter p) := fun h ↦ hj h.inv
  exact ⟨order_flat (ht.restrictScalars (by exact Int.cast_injective (α := ℚ))) (Or.inl rfl) finite_orders.1,
    order_flat (hj.restrictScalars (by exact Int.cast_injective (α := ℚ))) (Or.inr (inv_inv _)) finite_orders.2⟩
private theorem flat_chart {K : Type} [Field K] {Y : Scheme} (f : Spec (.of K) ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f] (U : Y.Opens) (hU : IsAffineOpen U) (h : ⊤ ≤ f ⁻¹ᵁ U)
    (x : K) (e : Γ(Y,U) ≃+* ℤ[X])
    (he : evaluateSections f U h = (lineMap x).comp e.toRingHom) (hf : (polynomialMap x).Flat) :
    (f.fromNormalization.app U).hom.Flat := by
  let := (lineMap x).toAlgebra
  let v := normalizationSectionEquiv f U hU h e he
  have factor : (f.fromNormalization.app U).hom =
      v.symm.toRingHom.comp ((polynomialMap x).comp e.toRingHom) := by
    ext a
    exact v.eq_symm_apply.mpr (normalizationSectionEquiv_scalar f U hU h e he a)
  rw [factor]
  exact ((RingHom.Flat.of_bijective e.bijective).comp hf).comp (RingHom.Flat.of_bijective v.symm.bijective)
set_option backward.isDefEq.respectTransparency false in
/-- The actual marked projection of the complete modular curve is flat. -/
theorem modular_projection_flat (p : ℕ) [Fact p.Prime] : Flat (projection p) := by
  let m := markedLinePoint (sourceParameter p)
  have := proper_structureMap ℤ
  have : QuasiCompact (m ≫ structureMap ℤ) := by
    rw [markedLinePoint_base]
    infer_instance
  have : QuasiCompact m := QuasiCompact.of_comp m (structureMap ℤ)
  have : QuasiSeparated (m ≫ structureMap ℤ) := by
    rw [markedLinePoint_base]
    infer_instance
  have : QuasiSeparated m := QuasiSeparated.of_comp m (structureMap ℤ)
  have := finite_projection p
  let U (i : Fin 2) := coordOpen ℤ i
  have hcov : ⨆ i, U i = ⊤ := by
    apply top_unique
    intro y _
    rcases Submission.Obl.Mazur__prime_level_chart_compactification.mem_coordinate_open ℤ y with h | h
    · exact TopologicalSpace.Opens.mem_iSup.mpr ⟨0,h⟩
    · exact TopologicalSpace.Opens.mem_iSup.mpr ⟨1,h⟩
  have : IsZariskiLocalAtTarget @Flat.{0} := HasRingHomProperty.instIsZariskiLocalAtTarget @Flat
    (Q := RingHom.Flat)
  apply IsZariskiLocalAtTarget.of_iSup_eq_top (P := @Flat) U hcov
  intro i
  have : IsAffine (U i).toScheme := coordAffine ℤ i
  have : IsAffine ((projection p) ⁻¹ᵁ U i).toScheme := (coordAffine ℤ i).preimage (projection p)
  rw [HasRingHomProperty.iff_of_isAffine (P := @Flat), morphismRestrict_appTop, CommRingCat.hom_comp,
    RingHom.Flat.respectsIso.cancel_right_isIso]
  change ((projection p).app ((U i).ι ''ᵁ ⊤)).hom.Flat
  rw [Scheme.Opens.ι_image_top]
  fin_cases i
  · exact flat_chart m _ (coordAffine ℤ 0) _ (sourceParameter p)⁻¹
      (coordSectionsEquiv ℤ (finiteLineEquiv ℤ)) (finite_evaluation (parameter_ne_zero p)) (modular_orders_flat p).2
  · exact flat_chart m _ (coordAffine ℤ 1) _ (sourceParameter p)
      (coordSectionsEquiv ℤ (affineEquiv ℤ)) (reciprocal_evaluation (sourceParameter p)) (modular_orders_flat p).1
/-- The two projective charts remain a finite locally free pencil after any
change of coefficients on the integral modular curve. -/
def modular_pencil (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] :
    PencilCover (ArithmeticCurve.fiber p R).hom := by
  have := finite_projection p
  have := modular_projection_flat p
  let P := coverOfFiniteFlat (projection p)
  exact P.baseChange (IsPullback.of_hasPullback (structureHom p) (baseMap ℤ R))
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodalCurve
