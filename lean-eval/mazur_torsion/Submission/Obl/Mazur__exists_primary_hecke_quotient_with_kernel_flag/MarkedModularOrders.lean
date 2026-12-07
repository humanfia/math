import Submission.Obl.Mazur__normalized_finite_j_open_smooth.ChartFiniteness
import Submission.Lib.NormalLineModel.NormalizationSmooth
import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.SmoothSpread
namespace Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.MarkedModularOrders
open Polynomial
open Submission.Lib.ModularCuspChart Submission.Lib.PrimeChartCusps Submission.Lib.PrimeChartNormalization
open Submission.Obl.Mazur__prime_chart_smooth_at_cusps
open scoped Polynomial nonZeroDivisors TensorProduct
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {p : ℕ} [Fact p.Prime]
/-- Any intermediate coefficient field containing the reciprocal parameter
has finite index in the prime-level modular function field. -/
theorem finite_over_parameter {K : Type*} [Field K] [CharZero K] (i : K →+* functionField p)
    (x : K) (hx : i x = sourceParameter p) :
    letI := i.toAlgebra
    FiniteDimensional K (functionField p) := by
  let := i.toAlgebra
  let F := functionField p
  let D := reciprocalLine
  let T := FractionRing D
  let e := reciprocalLineEquiv
  let c := (Rat.castHom K).comp (algebraMap BaseRing ℚ)
  let g : D →+* K := (eval₂RingHom c x).comp e.symm.toRingHom
  have h : i.comp g = algebraMap D F := by
    suffices H : (i.comp g).comp e.toRingHom = (algebraMap D F).comp e.toRingHom from
      RingHom.ext (e.surjective.forall.mpr (RingHom.congr_fun H))
    apply Polynomial.ringHom_ext
    · exact RingHom.congr_fun (ratSubring_hom_ext (((i.comp g).comp e.toRingHom).comp C)
        (((algebraMap D F).comp e.toRingHom).comp C))
    · change i (eval₂ c x (e.symm (e X))) = algebraMap D F (e X)
      rw [e.symm_apply_apply, eval₂_X, hx, show e X = _ from algEquivOfTranscendental_apply_X invJ invJ_transcendental]
      rfl
  have hg : Function.Injective g := by
    apply Function.Injective.of_comp (f := i)
    change Function.Injective (i.comp g)
    rw [h, IsScalarTower.algebraMap_eq D T F]
    exact (algebraMap T F).injective.comp (IsFractionRing.injective D T)
  let j := IsFractionRing.lift (K := T) hg
  let := j.toAlgebra
  have : IsScalarTower T K F := by
    apply IsScalarTower.of_algebraMap_eq'
    apply IsLocalization.ringHom_ext D⁰
    exact RingHom.ext fun a ↦ by
      change algebraMap T F (algebraMap D T a) = i (j (algebraMap D T a))
      rw [← IsScalarTower.algebraMap_apply, IsFractionRing.lift_algebraMap]
      exact (RingHom.congr_fun h a).symm
  have := functionField_finite p
  exact Module.Finite.of_restrictScalars_finite T K F
abbrev lineMap {F : Type*} [Field F] (x : F) : ℤ[X] →+* F := eval₂RingHom (Int.castRingHom F) x
/-- Integral affine coordinate algebra of the normalization over the chosen
coordinate on the projective line. -/
abbrev order {F : Type*} [Field F] (x : F) :=
  letI := (lineMap x).toAlgebra
  integralClosure ℤ[X] F
abbrev polynomialMap {F : Type*} [Field F] (x : F) : ℤ[X] →+* order x :=
  letI := (lineMap x).toAlgebra
  algebraMap ℤ[X] (order x)
private theorem finite_order (t : functionField p) (ht : Transcendental ℤ t)
    (rec : t = sourceParameter p ∨ t⁻¹ = sourceParameter p) : (polynomialMap t).Finite := by
  let F := functionField p
  let K := FractionRing ℤ[X]
  let m := lineMap t
  have hm : Function.Injective m := transcendental_iff_injective.mp ht
  let i := IsFractionRing.lift (K := K) hm
  let X' := algebraMap ℤ[X] K X
  have hX : i X' = t := (IsFractionRing.lift_algebraMap hm X).trans (eval₂_X ..)
  obtain ⟨x,hx⟩ : ∃ x : K, i x = sourceParameter p := by
    rcases rec with e|e
    · exact ⟨X',hX.trans e⟩
    · exact ⟨X'⁻¹,(map_inv₀ i X').trans ((congrArg Inv.inv hX).trans e)⟩
  let := m.toAlgebra
  let := i.toAlgebra
  have : IsScalarTower ℤ[X] K F := IsScalarTower.of_algebraMap_eq fun a ↦ (IsFractionRing.lift_algebraMap hm a).symm
  have := finite_over_parameter i x hx
  exact RingHom.finite_algebraMap.mpr (IsIntegralClosure.finite ℤ[X] K F (order t))
theorem finite_orders :
    (polynomialMap (sourceParameter p)).Finite ∧ (polynomialMap (sourceParameter p)⁻¹).Finite := by
  let : CharZero (PowerSeries BaseRing) := PowerSeries.constantCoeff.charZero
  let : CharZero (FractionRing (PowerSeries BaseRing)) := IsFractionRing.charZero (PowerSeries BaseRing)
  have hj := Mazur__normalized_finite_j_open_smooth.source_j_transcendental p
  have ht : Transcendental ℚ (sourceParameter p) := fun h ↦ hj h.inv
  exact ⟨finite_order _ (ht.restrictScalars (by exact Int.cast_injective (α := ℚ))) (Or.inl rfl),
    finite_order _ (hj.restrictScalars (by exact Int.cast_injective (α := ℚ))) (Or.inr (inv_inv _))⟩
attribute [local instance 2000] Algebra.toModule Ring.toIntAlgebra
private theorem smooth_order {F : Type} [Field F] [CharZero F] (t : F)
    (hf : (polynomialMap t).Finite) :
    ∃ d : ℤ, d ≠ 0 ∧ ∀ (S : Type) [CommRing S], IsUnit (d : S) →
      Algebra.Smooth S (S ⊗[ℤ] order t) := by
  let := (lineMap t).toAlgebra
  let A := order t
  have : Module.Finite ℤ[X] A := RingHom.finite_algebraMap.mp hf
  have : Algebra.FiniteType ℤ A := Algebra.FiniteType.trans (S := ℤ[X]) inferInstance inferInstance
  have : Algebra.FinitePresentation ℤ A := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : IsIntegrallyClosedIn A F := IsIntegrallyClosedIn.of_isIntegralClosure ℤ[X]
  have : IsIntegrallyClosed A := IsIntegrallyClosed.of_isIntegrallyClosedIn A F
  have := Lib.NormalLineModel.normal_finite_line_generic_smooth ℤ A ℚ
  obtain ⟨d,hd,hs⟩ := SmoothSpread.smooth_baseChange (R := ℤ) A ℚ
  exact ⟨d,hd,fun S _ h ↦ hs S h⟩
/-- A common finite exceptional set for the two affine charts of the
normalization; it works over every coefficient ring inverting its product. -/
theorem smooth_orders :
    ∃ d : ℤ, d ≠ 0 ∧ ∀ (S : Type) [CommRing S], IsUnit (d : S) →
      Algebra.Smooth S (S ⊗[ℤ] order (sourceParameter p)) ∧
        Algebra.Smooth S (S ⊗[ℤ] order (sourceParameter p)⁻¹) := by
  let : CharZero (PowerSeries BaseRing) := PowerSeries.constantCoeff.charZero
  let : CharZero (FractionRing (PowerSeries BaseRing)) := IsFractionRing.charZero (PowerSeries BaseRing)
  obtain ⟨f,g⟩ := finite_orders (p := p)
  obtain ⟨a,ha,hs⟩ := smooth_order _ f
  obtain ⟨b,hb,ht⟩ := smooth_order _ g
  refine ⟨a*b,mul_ne_zero ha hb,fun S _ hu ↦ ?_⟩
  rw [Int.cast_mul, IsUnit.mul_iff] at hu
  exact ⟨hs S hu.1,ht S hu.2⟩
end
end Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.MarkedModularOrders
