import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.IntegralModularDisk
import Submission.Lib.PrimeChartGenericFiber
namespace Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.GenericOrderComparison
open Polynomial
open Submission.Lib.ModularCuspChart Submission.Lib.PrimeChartCusps Submission.Lib.PrimeChartNormalization
open Submission.Lib.PrimeChartGenericFiber Submission.Obl.Mazur__prime_chart_smooth_at_cusps
open Submission.Lib.CuspidalRootObstruction
open MarkedModularOrders IntegralModularDisk
open scoped Polynomial nonZeroDivisors PowerSeries TensorProduct
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000
variable (p : ℕ) [NeZero p]
abbrev A := order (sourceParameter p)
private abbrev F := functionField p
private abbrev ambient := FractionRing (PowerSeries BaseRing)
theorem disk_to_field (a : A p) :
    algebraMap (PowerSeries BaseRing) ambient (seriesToBase (disk p a)) = a.val.val := by
  rw [← intSeriesEmbedding_apply, disk_spec, integerFraction_spec]
omit [NeZero p] in
private theorem integral_over_line (a : A p) :
    _root_.IsIntegral reciprocalLine a.val := by
  let t := sourceParameter p
  let := (lineMap t).toAlgebra
  let c := reciprocalLineEquiv.toRingHom.comp (mapRingHom (Int.castRingHom BaseRing))
  let := c.toAlgebra
  have : IsScalarTower ℤ[X] reciprocalLine (F p) := by
    apply IsScalarTower.of_algebraMap_eq'
    apply Polynomial.ringHom_ext' (Subsingleton.elim _ _)
    change eval₂ _ t X = algebraMap reciprocalLine (F p) (reciprocalLineEquiv (X.map _))
    rw [eval₂_X,map_X,show reciprocalLineEquiv X = _ from algEquivOfTranscendental_apply_X invJ invJ_transcendental]
    rfl
  exact a.property.tower_top
/-- On integral functions the comparison is coefficientwise scalar extension of the integer series. -/
def toChart : A p →+* chartAlgebra p :=
  (seriesToBase.comp (disk p)).codRestrict (chartAlgebra p) fun a ↦ by
    have := chart_isIntegralClosure p
    obtain ⟨b,hb⟩ := (IsIntegralClosure.isIntegral_iff (A := chartAlgebra p)).mp (integral_over_line p a)
    have h : seriesToBase (disk p a) = b.val := by
      apply IsFractionRing.injective (PowerSeries BaseRing) ambient
      exact (disk_to_field p a).trans (congrArg Subtype.val hb).symm
    change seriesToBase (disk p a) ∈ chartAlgebra p
    exact h ▸ b.property
theorem toChart_field (a : A p) : chartToFunction p (toChart p a) = a.val :=
  Subtype.ext (disk_to_field p a)
/-- Every function on the chart integral at five becomes an integer-order function
after multiplication by a nonzero integer. -/
theorem integer_multiple (b : chartAlgebra p) : ∃ n : ℤ, n ≠ 0 ∧ ∃ a : A p,
    toChart p a = (n : chartAlgebra p) * b := by
  let : CharZero (PowerSeries BaseRing) := PowerSeries.constantCoeff.charZero
  let : CharZero ambient := IsFractionRing.charZero (PowerSeries BaseRing)
  let t := sourceParameter p
  let := (lineMap t).toAlgebra
  let q := eval₂RingHom (Rat.castHom (F p)) t
  let := q.toAlgebra
  let e := reciprocalLineEquiv
  let u := (mapRingHom (algebraMap BaseRing ℚ)).comp e.symm.toRingHom
  have hq : algebraMap reciprocalLine (F p) = q.comp u := by
    suffices h : (algebraMap reciprocalLine (F p)).comp e.toRingHom = (q.comp u).comp e.toRingHom from
      RingHom.ext (e.surjective.forall.mpr (RingHom.congr_fun h))
    apply Polynomial.ringHom_ext'
    · exact ratSubring_hom_ext _ _
    · change algebraMap reciprocalLine (F p) (e X) = q ((e.symm (e X)).map _)
      rw [e.symm_apply_apply,map_X, show e X = _ from algEquivOfTranscendental_apply_X invJ invJ_transcendental]
      exact (eval₂_X ..).symm
  let : Algebra ℤ[X] ℚ[X] := Polynomial.algebra ℤ ℚ
  let := (inferInstance : Algebra ℤ[X] ℚ[X]).toModule
  let := q.toAlgebra.toModule
  let := (lineMap t).toAlgebra.toModule
  have : IsScalarTower ℤ[X] ℚ[X] (F p) := by
    apply IsScalarTower.of_algebraMap_eq'
    apply Polynomial.ringHom_ext' (Subsingleton.elim _ _)
    change eval₂ _ _ X = eval₂ _ _ (X.map _)
    rw [map_X,eval₂_X,eval₂_X]
  let x := chartToFunction p b
  have := chart_isIntegralClosure p
  have hx : _root_.IsIntegral reciprocalLine x :=
    (IsIntegralClosure.isIntegral_iff (A := chartAlgebra p)).mpr ⟨b,rfl⟩
  have hxq : _root_.IsIntegral ℚ[X] x := by
    obtain ⟨P,hP,hPx⟩ := hx
    refine ⟨P.map u,hP.map _,?_⟩
    change eval₂ q x (P.map u) = 0
    rw [eval₂_map,← hq]
    exact hPx
  let M := ℤ⁰.map (C : ℤ →+* ℤ[X])
  let : IsLocalization M ℚ[X] := Polynomial.isLocalization ℤ⁰ ℚ
  obtain ⟨m,hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization M x hxq
  obtain ⟨n,hn,hnm⟩ := m.property
  have he : m • x = (n : F p)*x := by
    rw [Submonoid.smul_def,Algebra.smul_def,← hnm]
    change eval₂ _ _ (C n) * x = _
    rw [eval₂_C,Int.coe_castRingHom]
  refine ⟨n,mem_nonZeroDivisors_iff_ne_zero.mp hn,⟨⟨_,hm⟩,?_⟩⟩
  apply IsIntegralClosure.algebraMap_injective (chartAlgebra p) reciprocalLine (F p)
  change chartToFunction p (toChart p _) = chartToFunction p (_ * b)
  rw [toChart_field,map_mul,map_intCast]
  exact he
attribute [local instance 2000] Algebra.toModule Ring.toIntAlgebra
private def intAlg {U V : Type*} [CommRing U] [CommRing V] [Algebra ℤ U] [Algebra ℤ V]
    (f : U →+* V) : U →ₐ[ℤ] V :=
  ⟨f,RingHom.congr_fun (Subsingleton.elim (f.comp (algebraMap ℤ U)) (algebraMap ℤ V))⟩
def diskAlg : @AlgHom ℤ (A p) ZSeries _ _ _ (Ring.toIntAlgebra _) (@MvPowerSeries.instAlgebra Unit ℤ ℤ _ _ (Algebra.id ℤ)) :=
  @intAlg _ _ _ _ (Ring.toIntAlgebra _) (@MvPowerSeries.instAlgebra Unit ℤ ℤ _ _ (Algebra.id ℤ)) (disk p)
abbrev integralTensor := ℚ ⊗[ℤ] A p
abbrev chartTensor := ℚ ⊗[BaseRing] chartAlgebra p
def comparison : integralTensor p →ₐ[ℚ] chartTensor p :=
  AlgHom.liftEquiv ℤ ℚ _ _ ((Algebra.TensorProduct.includeRight.toRingHom).comp (toChart p)).toIntAlgHom
theorem comparison_tmul (a : A p) (z : ℚ) : comparison p (z ⊗ₜ[ℤ] a) =
    z • (1 ⊗ₜ[BaseRing] toChart p a) := AlgHom.liftEquiv_tmul ..
/-- The rational comparison intertwines every coefficient of the two formal points. -/
theorem comparison_expansion :
    (extendCoefficients (chartAlgebra p).val ℚ).comp (comparison p) =
      extendCoefficients (diskAlg p) ℚ := by
  apply AlgHom.ext
  intro v
  induction v using TensorProduct.inductionOn with
  | add x y hx hy =>
    exact (((extendCoefficients (chartAlgebra p).val ℚ).comp (comparison p)).toRingHom.map_add x y).trans
      ((congrArg₂ (· + ·) hx hy).trans ((extendCoefficients (diskAlg p) ℚ).toRingHom.map_add x y).symm)
  | tmul z a =>
    change extendCoefficients _ ℚ (comparison p (z ⊗ₜ[ℤ] a)) = _
    rw [comparison_tmul, map_smul]
    simp only [extendCoefficients,AlgHom.liftEquiv_tmul,one_smul,AlgHom.comp_apply,
      PowerSeries.mapAlgHom_apply]
    congr 1
theorem comparison_bijective : Function.Bijective (comparison p) := by
  constructor
  · have hi := fractionExtension_injective (diskAlg p) (disk_injective p) ℚ
    have h := comparison_expansion p
    apply Function.Injective.of_comp (f := extendCoefficients (chartAlgebra p).val ℚ)
    change Function.Injective ((extendCoefficients (chartAlgebra p).val ℚ).comp (comparison p))
    rwa [h]
  · intro v
    induction v using TensorProduct.inductionOn with
    | add x y hx hy =>
      obtain ⟨a,rfl⟩ := hx
      obtain ⟨b,rfl⟩ := hy
      exact ⟨a+b,(comparison p).toRingHom.map_add a b⟩
    | tmul z b =>
      obtain ⟨n,hn,a,ha⟩ := integer_multiple p b
      let j : chartAlgebra p →ₐ[BaseRing] chartTensor p := Algebra.TensorProduct.includeRight
      refine ⟨(z / (n : ℚ)) ⊗ₜ[ℤ] a,?_⟩
      rw [comparison_tmul,ha]
      change _ • j ((n : chartAlgebra p) * b) = _
      rw [map_mul,map_intCast, ← map_intCast (algebraMap ℚ (chartTensor p)) n,
        ← Algebra.smul_def,smul_smul,div_mul_cancel₀ _ (Int.cast_ne_zero.mpr hn)]
      change z • ((1 : ℚ) ⊗ₜ[BaseRing] b) = _
      rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
/-- The canonical rational isomorphism of the two normal orders at the width-one cusp. -/
def equiv : integralTensor p ≃ₐ[ℚ] chartTensor p :=
  AlgEquiv.ofBijective (comparison p) (comparison_bijective p)
end
end Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.GenericOrderComparison
