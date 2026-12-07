-- Adapted from: here:o024
import Submission.Lib.ModularPolynomialChart
namespace Submission.Lib.PrimeChartNormalization
open Submission.Lib.ModularCuspChart Submission.Lib.ModularPolynomialChart
open Submission.Lib.PrimeModularPolynomial PowerSeries Polynomial
open scoped PowerSeries nonZeroDivisors
noncomputable section
set_option synthInstance.maxHeartbeats 45000
set_option maxHeartbeats 700000
private abbrev Series := PowerSeries BaseRing
private abbrev F := FractionRing Series
private abbrev K := FractionRing reciprocalLine
private abbrev ι := algebraMap Series F
/-- The parameter vanishes to first order at the cusp, and in particular is transcendental
over the constant ring. -/
theorem invJ_transcendental : Transcendental BaseRing invJ := by
  have hz : invJ ≠ 0 := fun h => PowerSeries.X_ne_zero (R := BaseRing) (by
    simpa [h] using invJ_mul_jq.symm)
  have hcc := congrArg PowerSeries.constantCoeff invJ_mul_jq
  have hunit : PowerSeries.constantCoeff (PowerSeries.map (Int.castRingHom BaseRing) jqInt) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_jqInt, map_one]
  have hc : PowerSeries.constantCoeff invJ = 0 := by
    simpa only [map_mul, hunit, mul_one, PowerSeries.constantCoeff_X] using hcc
  intro ha
  obtain ⟨a, ha, b, hab⟩ := ha.exists_ne_zero_dvd (mem_nonZeroDivisors_iff_ne_zero.mpr hz)
  apply ha
  simpa [hc] using congrArg PowerSeries.constantCoeff hab
/-- The reciprocal line is a polynomial ring. -/
def reciprocalLineEquiv : BaseRing[X] ≃ₐ[BaseRing] reciprocalLine :=
  Polynomial.algEquivOfTranscendental _ _ invJ_transcendental
theorem baseRing_isDiscreteValuationRing : IsDiscreteValuationRing BaseRing := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  obtain ⟨r, hr⟩ := Rat.surjective_padicValuation 5 (WithZero.exp (1 : ℤ))
  have : (Rat.padicValuation 5).IsNontrivial := ⟨r, by simp [hr], by
    rw [hr, ← WithZero.exp_zero, ne_eq, WithZero.exp_injective.eq_iff]
    decide⟩
  infer_instance
theorem baseRing_noetherian : IsNoetherianRing BaseRing := by
  have := baseRing_isDiscreteValuationRing
  infer_instance
private abbrev baseEmbedding : reciprocalLine →+* F := ι.comp reciprocalLine.val.toRingHom
private theorem baseEmbedding_injective : Function.Injective baseEmbedding :=
  (IsFractionRing.injective Series F).comp Subtype.val_injective
private abbrev fieldEmbedding : K →+* F := IsFractionRing.lift baseEmbedding_injective
local instance : Algebra K F := fieldEmbedding.toAlgebra
local instance : SMul reciprocalLine K := (inferInstance : Algebra reciprocalLine K).toSMul
local instance : SMul K F := (inferInstance : Algebra K F).toSMul
local instance : IsScalarTower reciprocalLine K F :=
  IsScalarTower.of_algebraMap_eq (R := reciprocalLine) (S := K) (A := F) fun a =>
    (IsFractionRing.lift_algebraMap (K := K) baseEmbedding_injective a).symm
private abbrev jPrime (p : ℕ) : F := (ι (PowerSeries.subst (PowerSeries.X ^ p) invJ))⁻¹
private theorem jPrime_integral (p : ℕ) [Fact p.Prime] : _root_.IsIntegral K (jPrime p) := by
  let t : reciprocalLine := ⟨invJ, Algebra.subset_adjoin (Set.mem_singleton _)⟩
  let j : K := (algebraMap reciprocalLine K t)⁻¹
  let e : Polynomial ℤ →+* K := Polynomial.eval₂RingHom (Int.castRingHom K) j
  refine ⟨(phi p).map e, (phi_monic_natDegree p).1.map _, ?_⟩
  have hj : algebraMap K F j = (ι invJ)⁻¹ := by
    rw [map_inv₀, ← IsScalarTower.algebraMap_apply]
    rfl
  have he : (algebraMap K F).comp e = Polynomial.eval₂RingHom (Int.castRingHom F) (ι invJ)⁻¹ := by
    apply Polynomial.ringHom_ext
    · intro n
      simp [e]
    · simp [e, hj]
  rw [eval₂_map, he]
  exact chart_modular_equation p
theorem line_le_chart (p : ℕ) : reciprocalLine ≤ chartAlgebra p :=
  fun a ha => line_mem p ⟨a, ha⟩
abbrev lineToChart (p : ℕ) := Subalgebra.inclusion (line_le_chart p)
scoped instance (p : ℕ) : Algebra reciprocalLine (chartAlgebra p) := (lineToChart p).toRingHom.toAlgebra
scoped instance (p : ℕ) : IsScalarTower BaseRing reciprocalLine (chartAlgebra p) :=
  IsScalarTower.of_algebraMap_eq (R := BaseRing) (S := reciprocalLine) (A := chartAlgebra p) fun _ => rfl
/-- The chart includes into its designated function field by the q-expansion. -/
def chartToFunction (n : ℕ) : chartAlgebra n →+* functionField n :=
  (ι.comp (chartAlgebra n).val.toRingHom).codRestrict (functionField n) fun a => a.property.2
scoped instance (n : ℕ) : Algebra (chartAlgebra n) (functionField n) := (chartToFunction n).toAlgebra
scoped instance (n : ℕ) : Algebra reciprocalLine (functionField n) :=
  ((chartToFunction n).comp (lineToChart n).toRingHom).toAlgebra
scoped instance (n : ℕ) : IsScalarTower reciprocalLine (chartAlgebra n) (functionField n) :=
  IsScalarTower.of_algebraMap_eq (R := reciprocalLine) (S := chartAlgebra n)
    (A := functionField n) fun _ => rfl
scoped instance (n : ℕ) : IsScalarTower reciprocalLine (functionField n) F :=
  IsScalarTower.of_algebraMap_eq (R := reciprocalLine) (S := functionField n) (A := F) fun _ => rfl
/-- Intersecting the algebra of integral series with the modular function field gives
the full integral closure of the reciprocal line: any integral element is already
in the integrally closed series ring. -/
theorem chart_isIntegralClosure (n : ℕ) :
    IsIntegralClosure (chartAlgebra n) reciprocalLine (functionField n) where
  algebraMap_injective := fun _ _ h => Subtype.ext (IsFractionRing.injective Series F
    (congrArg (fun z : functionField n => (z : F)) h))
  isIntegral_iff := by
    have := baseRing_isDiscreteValuationRing
    intro x
    have hx : _root_.IsIntegral reciprocalLine (x : F) ↔ _root_.IsIntegral reciprocalLine x :=
      isIntegral_algebraMap_iff (A := functionField n) (B := F)
    constructor
    · intro h
      obtain ⟨y, hy⟩ := (isIntegrallyClosed_iff F).mp (inferInstance : IsIntegrallyClosed Series)
        ((hx.mpr h).tower_top (A := Series))
      have hi : _root_.IsIntegral reciprocalLine y :=
        (isIntegral_algebraMap_iff (A := Series) (B := F)).mp (hy ▸ hx.mpr h)
      have hm : ι y ∈ functionField n := hy.symm ▸ x.property
      exact ⟨⟨y, hi, hm⟩, Subtype.ext hy⟩
    · rintro ⟨y, rfl⟩
      exact hx.mp (show _root_.IsIntegral reciprocalLine (y : Series) from y.property.1).algebraMap
private def intermediate (p : ℕ) : IntermediateField K F where
  __ := functionField p
  algebraMap_mem' x := by
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective reciprocalLine x
    rw [map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
    exact (functionField p).div_mem (line_mem p a).2 (line_mem p b).2
scoped instance (p : ℕ) : Algebra K (functionField p) :=
  inferInstanceAs (Algebra K (intermediate p))
scoped instance (p : ℕ) : IsScalarTower reciprocalLine K (functionField p) :=
  IsScalarTower.of_algebraMap_eq (R := reciprocalLine) (S := K) (A := functionField p)
    fun a => Subtype.ext (IsScalarTower.algebraMap_apply reciprocalLine K F a)
/-- The modular equation bounds the extension generated by the two degeneracy maps. -/
theorem functionField_finite (p : ℕ) [Fact p.Prime] : FiniteDimensional K (functionField p) := by
  let L : IntermediateField K F := IntermediateField.adjoin K {jPrime p}
  have : FiniteDimensional K L := IntermediateField.adjoin.finiteDimensional (jPrime_integral p)
  have hL : functionField p ≤ L.toSubfield := by
    apply Subfield.closure_le.mpr
    rintro a (⟨b, hb, rfl⟩ | ha)
    · let b' : reciprocalLine := ⟨b, hb⟩
      change algebraMap reciprocalLine F b' ∈ L
      rw [IsScalarTower.algebraMap_apply reciprocalLine K F]
      exact L.algebraMap_mem _
    · rw [Set.mem_singleton_iff] at ha
      subst a
      exact inv_inv (ι (PowerSeries.subst (PowerSeries.X ^ p) invJ)) ▸
        L.inv_mem (IntermediateField.subset_adjoin K _ (Set.mem_singleton (jPrime p)))
  let e := IntermediateField.inclusion (show intermediate p ≤ L from hL)
  exact FiniteDimensional.of_injective e.toLinearMap e.injective
/-- At prime level the q-expansion function field is the fraction field of the chart. -/
theorem chart_isFractionRing (p : ℕ) [Fact p.Prime] :
    IsFractionRing (chartAlgebra p) (functionField p) := by
  have := functionField_finite p
  have := chart_isIntegralClosure p
  exact IsIntegralClosure.isFractionRing_of_finite_extension reciprocalLine K (functionField p) _
theorem chart_module_finite (p : ℕ) [Fact p.Prime] : Module.Finite reciprocalLine (chartAlgebra p) := by
  have := baseRing_noetherian
  have : CharZero reciprocalLine := (PowerSeries.constantCoeff.comp reciprocalLine.val.toRingHom).charZero
  have : CharZero K := IsFractionRing.charZero reciprocalLine
  have : IsNoetherianRing reciprocalLine :=
    isNoetherianRing_of_surjective _ _ reciprocalLineEquiv.toRingHom reciprocalLineEquiv.surjective
  have : IsIntegrallyClosed reciprocalLine := IsIntegrallyClosed.of_equiv reciprocalLineEquiv.toRingEquiv
  have := chart_isIntegralClosure p
  have := functionField_finite p
  have : Algebra.IsAlgebraic K (functionField p) := Algebra.IsAlgebraic.of_finite K _
  have : Algebra.IsSeparable K (functionField p) := Algebra.IsAlgebraic.isSeparable_of_perfectField
  exact IsIntegralClosure.finite reciprocalLine K (functionField p) (chartAlgebra p)
theorem chart_finiteType (p : ℕ) [Fact p.Prime] : Algebra.FiniteType BaseRing (chartAlgebra p) := by
  have := chart_module_finite p
  have h : Algebra.FiniteType BaseRing reciprocalLine :=
    Algebra.FiniteType.adjoin_of_finite (Set.finite_singleton invJ)
  exact h.trans (inferInstance : Algebra.FiniteType reciprocalLine (chartAlgebra p))
open AlgebraicGeometry CategoryTheory in
theorem chart_locallyOfFiniteType (p : ℕ) [Fact p.Prime] : LocallyOfFiniteType (chart p).hom := by
  change LocallyOfFiniteType (Spec.map _)
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  exact (RingHom.finiteType_algebraMap.mpr (chart_finiteType p))
end
end Submission.Lib.PrimeChartNormalization
