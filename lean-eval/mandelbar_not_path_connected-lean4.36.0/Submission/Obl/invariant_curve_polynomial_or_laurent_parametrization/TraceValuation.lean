import Submission.Port.RealIrreducible
import Submission.Obl.invariant_curve_polynomial_or_laurent_parametrization.Ramification
import Submission.Obl.invariant_curve_polynomial_or_laurent_parametrization.Trace

namespace Submission.Obl.invariant_curve_polynomial_or_laurent_parametrization

open scoped WithZero
open IsDedekindDomain

/-- Every prime in the integral closure of a DVR restricts to the DVR's valuation. -/
theorem dvr_prime_valuation_comap_equiv
    {A B K L : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CommRing B] [IsDedekindDomain B] [Algebra A B]
    [Module.Finite A B] [Module.IsTorsionFree A B]
    [Field K] [Field L] [Algebra A K] [IsFractionRing A K]
    [Algebra B L] [IsFractionRing B L] [Algebra K L] [Algebra A L]
    [IsScalarTower A B L] [IsScalarTower A K L] (q : HeightOneSpectrum B) :
    ((q.valuation L).comap (algebraMap K L)).IsEquiv
      ((IsDiscreteValuationRing.maximalIdeal A).valuation K) := by
  let p := IsDiscreteValuationRing.maximalIdeal A
  let : q.asIdeal.LiesOver p.asIdeal :=
    ⟨(IsLocalRing.eq_maximalIdeal (Ideal.IsMaximal.under A q.asIdeal)).symm⟩
  have hepos := Ideal.ramificationIdx_pos_of_isDedekindDomain' q.asIdeal p.ne_bot
  intro x y
  change q.valuation L (algebraMap K L x) ≤ q.valuation L (algebraMap K L y) ↔ _
  rw [← HeightOneSpectrum.valuation_liesOver L p q x,
    ← HeightOneSpectrum.valuation_liesOver L p q y]
  exact pow_le_pow_iff_left₀ zero_le zero_le hepos.ne'

/-- The maximal-ideal valuation of a discrete valuation ring attached to v is equivalent to v. -/
theorem dvr_of_valuation_isEquiv {K : Type*} [Field K]
    (v : Valuation K ℤᵐ⁰) [v.IsNontrivial] :
    ((IsDiscreteValuationRing.maximalIdeal v.valuationSubring).valuation K).IsEquiv v := by
  rw [Valuation.isEquiv_iff_valuationSubring]
  apply ValuationSubring.toSubring_injective
  rw [← IsDiscreteValuationRing.map_algebraMap_eq_valuationSubring]
  ext x
  simp only [Subring.mem_map, Subring.mem_top, true_and]
  constructor
  · rintro ⟨a, rfl⟩
    exact a.property
  · intro hx
    exact ⟨⟨x, hx⟩, rfl⟩

/-- If a valuation has a unique extension, trace removes every pole smaller than the
ramification index. The estimate is expressed using a downstairs uniformizer. -/
theorem valuation_trace_integral_of_unique_extension
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (v : Valuation K ℤᵐ⁰) [v.IsNontrivial] (w : Valuation L ℤᵐ⁰)
    (hunique : ∀ u : Valuation L ℤᵐ⁰, u.IsNontrivial →
      (u.comap (algebraMap K L)).IsEquiv v → u.IsEquiv w)
    (π : K) (hπ : v π = WithZero.exp (-1 : ℤ))
    (x : L) (hx : w (algebraMap K L π * x) < 1) :
    v (Algebra.trace K L x) ≤ 1 := by
  let : v.IsRankOneDiscrete := Valuation.IsRankOneDiscrete.mk' v
  let A := v.valuationSubring
  let : Algebra A L := ((algebraMap K L).comp (algebraMap A K)).toAlgebra
  let : IsScalarTower A K L := IsScalarTower.of_algebraMap_eq' rfl
  let : Module.IsTorsionFree A L := Module.IsTorsionFree.trans K (S := A) (M := L)
  let B := integralClosure A L
  let : Module.Finite A B := IsIntegralClosure.finite A K L B
  let : Module.Free A B := IsIntegralClosure.module_free A K L B
  let : IsDedekindDomain B := IsIntegralClosure.isDedekindDomain A K L B
  let : IsFractionRing B L := IsIntegralClosure.isFractionRing_of_finite_extension A K L B
  let : Module.IsTorsionFree A B := IsIntegralClosure.isTorsionFree A L
  have hq : ∀ q : HeightOneSpectrum B, (q.valuation L).IsEquiv w := fun q =>
    hunique _ inferInstance
      ((dvr_prime_valuation_comap_equiv (K := K) (L := L) (A := A) q).trans
        (dvr_of_valuation_isEquiv v))
  have hmem : algebraMap K L π * x ∈ (algebraMap B L).range :=
    HeightOneSpectrum.mem_integers_of_valuation_le_one L _
      (fun q => (hq q).le_one_iff_le_one.mpr hx.le)
  obtain ⟨b, hb⟩ := hmem
  let πA : A := ⟨π, by
    change v π ≤ 1
    rw [hπ]
    exact WithZero.exp_le_one_iff.mpr (by omega)⟩
  have hπne : π ≠ 0 := v.ne_zero_iff.mp (by rw [hπ]; exact WithZero.exp_ne_zero)
  have hπA : πA ≠ 0 := fun h => hπne (congrArg Subtype.val h)
  have hgen : (↑(Valuation.IsRankOneDiscrete.generator v) : ℤᵐ⁰) =
      WithZero.exp (-1 : ℤ) := congrArg Units.val
    (Valuation.IsRankOneDiscrete.generator_eq_exp_neg_one_of_mem_range
      (v := v) ⟨π, hπ⟩)
  have hπunif : v.IsUniformizer (πA : K) := by
    rw [Valuation.IsUniformizer.iff, hgen]
    exact hπ
  have hp : IsLocalRing.maximalIdeal A = Ideal.span {πA} := hπunif.is_generator
  have hrad : b ∈ (Ideal.map (algebraMap A B) (IsLocalRing.maximalIdeal A)).radical := by
    rw [Ideal.radical_eq_sInf]
    apply Ideal.mem_sInf.mpr
    rintro J ⟨hIJ, hJ⟩
    have hJne : J ≠ ⊥ := by
      intro hzero
      have hπJ : algebraMap A B πA ∈ J :=
        hIJ (Ideal.mem_map_of_mem _ (hp ▸ Ideal.mem_span_singleton_self πA))
      rw [hzero, Ideal.mem_bot] at hπJ
      exact hπA ((map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective A B)).mp hπJ)
    let q : HeightOneSpectrum B := ⟨J, hJ, hJne⟩
    apply (q.valuation_lt_one_iff_mem (K := L) b).mp
    apply (hq q).lt_one_iff_lt_one.mpr
    change w (algebraMap B L b) < 1
    rwa [hb]
  have htrace := trace_div_uniformizer_mem (K := K) (L := L) πA hπA hp b hrad
  have hbdiv : algebraMap B L b / algebraMap A L πA = x := by
    change algebraMap B L b / algebraMap K L π = x
    rw [hb]
    simp [hπne]
  rw [hbdiv] at htrace
  obtain ⟨a, ha⟩ := htrace
  rw [← ha]
  exact a.property

/-- An element regular at every extension of a valuation has regular trace. -/
theorem valuation_trace_integral_of_integral_extensions
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (v : Valuation K ℤᵐ⁰) [v.IsNontrivial] (x : L)
    (hx : ∀ u : Valuation L ℤᵐ⁰, u.IsNontrivial →
      (u.comap (algebraMap K L)).IsEquiv v → u x ≤ 1) :
    v (Algebra.trace K L x) ≤ 1 := by
  let : v.IsRankOneDiscrete := Valuation.IsRankOneDiscrete.mk' v
  let A := v.valuationSubring
  let : Algebra A L := ((algebraMap K L).comp (algebraMap A K)).toAlgebra
  let : IsScalarTower A K L := IsScalarTower.of_algebraMap_eq' rfl
  let : Module.IsTorsionFree A L := Module.IsTorsionFree.trans K (S := A) (M := L)
  let B := integralClosure A L
  let : Module.Finite A B := IsIntegralClosure.finite A K L B
  let : Module.Free A B := IsIntegralClosure.module_free A K L B
  let : IsDedekindDomain B := IsIntegralClosure.isDedekindDomain A K L B
  let : IsFractionRing B L := IsIntegralClosure.isFractionRing_of_finite_extension A K L B
  let : Module.IsTorsionFree A B := IsIntegralClosure.isTorsionFree A L
  have hmem : x ∈ (algebraMap B L).range :=
    HeightOneSpectrum.mem_integers_of_valuation_le_one L x (fun q =>
      hx _ inferInstance ((dvr_prime_valuation_comap_equiv (K := K) (L := L) (A := A) q).trans
        (dvr_of_valuation_isEquiv v)))
  obtain ⟨b, rfl⟩ := hmem
  rw [← Algebra.algebraMap_intTrace (A := A) (K := K) (L := L) b]
  exact (Algebra.intTrace A B b).property

end Submission.Obl.invariant_curve_polynomial_or_laurent_parametrization
