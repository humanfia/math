-- Adapted from: here:o024
import Submission.Lib.CuspTangent
namespace Submission.Lib.CuspParameter
open Polynomial Submission.Lib.ModularCuspChart Submission.Lib.PrimeChartNormalization
open Submission.Lib.CuspTangent
noncomputable section
/-- A simple relation on a coordinate kills its differential. If one polynomial
in the coordinate is a unit and clears the other generators, all differentials
vanish after localization. -/
theorem formallyUnramified_of_denominator {A B S : Type*} [CommRing A] [CommRing B] [CommRing S]
    [Algebra A B] [Algebra B S] [Algebra A S] [IsScalarTower A B S]
    (M : Submonoid B) [IsLocalization M S] (z : B) (F D : A[X])
    (hF : aeval z F = 0) (hF' : IsUnit (algebraMap B S (aeval z F.derivative)))
    (hD : IsUnit (algebraMap B S (aeval z D)))
    (hden : ∀ b : B, ∃ P : A[X], aeval z P = aeval z D * b) :
    Algebra.FormallyUnramified A S := by
  let g := IsScalarTower.toAlgHom A B S
  let d := KaehlerDifferential.D A S
  have he (P : A[X]) : d (g (aeval z P)) = g (aeval z P.derivative) • d (g z) := by
    rw [← aeval_algHom_apply g z P, ← aeval_algHom_apply g z P.derivative, Derivation.comp_aeval_eq]
  have hz : d (g z) = 0 := (show IsUnit (g (aeval z F.derivative)) from hF').smul_eq_zero.mp (by
    rw [← he, hF, map_zero, map_zero])
  have hp (P : A[X]) : d (g (aeval z P)) = 0 := by rw [he, hz, smul_zero]
  have hb (b : B) : d (g b) = 0 := by
    obtain ⟨P, hP⟩ := hden b
    apply hD.smul_eq_zero.mp
    have hd := hp P
    rwa [hP, map_mul, d.leibniz, hp, smul_zero, add_zero] at hd
  have hs (s : S) : d s = 0 := by
    obtain ⟨⟨a, u⟩, hu⟩ := IsLocalization.surj M s
    change s * g u.val = g a at hu
    apply (show IsUnit (g u.val) from IsLocalization.map_units S u).smul_eq_zero.mp
    simpa [d.leibniz, hb] using congrArg d hu
  constructor
  have hle : (⊤ : Submodule S Ω[S⁄A]) ≤ ⊥ := by
    rw [← KaehlerDifferential.span_range_derivation, Submodule.span_le]
    rintro _ ⟨s, rfl⟩
    exact hs s
  exact subsingleton_of_forall_eq 0 fun x => hle (Submodule.mem_top : x ∈ ⊤)
private abbrev Series := PowerSeries BaseRing
private abbrev Frac := FractionRing Series
private abbrev K := FractionRing reciprocalLine
private abbrev qEmbedding := algebraMap Series Frac
private abbrev tLine : reciprocalLine := ⟨invJ, Algebra.subset_adjoin rfl⟩
/-- A nonzero coordinate satisfying z t(q^p) = t(q)^p generates the function
field over the rational function field of the reciprocal line. -/
theorem coordinate_generates (p : ℕ) [Fact p.Prime] (z : chartAlgebra p)
    (hz : (z : Series) * PowerSeries.subst (PowerSeries.X ^ p) invJ = invJ ^ p)
    (hne : (z : Series) ≠ 0) :
    Algebra.adjoin K {chartToFunction p z} = ⊤ := by
  let E := IntermediateField.adjoin K {chartToFunction p z}
  let e := (functionField p).subtype
  let T := E.toSubfield.map e
  have ha (a : reciprocalLine) : qEmbedding (a : Series) ∈ T := by
    apply Subfield.mem_map.mpr
    refine ⟨algebraMap K _ (algebraMap reciprocalLine K a), E.algebraMap_mem _, ?_⟩
    rw [← IsScalarTower.algebraMap_apply]
    rfl
  have hgen : qEmbedding (z : Series) ∈ T :=
    Subfield.mem_map.mpr ⟨chartToFunction p z, IntermediateField.subset_adjoin _ _ rfl, rfl⟩
  have hsecond : qEmbedding (PowerSeries.subst (PowerSeries.X ^ p) invJ) ∈ T := by
    have hmul := congrArg qEmbedding hz
    rw [map_mul, map_pow] at hmul
    rw [← mul_div_cancel_left₀ (qEmbedding (PowerSeries.subst (PowerSeries.X ^ p) invJ))
      ((map_ne_zero_iff qEmbedding (IsFractionRing.injective ..)).mpr hne), hmul]
    exact T.div_mem (T.pow_mem (ha tLine) _) hgen
  have hfield : functionField p ≤ T := Subfield.closure_le.mpr (by
    rintro _ (⟨a, ha', rfl⟩ | rfl)
    · exact ha ⟨a, ha'⟩
    · exact hsecond)
  have htop : E = ⊤ := top_unique fun x _ => (Subfield.map_mem_map e).mp (hfield x.property)
  have := functionField_finite p
  have := Algebra.IsAlgebraic.of_finite K (functionField p)
  exact (IntermediateField.adjoin_eq_top_iff_of_isAlgebraic
    (fun x _ => Algebra.IsAlgebraic.isAlgebraic x)).mp htop
/-- In the normalization the derivative of the minimal polynomial is a
denominator. Its being a unit can be tested on any relation through the
coordinate. -/
theorem lineGerm_formallyUnramified_of_coordinate (p : ℕ) (z : chartAlgebra p)
    (F : reciprocalLine[X]) (hF : aeval z F = 0)
    (hu : IsUnit (algebraMap (chartAlgebra p) (cuspStalk p) (aeval z F.derivative)))
    (hden : ∀ b : chartAlgebra p,
      aeval (chartToFunction p z) (minpoly reciprocalLine (chartToFunction p z)).derivative *
        chartToFunction p b ∈ Algebra.adjoin reciprocalLine {chartToFunction p z}) :
    (lineGerm p).FormallyUnramified := by
  let L := functionField p
  let S := cuspStalk p
  let B := chartAlgebra p
  let g := algebraMap B S
  let i := IsScalarTower.toAlgHom reciprocalLine B L
  let Q := minpoly reciprocalLine (i z)
  have := chart_isIntegralClosure p
  have hinj := IsIntegralClosure.algebraMap_injective B reciprocalLine L
  have : IsIntegrallyClosed reciprocalLine := IsIntegrallyClosed.of_equiv reciprocalLineEquiv.toRingEquiv
  have : Module.IsTorsionFree reciprocalLine L := Module.isTorsionFree_iff_algebraMap_injective.mpr (by
    rw [IsScalarTower.algebraMap_eq reciprocalLine K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective reciprocalLine K))
  have hz := (IsIntegralClosure.isIntegral reciprocalLine L z).map i
  have hzero : aeval z Q = 0 := hinj <| show i (aeval z Q) = i 0 by
    rw [← aeval_algHom_apply, map_zero]
    exact minpoly.aeval ..
  obtain ⟨H, hQ⟩ := minpoly.isIntegrallyClosed_dvd hz (p := F) (by
    rw [aeval_algHom_apply i, hF, map_zero])
  have hD : IsUnit (g (aeval z Q.derivative)) := by
    apply isUnit_of_mul_isUnit_left (y := g (aeval z H))
    change F = Q * H at hQ
    simpa only [hQ, derivative_mul, map_add, map_mul, hzero, map_zero, zero_mul, add_zero] using hu
  let := (lineGerm p).toAlgebra
  have : IsScalarTower reciprocalLine B S :=
    IsScalarTower.of_algebraMap_eq' rfl
  apply formallyUnramified_of_denominator (cuspPoint p).asIdeal.primeCompl z F Q.derivative hF hu hD
  intro b
  have hm := hden b
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hm
  obtain ⟨P, hP⟩ := hm
  refine ⟨P, hinj <| show i (aeval z P) = i (aeval z Q.derivative * b) by
    rw [map_mul, ← aeval_algHom_apply, ← aeval_algHom_apply]
    exact hP⟩
end
end Submission.Lib.CuspParameter
