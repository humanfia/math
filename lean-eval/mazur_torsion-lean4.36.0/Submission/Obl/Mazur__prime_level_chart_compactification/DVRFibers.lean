import Mathlib
namespace Submission.Obl.Mazur__prime_level_chart_compactification
open CategoryTheory Limits AlgebraicGeometry
universe u
local instance : ObjectProperty.IsClosedUnderIsomorphisms
    (AlgebraicGeometry.IsIntegral : ObjectProperty Scheme) where
  of_iso e _ := IsIntegral.of_isIso e.hom
/-- Every field-valued point of the spectrum of a DVR factors through either
its fraction field or its residue field. Hence these two fibers suffice. -/
theorem geometricallyIntegral_of_dvr_fibers
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {Y : Scheme.{u}} (f : Y ⟶ Spec (.of R))
    (hgen : GeometricallyIntegral (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R K)))))
    (hsp : GeometricallyIntegral (pullback.snd f (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))))) :
    GeometricallyIntegral f := by
  rw [GeometricallyIntegral.eq_geometrically, geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms]
  intro L _ _
  let a := algebraMap R L
  have factor {F : Type u} [Field F] (q : R →+* F) (v : F →+* L) (hq : v.comp q = a)
      (h : GeometricallyIntegral (pullback.snd f (Spec.map (CommRingCat.ofHom q)))) :
      AlgebraicGeometry.IsIntegral (pullback f (Spec.map (CommRingCat.ofHom a))) := by
    let g := Spec.map (CommRingCat.ofHom q)
    let k := Spec.map (CommRingCat.ofHom v)
    have heq : k ≫ g = Spec.map (CommRingCat.ofHom a) := by
      rw [← Spec.map_comp]
      exact congrArg (fun b : R →+* L => Spec.map (CommRingCat.ofHom b)) hq
    let e := pullbackLeftPullbackSndIso f g k ≪≫ pullback.congrHom rfl heq
    exact ObjectProperty.prop_of_iso AlgebraicGeometry.IsIntegral e
      (pullback_of_geometrically h.geometrically_isIntegral L k)
  by_cases hinj : Function.Injective a
  · exact factor (algebraMap R K) (IsFractionRing.lift hinj) (RingHom.ext
      (IsFractionRing.lift_algebraMap hinj)) hgen
  · have hk : RingHom.ker a = IsLocalRing.maximalIdeal R :=
      IsLocalRing.eq_maximalIdeal ((RingHom.ker_isPrime a).isMaximal
        (fun h => hinj ((RingHom.injective_iff_ker_eq_bot a).mpr h)))
    let v := Ideal.Quotient.lift (IsLocalRing.maximalIdeal R) a (fun _ hx => hk.ge hx)
    exact factor (IsLocalRing.residue R) v rfl hsp
end Submission.Obl.Mazur__prime_level_chart_compactification
