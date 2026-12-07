import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings
open AlgebraicGeometry
universe u
noncomputable section
theorem principal_localization {R S : Type*} [CommRing R] [IsPrincipalIdealRing R]
    [CommRing S] [Algebra R S] (M : Submonoid R) [IsLocalization M S] : IsPrincipalIdealRing S := by
  constructor
  intro I
  obtain ⟨t,ht⟩ : ∃ t : R, I.under R = Ideal.span {t} := (IsPrincipalIdealRing.principal _).principal
  refine ⟨algebraMap R S t, (IsLocalization.map_under M S I).symm.trans ?_⟩
  rw [ht,Ideal.map_span,Set.image_singleton]
theorem principal_stalk (R : Type u) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (x : PrimeSpectrum R) : PreValuationRing ((Spec (.of R)).presheaf.stalk x) := by
  let A := Localization.AtPrime x.asIdeal
  have : IsPrincipalIdealRing A := principal_localization x.asIdeal.primeCompl
  have : ValuationRing A := inferInstance
  let e := (Spec.stalkIso (.of R) x).symm.commRingCatIsoToRingEquiv
  exact Function.Surjective.preValuationRing e.toMulEquiv.toMulHom e.surjective
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings
