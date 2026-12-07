import Submission.Tower.Cohomology.UnramifiedIdeleLocalBlockH2
import Submission.Tower.Cohomology.ProductMultiplicativeH2
import Submission.Tower.IsEverywhereUnramifiedExtras
import Submission.External.CFT.AlgebraicNumberTheory.Completion.UnramifiedComparison.IdealToCompletion
import Submission.External.CFT.AlgebraicNumberTheory.Idele.Cohomology.SPlaces.Reassociation

/-!
# Degree-two primitives for the outside finite-place idèle factors

Every finite completion of an everywhere-unramified number-field extension is
unramified.  The local tensor-block theorem can therefore be applied at every
coordinate of the outside-place product, and explicit degree-two primitives
can be chosen coordinatewise.
-/

namespace Submission.Tower.Cohomology

open scoped NumberField
open NumberField IsDedekindDomain

set_option linter.style.haveILetI false

noncomputable section

variable
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

/-- Everywhere-unramifiedness implies unramifiedness of the actual chosen
localized completion at every finite place. -/
theorem chosenFinitePlaceIsUnramified_of_everywhereUnramified
    (hunram : Submission.Tower.IsEverywhereUnramified K L)
    (w0 : HeightOneSpectrum (𝓞 K)) :
    ChosenFinitePlaceIsUnramified (K := K) (L := L) w0 := by
  let W := finitePlaceExtensionCentre
    (K := K) (L := L) w0
    (chosenFinitePlaceExtension (L := L) w0)
  letI : W.asIdeal.LiesOver w0.asIdeal :=
    finitePlaceExtensionCentre_liesOver
      (K := K) (L := L) w0
      (chosenFinitePlaceExtension (L := L) w0)
  apply chosenFinitePlaceIsUnramified_of_centre_ramificationIdx_eq_one
    (K := K) (L := L) w0
  rw [Ideal.ramificationIdx'_eq_ramificationIdx
    w0.asIdeal W.asIdeal w0.ne_bot]
  exact hunram.unramified_at_finite
    w0.asIdeal W.asIdeal w0.isPrime w0.ne_bot
    ⟨W.isPrime, inferInstance⟩

omit [NumberField L] in
/-- A two-cocycle in the product of outside integral factors has a
coordinatewise primitive when every chosen local extension is unramified. -/
theorem relativeOutsideSPlaceFactors_isMulCoboundary₂_of_unramified
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hUnram : ∀ w : HeightOneSpectrum (𝓞 K), w ∉ S →
      ChosenFinitePlaceIsUnramified (K := K) (L := L) w) :
    letI := relativeOutsideSPlaceFactorsAction
      (K := K) (L := L) S
    ∀ (c : (L ≃ₐ[K] L) × (L ≃ₐ[K] L) →
        RelativeOutsideSPlaceFactors (K := K) (L := L) S),
      groupCohomology.IsMulCocycle₂ c →
        groupCohomology.IsMulCoboundary₂ c := by
  letI componentAction :
      ∀ w : {w : HeightOneSpectrum (𝓞 K) // w ∉ S},
        MulDistribMulAction (L ≃ₐ[K] L)
          (relativeLocalTensorDecompositionIntegralUnitSubgroup
            (K := K) (L := L) w.1) :=
    fun w =>
      relativeLocalTensorDecompositionIntegralUnitSubgroupAction
        (K := K) (L := L) w.1
  letI := relativeOutsideSPlaceFactorsAction (K := K) (L := L) S
  intro c hc
  exact isMulCoboundary₂_pi_of_hTwo_isZero
    (fun w : {w : HeightOneSpectrum (𝓞 K) // w ∉ S} =>
      relativeLocalTensorDecompositionIntegralUnitSubgroup
        (K := K) (L := L) w.1)
    c hc (fun w =>
      relativeLocalTensorDecompositionIntegralUnitSubgroup_hTwo_isZero_of_unramified
        w.1 (hUnram w.1 w.2))

/-- In an everywhere-unramified finite Galois extension, every two-cocycle in
the outside integral-factor product has an explicit primitive. -/
theorem
    relativeOutsideSPlaceFactors_isMulCoboundary₂_of_everywhereUnramified
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hunram : Submission.Tower.IsEverywhereUnramified K L) :
    letI := relativeOutsideSPlaceFactorsAction
      (K := K) (L := L) S
    ∀ (c : (L ≃ₐ[K] L) × (L ≃ₐ[K] L) →
        RelativeOutsideSPlaceFactors (K := K) (L := L) S),
      groupCohomology.IsMulCocycle₂ c →
        groupCohomology.IsMulCoboundary₂ c :=
  relativeOutsideSPlaceFactors_isMulCoboundary₂_of_unramified S
    (fun w _ =>
      chosenFinitePlaceIsUnramified_of_everywhereUnramified hunram w)

end

end Submission.Tower.Cohomology
