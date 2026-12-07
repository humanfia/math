import Submission.Lib.PrimeChartCompactification.AffineClosure
import Submission.Lib.PrimeChartCompactification.ChartModel
import Submission.Obl.Mazur__prime_level_chart_compactification.DVRFibers
import Submission.Obl.Mazur__prime_level_chart_compactification.ResidualExpansion
import Submission.Obl.Mazur__prime_level_chart_compactification.SmoothCurve
namespace Submission.Obl.Mazur__prime_level_chart_compactification
open AlgebraicGeometry CategoryTheory Limits
open Submission.Lib.ModularCuspChart Submission.Lib.PrimeChartCompactification
noncomputable abbrev rationalPoint : Spec (.of ℚ) ⟶ base :=
  Spec.map (CommRingCat.ofHom (algebraMap BaseRing ℚ))
theorem geometricallyIntegral_generic_model (p : ℕ) [Fact p.Prime] :
    GeometricallyIntegral (pullback.snd (ChartModel.curve p).hom rationalPoint) := by
  let i := ChartModel.inclusion p
  have : IsDominant i.left := ChartModel.dominant_inclusion p
  have := ChartModel.integral_curve p
  have := ChartModel.separated_curve p
  exact Submission.Lib.PrimeChartGenericFiber.geometricallyIntegral_model_generic p i
noncomputable abbrev specialPoint : Spec (.of (IsLocalRing.ResidueField BaseRing)) ⟶ base :=
  Spec.map (CommRingCat.ofHom (IsLocalRing.residue BaseRing))
/-- On the canonical normalization it remains to establish smooth reduction
and geometric integrality over the residue field. -/
theorem compactification_of_special_fiber (p : ℕ) [Fact p.Prime]
    (hs : SmoothOfRelativeDimension 1 (ChartModel.curve p).hom)
    (hsp : GeometricallyIntegral (pullback.snd (ChartModel.curve p).hom specialPoint)) :
    ∃ (C : Over base) (i : chart p ⟶ C), IsOpenImmersion i.left ∧
      SmoothOfRelativeDimension 1 C.hom ∧ IsProper C.hom ∧ GeometricallyIntegral C.hom := by
  have := Submission.Lib.PrimeChartNormalization.baseRing_isDiscreteValuationRing
  have := ChartModel.separated_curve p
  have := ChartModel.universallyClosed_curve p
  have := SmoothOfRelativeDimension.smooth 1 (ChartModel.curve p).hom
  exact ⟨_, ChartModel.inclusion p, ChartModel.openImmersion_inclusion p, hs, {},
    geometricallyIntegral_of_dvr_fibers ℚ _ (geometricallyIntegral_generic_model p) hsp⟩
/-- Ordinary integrality of the closed fiber suffices because its chart has a
nonconstant expansion into the residue-field power series. -/
theorem compactification_of_integral_specialFiber (p : ℕ) [Fact p.Prime]
    (hs : SmoothOfRelativeDimension 1 (ChartModel.curve p).hom)
    (hsp : IsIntegral (pullback (ChartModel.curve p).hom specialPoint)) :
    ∃ (C : Over base) (i : chart p ⟶ C), IsOpenImmersion i.left ∧
      SmoothOfRelativeDimension 1 C.hom ∧ IsProper C.hom ∧ GeometricallyIntegral C.hom := by
  have := ChartModel.separated_curve p
  have := ChartModel.openImmersion_inclusion p
  have : IsIntegral (pullback (ChartModel.curve p).hom (Spec.map
      (CommRingCat.ofHom (algebraMap BaseRing (IsLocalRing.ResidueField BaseRing))))) := hsp
  exact compactification_of_special_fiber p hs
    (geometricallyIntegral_modelFiber_of_integral (IsLocalRing.ResidueField BaseRing) p (ChartModel.inclusion p))
/-- For a smooth model, connectedness of the ordinary closed fiber suffices. -/
theorem compactification_of_connected_specialFiber (p : ℕ) [Fact p.Prime]
    (hs : SmoothOfRelativeDimension 1 (ChartModel.curve p).hom)
    (hc : ConnectedSpace ↥(pullback (ChartModel.curve p).hom specialPoint)) :
    ∃ (C : Over base) (i : chart p ⟶ C), IsOpenImmersion i.left ∧
      SmoothOfRelativeDimension 1 C.hom ∧ IsProper C.hom ∧ GeometricallyIntegral C.hom := by
  have := ChartModel.universallyClosed_curve p
  exact compactification_of_integral_specialFiber p hs
    (integral_of_connected_smooth_curve (pullback.snd (ChartModel.curve p).hom specialPoint))
end Submission.Obl.Mazur__prime_level_chart_compactification
