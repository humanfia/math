import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.PowerChart
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.AffineSampling
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.SamplingTransfer
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.SamplingOpen
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
namespace CurveSampling
open AlgebraicGeometry CategoryTheory Limits TupleSpace EtaleChart GeometricSampling
universe u
noncomputable section
theorem of_power {R : Type u} [CommRing R] [IsLocalRing R] {C : Over (Spec (.of R))}
    [Smooth C.hom] [GeometricallyIntegral C.hom] {n : ℕ} (H : PowerChart.Data C n) :
    Samples (tuple C n) := by
  have := H.curveOpen
  have := H.parameterOpen
  have := H.finite
  have := H.etale
  have := H.surjective
  have := H.coversBase
  have hA : Samples (AffineTuples.space R n) := samples_affine (.of R) n
  have hD : Samples H.D := hA.open_subscheme H.j (H.D.hom.surjective _)
  have hW : Samples H.W := hD.finite_etale H.q fun K _ _ t ↦ by
    have := H.source_integral t
    exact inferInstanceAs (IrreducibleSpace ((Over.pullback t).obj H.W).left)
  apply hW.of_dense_range H.i
  intro K _ _ t
  let F := Over.pullback t
  have := H.source_integral t
  have := TupleParameters.integral_baseChange t C n
  have : IsOpenImmersion (F.map H.i).left := MorphismProperty.overPullbackMap (P := @IsOpenImmersion) t H.i H.curveOpen
  exact (F.map H.i).left.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace _
open Submission.Lib.ModularCuspChart in
/-- All geometric lifts of a single finite étale family can be chosen
simultaneously in finitely many prescribed nonempty opens of curve powers. -/
theorem at_five (C : Over base) [SmoothOfRelativeDimension 1 C.hom] [IsProper C.hom]
    [GeometricallyIntegral C.hom] (c : Section C) (n : ℕ) : Samples (tuple C n) := by
  have := Submission.Lib.PrimeChartNormalization.baseRing_isDiscreteValuationRing
  have := SmoothOfRelativeDimension.smooth 1 C.hom
  obtain ⟨H⟩ := EtaleChart.at_five C c
  exact @of_power BaseRing _ _ C _ _ n (PowerChart.of_chart C n H)
end
end CurveSampling
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
