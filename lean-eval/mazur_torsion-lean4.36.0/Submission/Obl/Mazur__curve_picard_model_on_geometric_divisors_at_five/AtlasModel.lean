import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.SmallAtlas
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.SmoothAtlas
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.PicardSheaf
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.PicardSeparation
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.Representation
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory MonObj Opposite
open Submission.Lib.CurvePicard Submission.Lib.GeometricDivisors Submission.Lib.PointedAlbanese
open Submission.Lib.ModularCuspChart Submission.Lib.PrimeChartGenericFiber
noncomputable section
theorem picard_scheme_of_atlas {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {C : Over (Spec (.of R))} [SmoothOfRelativeDimension 1 C.hom] [IsProper C.hom]
    [GeometricallyIntegral C.hom] (c : Over.mk (𝟙 _) ⟶ C)
    (cov : OpenChart.GeometricAtlas (PicardDescent.relFunctor c)) :
    ∃ P : Over (Spec (.of R)), Smooth P.hom ∧ IsSeparated P.hom ∧
      Nonempty ((PicardDescent.relFunctor c).RepresentableBy P) := by
  obtain ⟨idx,H,hs,h⟩ := OpenChart.small_atlas cov
  obtain ⟨P,sm,⟨r⟩⟩ := OpenChart.smooth_representation H h (PicardDescent.isSheaf c) hs
  exact ⟨P,sm,separated_of_picard_scheme (FractionRing R) c P r,⟨r⟩⟩
attribute [local instance] PicardBaseChange.pbIntegral PicardBaseChange.pbProper PicardBaseChange.pbSmooth
theorem model_of_atlas (C : Over base) [SmoothOfRelativeDimension 1 C.hom] [IsProper C.hom]
    [GeometricallyIntegral C.hom] (c : Section C)
    (cov : OpenChart.GeometricAtlas (RelativePicard.functor c ⋙ forget _)) :
    ∃ (J : AbelianScheme base)
      (a : (Over.pullback genericInclusion).obj C ⟶ (baseChange genericInclusion J).group.X),
      pullSection genericInclusion c ≫ a = η[_] ∧ Function.Surjective (value (baseChange genericInclusion J) a) ∧
      ∀ D ∈ relations (baseChange genericInclusion J) a, IsPrincipal D := by
  let := Submission.Lib.PrimeChartNormalization.baseRing_isDiscreteValuationRing
  obtain ⟨P,sm,sep,⟨r⟩⟩ := picard_scheme_of_atlas (R := BaseRing) c cov
  exact model_of_picard_scheme C c P sm sep r
end
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
