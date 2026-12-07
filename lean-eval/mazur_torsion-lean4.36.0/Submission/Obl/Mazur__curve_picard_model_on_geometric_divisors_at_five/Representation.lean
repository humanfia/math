import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.BaseChange
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.PicardCover
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.YonedaPullback
import Submission.Lib.PrimeChartNormalization
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory MonObj
open Submission.Lib.CurvePicard Submission.Lib.CurvePicardDiagonal Submission.Lib.GeometricDivisors
open Submission.Lib.ModularCuspChart Submission.Lib.PointedAlbanese Submission.Lib.PrimeChartGenericFiber
noncomputable section
local instance : IsLocallyNoetherian base := by
  have := Submission.Lib.PrimeChartNormalization.baseRing_isDiscreteValuationRing
  exact inferInstanceAs (IsLocallyNoetherian (Spec (.of BaseRing)))
local instance : IsIntegral base := inferInstanceAs (IsIntegral (Spec (.of BaseRing)))
attribute [local instance] PicardBaseChange.pbIntegral PicardBaseChange.pbProper PicardBaseChange.pbSmooth
variable (C : Over base) [SmoothOfRelativeDimension 1 C.hom] [IsProper C.hom]
    [GeometricallyIntegral C.hom] (c : Section C)
theorem model_of_picard_scheme (P : Over base) (hs : Smooth P.hom) (hsep : IsSeparated P.hom)
    (r : (RelativePicard.functor c ⋙ forget _).RepresentableBy P) :
    ∃ (J : AbelianScheme base)
      (a : (Over.pullback genericInclusion).obj C ⟶ (baseChange genericInclusion J).group.X),
      pullSection genericInclusion c ≫ a = η[_] ∧ Function.Surjective (value (baseChange genericInclusion J) a) ∧
      ∀ D ∈ relations (baseChange genericInclusion J) a, IsPrincipal D := by
  let := GrpObj.ofRepresentableBy P (RelativePicard.functor c) r
  let G : Grp (Over base) := ⟨P⟩
  let e : yonedaGrp.obj G ≅ RelativePicard.functor c := yonedaGrpObjIsoOfRepresentableBy P _ r
  obtain ⟨V, v, hv, hp, hc⟩ := cover_of_represents c G e hsep
  obtain ⟨L, hL⟩ := exists_abelClass (pullSection genericInclusion c)
  exact model_of_representation C c G hs hsep e (yonedaGroupPullbackIso genericInclusion G ≪≫
    Functor.isoWhiskerLeft _ e ≪≫ PicardBaseChange.functorIso genericInclusion c) v hv hp hc L hL
end
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
