import Submission.Lib.SmoothCurveExtension.CurveExtension
import Submission.Lib.SmoothCurveExtension.CurveStalk
import Submission.Lib.GroupHomExtension.Descent
import Mathlib.AlgebraicGeometry.Geometrically.Integral
namespace Submission.Obl.Mazur__prime_chart_generic_albanese_factor
open AlgebraicGeometry CategoryTheory Limits
universe u
/-- A section keeps the open nonempty on the field fiber. The resulting dense open
has valuative complement, so all maps to a proper scheme extend uniquely. -/
theorem generic_restriction_bijective {S : Scheme.{u}} {K : Type u} [Field K] [PerfectField K]
    (s : Spec (.of K) ⟶ S) {U C : Over S} (j : U ⟶ C) (c : Over.mk (𝟙 S) ⟶ U)
    [IsOpenImmersion j.left] [SmoothOfRelativeDimension 1 C.hom] [GeometricallyIntegral C.hom]
    (B : Over (Spec (.of K))) [IsProper B.hom] :
    Function.Bijective (fun g : (Over.pullback s).obj C ⟶ B => (Over.pullback s).map j ≫ g) := by
  let F := Over.pullback s
  have : SmoothOfRelativeDimension 1 (F.obj C).hom :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.snd C.hom s))
  have : IsIntegral (F.obj C).left :=
    GeometricallyIntegral.geometrically_isIntegral s _ _
      (IsPullback.of_hasPullback C.hom s)
  have : IsOpenImmersion (F.map j).left := MorphismProperty.of_isPullback
    (Lib.GroupHomExtension.base_change_square s j).flip (inferInstance : IsOpenImmersion j.left)
  let t : Over.mk (𝟙 (Spec (.of K))) ⟶ F.obj U := Functor.LaxMonoidal.ε F ≫ F.map c
  have : IsDominant (F.map j).left :=
    ⟨(F.map j).left.isOpenEmbedding.isOpen_range.dense
      ⟨_, t.left (IsLocalRing.closedPoint K), rfl⟩⟩
  exact Lib.SmoothCurveExtension.restrict_bijective_of_valuationRing (F.map j) fun x _ =>
    Lib.SmoothCurveExtension.valuationRing_stalk_of_smooth_curve (F.obj C).hom x
end Submission.Obl.Mazur__prime_chart_generic_albanese_factor
