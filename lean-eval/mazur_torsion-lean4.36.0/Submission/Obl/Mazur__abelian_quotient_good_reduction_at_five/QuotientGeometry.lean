import Submission.Obl.Mazur__abelian_quotient_good_reduction_at_five.FlatClosure
import Submission.Obl.Mazur__abelian_quotient_good_reduction_at_five.QuotientComparison
namespace Submission.Obl.Mazur__abelian_quotient_good_reduction_at_five
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open Submission.Lib.PointedAlbanese
universe u
theorem geometricallyConnected_of_surj {S : Scheme.{u}} {X Y : Over S}
    (p : X ⟶ Y) [Surjective p.left] [GeometricallyConnected X.hom] :
    GeometricallyConnected Y.hom := by
  constructor
  rw [geometrically_iff_of_isClosedUnderIsomorphisms]
  intro K _ t
  let v := ((Over.pullback t).map p).left
  have : Surjective v := MorphismProperty.overPullbackMap t p ‹Surjective p.left›
  have : ConnectedSpace ((Over.pullback t).obj X).left :=
    GeometricallyConnected.geometrically_connectedSpace _ _ _ (.of_hasPullback _ _)
  exact v.surjective.connectedSpace v.continuous
/-- A flat group scheme of locally finite presentation with geometrically
reduced fibers is smooth. -/
theorem smooth_of_flat_geometricallyReduced_group {S : Scheme.{u}} (A : Grp (Over S))
    [Flat A.X.hom] [LocallyOfFinitePresentation A.X.hom] [GeometricallyReduced A.X.hom] :
    Smooth A.X.hom := by
  apply Smooth.of_smooth_fiberToSpecResidueField
  intro s
  let t := S.fromSpecResidueField s
  have : LocallyOfFiniteType A.X.hom := inferInstance
  let f := A.X.hom.fiberToSpecResidueField s
  have : LocallyOfFiniteType f := inferInstanceAs (LocallyOfFiniteType (pullback.snd A.X.hom t))
  have : GeometricallyReduced f := inferInstanceAs (GeometricallyReduced (pullback.snd A.X.hom t))
  let gr : GrpObj (Over.mk f) := ((Over.pullback t).mapGrp.obj A).grp
  exact @smooth_of_grpObj (S.residueField s) _ _ f ‹LocallyOfFiniteType f› gr ‹GeometricallyReduced f›
end Submission.Obl.Mazur__abelian_quotient_good_reduction_at_five
