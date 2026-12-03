import Submission.Obl.hs304_relative_dress_fiber_model.ModelColumns
import Submission.Obl.hs304_relative_dress_fiber_model.ConeEdge
import Submission.Obl.hs304_relative_dress_fiber_model.CoefficientRow

namespace Submission.Obl.hs304_relative_dress_fiber_model

open CategoryTheory CategoryTheory.Limits HomologicalComplex
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {E B : Type} [TopologicalSpace E] [TopologicalSpace B]

/-- Compose the section-row comparison with the positive cone edge and
constant-fiber normalization. This identifies the actual strict-fiber
homology as the (1,n) term of the relative Dress model. -/
def relativeDress_fiber_edge_of_rowIso (R : Type) [Ring R] [SimplyConnectedSpace B]
    (p : C(E, B)) (hp : HasFullHLP p) (b : B) (n : ℕ) (hn : 0 < n)
    (e : ((homologyFunctor (ModuleCat.{0} R) (ComplexShape.down ℕ) n).mapHomologicalComplex
      (ComplexShape.down ℕ)).obj (DressModel.dress R p) ≅
        (AlgebraicTopology.alternatingFaceMapComplex (ModuleCat.{0} R)).obj
          (CoefficientRow.sectionModules p (ModuleCat.of R R) n)) :
    (((homologyFunctor (ModuleCat.{0} R) (ComplexShape.down ℕ) n).mapHomologicalComplex
      (ComplexShape.down ℕ)).obj (DressModel.relativeDress R p)).homology 1 ≅
        ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} R) n).obj
          (ModuleCat.of R R)).obj (TopCat.of (Fiber p b)) :=
  (homologyFunctor (ModuleCat.{0} R) (ComplexShape.down ℕ) 1).mapIso
    (homotopyCofiber.mapHomologicalComplexObjIso (DressModel.dressProjection R p)
      (homologyFunctor (ModuleCat.{0} R) (ComplexShape.down ℕ) n)) ≪≫
    homotopyCofiber_homologyOneIso
      (((homologyFunctor (ModuleCat.{0} R) (ComplexShape.down ℕ) n).mapHomologicalComplex
        (ComplexShape.down ℕ)).map (DressModel.dressProjection R p))
      (fun s => baseDressColumn_homology_isZero R s n (ne_of_gt hn)) ≪≫
    (homologyFunctor (ModuleCat.{0} R) (ComplexShape.down ℕ) 0).mapIso e ≪≫
    CoefficientRow.homologyZeroIso p hp (ModuleCat.of R R) n b

end
end Submission.Obl.hs304_relative_dress_fiber_model
