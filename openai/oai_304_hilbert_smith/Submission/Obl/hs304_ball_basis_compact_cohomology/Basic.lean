import Submission.Lib.HS304SheafWitt
import Mathlib.CategoryTheory.Adjunction.Whiskering

set_option autoImplicit false

namespace Submission.Obl.hs304_ball_basis_compact_cohomology

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt

noncomputable section

local instance (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X

/-- The free real module presheaf on the open representable. -/
def freeOpenPresheaf (X : TopCat.{0}) : Opens X ⥤ (Opens X)ᵒᵖ ⥤ ModuleCat.{0} ℝ :=
  yoneda ⋙ (Functor.whiskeringRight _ _ _).obj (ModuleCat.free ℝ)

/-- The canonical sheaf of generators supported on an open subset. -/
def freeOpenSheaf (X : TopCat.{0}) : Opens X ⥤ RealSheaf X :=
  freeOpenPresheaf X ⋙ presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat ℝ)

/-- Maps from the canonical free sheaf on `U` are sections over `U`. -/
def freeOpenHomEquiv (X : TopCat.{0}) (U : Opens X) (F : RealSheaf X) :
    ((freeOpenSheaf X).obj U ⟶ F) ≃ F.obj.obj (op U) :=
  ((sheafificationAdjunction (Opens.grothendieckTopology X) (ModuleCat ℝ)).homEquiv
    ((freeOpenPresheaf X).obj U) F).trans
    ((((ModuleCat.adj ℝ).whiskerRight (Opens X)ᵒᵖ).homEquiv (yoneda.obj U) F.obj).trans
      yonedaEquiv)

/-- Small positive-radius balls with closure in the literal open unit ball. -/
def basisProperty (n : ℕ) : ObjectProperty (Opens (TestSpace.closedBall n).top) := fun U =>
  ∃ (c : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r ∧
    Metric.closedBall c r ⊆ Metric.ball 0 1 ∧
    (U : Set (TestSpace.closedBall n).top) =
      (Subtype.val : (TestSpace.closedBall n).top → EuclideanSpace ℝ (Fin n)) ⁻¹'
        Metric.ball c r

abbrev Basis (n : ℕ) := (basisProperty n).FullSubcategory

/-- The exact canonical diagram occurring in the frozen statement. -/
def basisDiagram (n : ℕ) : Basis n ⥤ Ambient (TestSpace.closedBall n).top :=
  (basisProperty n).ι ⋙ freeOpenSheaf (TestSpace.closedBall n).top ⋙
    DerivedCategory.Plus.singleFunctor (RealSheaf (TestSpace.closedBall n).top) 0

/-- The unique map to the specified singleton test space. -/
def toPoint (X : TopCat.{0}) : X ⟶ TestSpace.point.top :=
  TopCat.ofHom ⟨fun _ => ⟨0, Set.mem_singleton 0⟩, continuous_const⟩

/-- The derived compact-support diagram, using compactness of the ambient ball. -/
def compactDiagram (n : ℕ) : Basis n ⥤ Ambient TestSpace.point.top :=
  basisDiagram n ⋙ derivedPush (toPoint (TestSpace.closedBall n).top)

/-- The proposed constant value in degree `n`. -/
def compactValue (n : ℕ) : Ambient TestSpace.point.top :=
  (realConstantComplex TestSpace.point.top)⟦-(n : ℤ)⟧

end
end Submission.Obl.hs304_ball_basis_compact_cohomology
