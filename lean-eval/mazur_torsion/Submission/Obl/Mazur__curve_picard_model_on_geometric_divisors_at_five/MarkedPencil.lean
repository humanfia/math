import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.FinitePencilCharts
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.PencilCoordinates
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.FrameSections
open AlgebraicGeometry CategoryTheory
open Submission.Lib.PrimeChartCompactification.ProjectiveLine
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
noncomputable section
variable {R : Type u} [CommRing R] {X : Scheme.{u}} {p : X ⟶ Spec (.of R)}
def PencilCover.swap (P : PencilCover p) : PencilCover p where
  l := P.r
  r := P.l
  cover := (sup_comm ..).trans P.cover
  left_basic := (inf_comm ..).trans P.right_basic
  right_basic := (inf_comm ..).trans P.left_basic
  reciprocal := by
    have h (W : X.Opens) (hl : W ≤ P.l.U) (hr : W ≤ P.r.U) (hw : W = P.l.U ⊓ P.r.U) :
        X.presheaf.map (homOfLE hl).op P.l.a * X.presheaf.map (homOfLE hr).op P.r.a = 1 := by
      subst W
      exact P.reciprocal
    rw [mul_comm]
    exact h _ inf_le_right inf_le_left (inf_comm ..)
theorem exists_cover_with_left [IsNoetherianRing R] (q : X ⟶ Proj (grading R))
    [IsFinite q] [Flat q] (h : q ≫ structureMap R = p) :
    ∃ P : PencilCover p, P.l.U = q ⁻¹ᵁ PencilCoordinates.L₁ R := by
  subst p
  exact ⟨(coverOfFiniteFlat q).swap,rfl⟩
end
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.FrameSections
