import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.DivisorRigidity
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.HilbertAbel
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.GlobalDivisorChart
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.HilbertChart.AffineOpen
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open Submission.Lib.CurvePicard Submission.Lib.CurvePicardDiagonal
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
variable {R A T : Type u} [CommRing R] [CommRing A] [CommRing T]
    [Algebra R A] [Algebra R T] {C : Over (Spec (.of R))}
variable (W : AffineOpen C A) (c : Over.mk (𝟙 (Spec (.of R))) ⟶ C)
def AvoidsMark : Prop := ∀ x : Spec (.of A), W.j x ∉ Set.range c.left
theorem mark_off_support [IsSeparated C.hom] (hm : W.AvoidsMark c) {n : ℕ} {b : Fin n → A}
    (p : Point R b T) (y : (affineTest R T).left) :
    (RelativePicard.mark c (affineTest R T)).left y ∉ (W.ideal p).support := by
  intro h
  obtain ⟨z,hz⟩ := W.support_ideal p h
  have he := congrArg (pullback.fst C.hom (affineTest R T).hom) hz
  change (W.intoCurve T ≫ pullback.fst _ _) z = ((RelativePicard.mark c _).left ≫ pullback.fst _ _) y at he
  have hmark : (RelativePicard.mark c (affineTest R T)).left ≫ pullback.fst _ _ =
      (toUnit (affineTest R T) ≫ c).left := by
    change (RelativePicard.mark c (affineTest R T) ≫ fst C (affineTest R T)).left = _
    rw [RelativePicard.mark, lift_fst]
  rw [W.intoCurve_fst,hmark] at he
  exact hm _ ⟨_,he.symm⟩
variable [GeometricallyIntegral C.hom] [SmoothOfRelativeDimension 1 C.hom] [IsProper C.hom]
    [IsNoetherianRing R] [Algebra.FiniteType R A] {a : A} {n : ℕ}
variable (hu : (Polynomial.aeval (R := R) a).toRingHom.FormallyUnramified)
    (hf : (Polynomial.aeval (R := R) a).toRingHom.Flat)
    (d : Picard.Group (C ⊗ C).left) (hd : IsPointClass C d)
omit [GeometricallyIntegral C.hom] [SmoothOfRelativeDimension 1 C.hom] in
theorem lineClass_at_mark (hm : W.AvoidsMark c) (p : Point R (powers a n) T) :
    Picard.pull (RelativePicard.mark c (affineTest R T)).left (W.lineClass hu hf p) = 1 :=
  SectionIdeal.pull_lineClass_off_support _ _ _ (W.mark_off_support c hm p)
end
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.HilbertChart.AffineOpen
