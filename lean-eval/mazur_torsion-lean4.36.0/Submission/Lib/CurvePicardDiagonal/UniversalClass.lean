import Submission.Lib.CurvePicardDiagonal.DiagonalIdeal
import Submission.Lib.CurvePicardDiagonal.PointIdeal
namespace Submission.Lib.CurvePicardDiagonal
open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits
open Submission.Lib.CurvePicard Submission.Lib.GeometricDivisors
noncomputable section
universe u
variable {S : Scheme.{u}} [IsIntegral S] [IsLocallyNoetherian S] {C : Over S}
    [SmoothOfRelativeDimension 1 C.hom] [GeometricallyIntegral C.hom] [IsProper C.hom]
    (c : Over.mk (𝟙 _) ⟶ C)
include c in
/-- Compatible local generators of the relative diagonal ideal. -/
theorem exists_diagonalEquations : ∃ E : EffectiveEquations (C ⊗ C).left,
    ∀ y, stalkIdeal (pullback.diagonal C.hom).ker y =
      Ideal.span {(C ⊗ C).left.presheaf.germ _ y (E.mem y) (E.sectionAt y)} := by
  have := SmoothOfRelativeDimension.smooth 1 C.hom
  have := GeometricallyIntegral.isIntegral_of_isLocallyNoetherian C.hom
  have := LocallyOfFiniteType.isLocallyNoetherian C.hom
  have : IsIntegral (C ⊗ C).left := inferInstanceAs (IsIntegral (pullback C.hom C.hom))
  let s := genericPoint S
  let K := S.residueField s
  let t := geometricPoint K ≫ S.fromSpecResidueField s
  let x : Over.mk t ⟶ C := toUnit _ ≫ c
  exact exists_effectiveEquations (X := (C ⊗ C).left) (pullback.diagonal C.hom).ker
    (diagonal_support_proper C t x) (diagonal_hasGeneratorAt C.hom)
include c in
/-- The diagonal line bundle of a pointed smooth proper relative curve.
Its restriction to a fiber over any geometric point x of C has divisor [x]. -/
theorem exists_pointClass : ∃ d : Picard.Group (C ⊗ C).left, IsPointClass C d := by
  have := SmoothOfRelativeDimension.smooth 1 C.hom
  have := GeometricallyIntegral.isIntegral_of_isLocallyNoetherian C.hom
  have := LocallyOfFiniteType.isLocallyNoetherian C.hom
  have : IsIntegral (C ⊗ C).left := inferInstanceAs (IsIntegral (pullback C.hom C.hom))
  obtain ⟨E, hE⟩ := exists_diagonalEquations c
  exact ⟨E.lineClass, pointClass_of_equations C E hE⟩
/-- Over an arbitrary integral locally noetherian base there is a rigidified
relative class on the square with fiber [x] minus the marked point. -/
theorem exists_normalizedDiagonal :
    ∃ L : RelativePicard.classes c C,
      ∀ (k : Type u) [Field k] [IsAlgClosed k] (t : Spec (.of k) ⟶ S) (x : Over.mk t ⟶ C),
        Picard.pull (C ◁ x).left L.val = fiberClass C t
          (.ofAdd (Finsupp.single x 1 - Finsupp.single (toUnit _ ≫ c) 1)) := by
  obtain ⟨d, hd⟩ := exists_pointClass c
  exact normalized_pointClass c d hd
theorem exists_abelClass {K : Type u} [Field K] {X : Over (Spec (.of K))}
    [SmoothOfRelativeDimension 1 X.hom] [GeometricallyIntegral X.hom] [IsProper X.hom]
    (p : Over.mk (𝟙 _) ⟶ X) : ∃ L : RelativePicard.classes p X, IsAbelClass p L := by
  obtain ⟨d, hd⟩ := exists_pointClass p
  exact exists_abelClass_of_pointClass p d hd
end
end Submission.Lib.CurvePicardDiagonal
