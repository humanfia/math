import Submission.Lib.CurvePicard.Abel
namespace Submission.Lib.CurvePicardDiagonal
open AlgebraicGeometry CategoryTheory CartesianMonoidalCategory MonoidalCategory
open Submission.Lib.CurvePicard Submission.Lib.GeometricDivisors Submission.Lib.GeometricDivisorDescent
noncomputable section
universe u
variable {S : Scheme.{u}} (C : Over S) [GeometricallyIntegral C.hom]
    [SmoothOfRelativeDimension 1 C.hom] [IsProper C.hom]
/-- A class on the square whose restriction along each geometric point is
the line class of that single point on the corresponding geometric fiber. -/
def IsPointClass (d : Picard.Group (C ⊗ C).left) : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (t : Spec (.of k) ⟶ S) (x : Over.mk t ⟶ C),
    Picard.pull (C ◁ x).left d = fiberClass C t (.ofAdd (Finsupp.single x 1))
variable {C} (c : Over.mk (𝟙 S) ⟶ C)
/-- Divide first by the fiber at the chosen section, then by the restriction
along the chosen section in the other coordinate. -/
theorem normalized_pointClass (d : Picard.Group (C ⊗ C).left) (hd : IsPointClass C d) :
    ∃ L : RelativePicard.classes c C,
      ∀ (k : Type u) [Field k] [IsAlgClosed k] (t : Spec (.of k) ⟶ S) (x : Over.mk t ⟶ C),
        Picard.pull (C ◁ x).left L.val = fiberClass C t
          (.ofAdd (Finsupp.single x 1 - Finsupp.single (toUnit _ ≫ c) 1)) := by
  let b : C ⟶ C := toUnit C ≫ c
  let m := d / Picard.pull (C ◁ b).left d
  let n := Picard.pull (RelativePicard.mark c C).left m
  let l := m / Picard.pull (snd C C).left n
  have hm (k : Type u) [Field k] [IsAlgClosed k] (t : Spec (.of k) ⟶ S) (x : Over.mk t ⟶ C) :
      Picard.pull (C ◁ x).left m = fiberClass C t
        (.ofAdd (Finsupp.single x 1 - Finsupp.single (toUnit _ ≫ c) 1)) := by
    have hxb : x ≫ b = toUnit _ ≫ c := by simp [b]
    change Picard.pull _ (d / _) = _
    rw [map_div, ← Picard.pull_comp_apply, ← Over.comp_left, ← whiskerLeft_comp, hxb,
      hd k t x, hd k t (toUnit _ ≫ c), ← map_div]
    rfl
  have hl (k : Type u) [Field k] [IsAlgClosed k] (t : Spec (.of k) ⟶ S) (x : Over.mk t ⟶ C) :
      Picard.pull (C ◁ x).left l = fiberClass C t
        (.ofAdd (Finsupp.single x 1 - Finsupp.single (toUnit _ ≫ c) 1)) := by
    have : Subsingleton (Over.mk t).left := inferInstanceAs (Subsingleton (Spec (.of k)))
    change Picard.pull _ (m / _) = _
    rw [map_div, ← Picard.pull_comp_apply, ← Over.comp_left, whiskerLeft_snd, Over.comp_left,
      Picard.pull_comp_apply, Picard.eq_one_of_subsingleton (Picard.pull x.left n), map_one, div_one]
    exact hm k t x
  refine ⟨⟨l, ?_, ?_⟩, hl⟩
  · change Picard.pull _ (m / _) = _
    rw [map_div, ← Picard.pull_comp_apply, ← Over.comp_left,
      show RelativePicard.mark c C ≫ snd C C = 𝟙 _ from lift_snd _ _,
      Over.id_left, Picard.pull_id_apply]
    exact div_self' n
  · intro k _ _ t x
    rw [hl k t x]
    refine ⟨_, ?_, rfl⟩
    change (Finsupp.liftAddHom fun _ : Over.mk t ⟶ C => AddMonoidHom.id ℤ)
      (Finsupp.single x 1 - Finsupp.single (toUnit _ ≫ c) 1) = 0
    rw [map_sub, Finsupp.liftAddHom_apply_single, Finsupp.liftAddHom_apply_single]
    exact sub_self _
theorem exists_abelClass_of_pointClass {K : Type u} [Field K] {X : Over (Spec (.of K))}
    [GeometricallyIntegral X.hom] [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom]
    (p : Over.mk (𝟙 _) ⟶ X) (d : Picard.Group (X ⊗ X).left) (hd : IsPointClass X d) :
    ∃ L : RelativePicard.classes p X, IsAbelClass p L := by
  obtain ⟨L, hL⟩ := normalized_pointClass p d hd
  exact ⟨L, fun x => hL _ (geometricPoint K) x⟩
end
end Submission.Lib.CurvePicardDiagonal
