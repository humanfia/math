import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.FiberPullback
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite MonObj
open Submission.Lib.CurvePicard Submission.Lib.GeometricDivisors
noncomputable section
universe u
namespace PicardBaseChange
variable {S B : Scheme.{u}} (i : B ⟶ S) {C : Over S}
    [SmoothOfRelativeDimension 1 C.hom] [GeometricallyIntegral C.hom] [IsProper C.hom]
    [IsIntegral S] [IsLocallyNoetherian S] (c : Over.mk (𝟙 S) ⟶ C)
attribute [local instance] pbIntegral pbSmooth pbProper
omit [SmoothOfRelativeDimension 1 C.hom] [GeometricallyIntegral C.hom] [IsProper C.hom]
  [IsIntegral S] [IsLocallyNoetherian S] in
private theorem pull_natural {T U : Over B} (x : T ⟶ U) (l : Picard.Group (C ⊗ (Over.map i).obj U).left) :
    Picard.pull (((Over.pullback i).obj C) ◁ x).left (Picard.pull (fiberIso i C U).hom l) =
    Picard.pull (fiberIso i C T).hom (Picard.pull (C ◁ (Over.map i).map x).left l) := by
  rw [← Picard.pull_comp_apply, fiberIso_natural, Picard.pull_comp_apply]
theorem restrict_mem (T : Over B) (l : Picard.Group (C ⊗ (Over.map i).obj T).left) :
    Picard.pull (fiberIso i C T).hom l ∈ RelativePicard.classes (pullSection i c) T ↔
    l ∈ RelativePicard.classes c ((Over.map i).obj T) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rw [← fiberIso_mark i C c T, Picard.pull_comp_apply]
      exact h.1
    · intro k _ _ t a
      obtain ⟨w, rfl, hw⟩ : ∃ w : Spec (.of k) ⟶ T.left, t = (w ≫ T.hom) ≫ i ∧ a.left = w :=
        ⟨a.left, (Category.assoc .. |>.trans a.w).symm, rfl⟩
      let x : Over.mk (w ≫ T.hom) ⟶ T := Over.homMk w
      have ha : a = (Over.map i).map x := Over.OverMorphism.ext hw
      rw [ha, ← pull_degreeZero_iff i C c (w ≫ T.hom), ← pull_natural]
      exact h.2 k (w ≫ T.hom) x
  · intro h
    refine ⟨?_, ?_⟩
    · rw [← Picard.pull_comp_apply, fiberIso_mark]
      exact h.1
    · intro k _ _ t x
      rw [pull_natural, pull_degreeZero_iff i C c]
      exact h.2 k (t ≫ i) ((Over.map i).map x)
def restrictEquiv (T : Over B) :
    RelativePicard.classes c ((Over.map i).obj T) ≃* RelativePicard.classes (pullSection i c) T where
  toFun l := ⟨Picard.pull (fiberIso i C T).hom l.val, (restrict_mem i c T l.val).mpr l.property⟩
  invFun l := ⟨Picard.pull (fiberIso i C T).inv l.val, by
    apply (restrict_mem i c T _).mp
    rw [← Picard.pull_comp_apply, Iso.hom_inv_id, Picard.pull_id_apply]
    exact l.property⟩
  left_inv l := Subtype.ext (by
    change Picard.pull _ (Picard.pull _ l.val) = l.val
    rw [← Picard.pull_comp_apply, Iso.inv_hom_id, Picard.pull_id_apply])
  right_inv l := Subtype.ext (by
    change Picard.pull _ (Picard.pull _ l.val) = l.val
    rw [← Picard.pull_comp_apply, Iso.hom_inv_id, Picard.pull_id_apply])
  map_mul' l m := Subtype.ext (map_mul _ _ _)
def functorIso : (Over.map i).op ⋙ RelativePicard.functor c ≅ RelativePicard.functor (pullSection i c) :=
  NatIso.ofComponents (fun T => (restrictEquiv i c T.unop).toGrpIso) fun x => by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro l
    apply Subtype.ext
    exact (pull_natural i x.unop l.val).symm
end PicardBaseChange
end
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
