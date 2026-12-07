import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodalPicardFunctor
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.BaseChange
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodalPicardFunctor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Opposite
open Submission.Lib.CurvePicard Submission.Lib.GeometricDivisors
open Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.PicardBaseChange
noncomputable section
universe u
variable {S B : Scheme.{u}} (i : B ⟶ S) {C : Over S}
    (c : Over.mk (𝟙 S) ⟶ C) (D : FiberCondition C)
/-- Transport the allowed geometric line classes along the canonical fiber isomorphism. -/
def baseCondition : FiberCondition ((Over.pullback i).obj C) :=
  fun k _ _ t ↦ (D k (t ≫ i)).comap (Picard.pull (fiberIso i C (Over.mk t)).inv)
theorem mem_baseCondition {k : Type u} [Field k] [IsAlgClosed k] (t : Spec (.of k) ⟶ B)
    (L : Picard.Group (C ⊗ (Over.map i).obj (Over.mk t)).left) :
    Picard.pull (fiberIso i C (Over.mk t)).hom L ∈ baseCondition i D k t ↔ L ∈ D k (t ≫ i) := by
  change Picard.pull (fiberIso i C (Over.mk t)).inv (Picard.pull _ L) ∈ D k (t ≫ i) ↔ _
  rw [← Picard.pull_comp_apply, Iso.inv_hom_id, Picard.pull_id_apply]
theorem base_mem (T : Over B) (L : Picard.Group (C ⊗ (Over.map i).obj T).left) :
    Picard.pull (fiberIso i C T).hom L ∈ classes (pullSection i c) (baseCondition i D) T ↔
      L ∈ classes c D ((Over.map i).obj T) := by
  rw [mem_classes, mem_classes]
  have pull_eq {V : Over B} (x : V ⟶ T) :
      Picard.pull (((Over.pullback i).obj C) ◁ x).left (Picard.pull (fiberIso i C T).hom L) =
      Picard.pull (fiberIso i C V).hom (Picard.pull (C ◁ (Over.map i).map x).left L) := by
    rw [← Picard.pull_comp_apply, fiberIso_natural, Picard.pull_comp_apply]
  rw [← Picard.pull_comp_apply, fiberIso_mark]
  apply and_congr_right
  intro _
  constructor
  · intro h k _ _ t a
    obtain ⟨w, rfl, hw⟩ : ∃ w : Spec (.of k) ⟶ T.left, t = (w ≫ T.hom) ≫ i ∧ a.left = w :=
      ⟨a.left, (Category.assoc .. |>.trans a.w).symm, rfl⟩
    let x : Over.mk (w ≫ T.hom) ⟶ T := Over.homMk w
    have ha : a = (Over.map i).map x := Over.OverMorphism.ext hw
    rw [ha, ← mem_baseCondition i D (w ≫ T.hom), ← pull_eq]
    exact h k (w ≫ T.hom) x
  · intro h k _ _ t x
    rw [pull_eq, mem_baseCondition]
    exact h k (t ≫ i) ((Over.map i).map x)
def baseEquiv (T : Over B) :
    classes c D ((Over.map i).obj T) ≃* classes (pullSection i c) (baseCondition i D) T where
  toFun L := ⟨_, (base_mem i c D T L.val).mpr L.property⟩
  invFun L := ⟨Picard.pull (fiberIso i C T).inv L.val, by
    apply (base_mem i c D T _).mp
    rw [← Picard.pull_comp_apply, Iso.hom_inv_id, Picard.pull_id_apply]
    exact L.property⟩
  left_inv L := Subtype.ext (by
    change Picard.pull _ (Picard.pull _ L.val) = _
    rw [← Picard.pull_comp_apply, Iso.inv_hom_id, Picard.pull_id_apply])
  right_inv L := Subtype.ext (by
    change Picard.pull _ (Picard.pull _ L.val) = _
    rw [← Picard.pull_comp_apply, Iso.hom_inv_id, Picard.pull_id_apply])
  map_mul' L M := Subtype.ext (map_mul _ _ _)
def baseFunctorIso : (Over.map i).op ⋙ functor c D ≅ functor (pullSection i c) (baseCondition i D) :=
  NatIso.ofComponents (fun T ↦ (baseEquiv i c D T.unop).toGrpIso) fun g ↦ by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro L
    apply Subtype.ext
    change Picard.pull _ (Picard.pull _ L.val) = Picard.pull _ (Picard.pull _ L.val)
    rw [← Picard.pull_comp_apply, ← Picard.pull_comp_apply, fiberIso_natural]
    rfl
variable [SmoothOfRelativeDimension 1 C.hom] [GeometricallyIntegral C.hom] [IsProper C.hom]
/-- The fiber condition on a smooth curve specializes to the usual relative Jacobian functor. -/
def smoothFunctorIso :
    functor c (fun _ _ _ t ↦ degreeZeroClasses C t) ≅ RelativePicard.functor c :=
  NatIso.ofComponents (fun T ↦
    (MulEquiv.subgroupCongr (show classes c _ T.unop = RelativePicard.classes c T.unop from
      SetLike.ext fun L ↦ mem_classes c _ L)).toGrpIso) fun _ ↦ rfl
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodalPicardFunctor
