import Submission.Lib.CurvePicard.CurvePoints
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
namespace Submission.Lib.CurvePicard
open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite
universe u
noncomputable section
namespace RelativePicard
variable {S : Scheme.{u}} {C : Over S} (c : Over.mk (𝟙 S) ⟶ C)
def mark (T : Over S) : T ⟶ C ⊗ T := lift (toUnit T ≫ c) (𝟙 _)
theorem mark_natural {T U : Over S} (g : T ⟶ U) :
    mark c T ≫ C ◁ g = g ≫ mark c U := by
  ext <;> simp [mark]
variable [GeometricallyIntegral C.hom] [SmoothOfRelativeDimension 1 C.hom] [IsProper C.hom]
/-- Rigidified line bundle classes with degree zero on every geometric fiber. -/
def classes (T : Over S) : Subgroup (Picard.Group (C ⊗ T).left) where
  carrier := {a | Picard.pull (mark c T).left a = 1 ∧
    ∀ (k : Type u) [Field k] [IsAlgClosed k] (t : Spec (.of k) ⟶ S) (x : Over.mk t ⟶ T),
      Picard.pull (C ◁ x).left a ∈ degreeZeroClasses C t}
  one_mem' := ⟨map_one _, fun _ _ _ _ _ => by rw [map_one]; exact Subgroup.one_mem _⟩
  mul_mem' {a b} ha hb := ⟨by rw [map_mul, ha.1, hb.1]; exact mul_one (1 : Picard.Group T.left), fun k _ _ t x => by
    rw [map_mul]; exact Subgroup.mul_mem _ (ha.2 k t x) (hb.2 k t x)⟩
  inv_mem' {a} ha := ⟨by rw [map_inv, ha.1, inv_one], fun k _ _ t x => by
    rw [map_inv]; exact Subgroup.inv_mem _ (ha.2 k t x)⟩
def pull {T U : Over S} (g : T ⟶ U) : classes c U →* classes c T where
  toFun a := ⟨Picard.pull (C ◁ g).left a.val, by
    constructor
    · rw [← Picard.pull_comp_apply, ← Over.comp_left, mark_natural, Over.comp_left,
        Picard.pull_comp_apply, a.property.1, map_one]
    · intro k _ _ t x
      rw [← Picard.pull_comp_apply, ← Over.comp_left, ← MonoidalCategory.whiskerLeft_comp]
      exact a.property.2 k t (x ≫ g)⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul _ _ _)
/-- The Picard group is written multiplicatively, with tensor product of
line bundles as the group operation. -/
def functor : (Over S)ᵒᵖ ⥤ GrpCat.{u} where
  obj T := GrpCat.of (classes c T.unop)
  map f := GrpCat.ofHom (pull c f.unop)
  map_id T := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro a
    apply Subtype.ext
    change Picard.pull (C ◁ 𝟙 T.unop).left a.val = a.val
    rw [MonoidalCategory.whiskerLeft_id, Over.id_left, Picard.pull_id_apply]
  map_comp f g := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro a
    apply Subtype.ext
    change Picard.pull (C ◁ (g.unop ≫ f.unop)).left a.val = _
    rw [MonoidalCategory.whiskerLeft_comp, Over.comp_left, Picard.pull_comp_apply]
    rfl
/-- At a geometric point each relative class is represented by a genuine
degree-zero divisor. -/
theorem exists_divisor {k : Type u} [Field k] [IsAlgClosed k] (t : Spec (.of k) ⟶ S)
    (a : classes c (Over.mk t)) :
    ∃ D : degreeZeroAt C t, fiberClass C t (.ofAdd D.val) = a.val := by
  have h := a.property.2 k t (𝟙 _)
  rw [MonoidalCategory.whiskerLeft_id, Over.id_left, Picard.pull_id_apply] at h
  obtain ⟨d, hd, he⟩ := h
  exact ⟨⟨d.toAdd, hd⟩, he⟩
end RelativePicard
end
end Submission.Lib.CurvePicard
