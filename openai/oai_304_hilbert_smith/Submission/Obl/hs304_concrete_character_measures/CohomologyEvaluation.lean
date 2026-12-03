import Submission.Obl.hs304_concrete_character_measures.CohomologyGhosts
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.Algebra.Ring.Pi

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_concrete_character_measures

open CategoryTheory CategoryTheory.Limits

noncomputable section

/-- An additive functor acts on the actual endomorphism RING. -/
def additiveEndRingHom {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] (F : C ⥤ D) [F.Additive] (A : C) :
    End A →+* End (F.obj A) where
  toFun := F.mapEnd A
  map_one' := (F.mapEnd A).map_one
  map_mul' := (F.mapEnd A).map_mul
  map_zero' := F.map_zero A A
  map_add' f g := F.map_add

universe w v u
variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- Evaluate an endomorphism on ALL cohomology objects simultaneously. -/
def cohomologyEndEvaluation (A : DerivedCategory.Plus C) :
    End A →+* ∀ q : ℤ, End ((DerivedCategory.Plus.homologyFunctor C q).obj A) :=
  RingHom.pi (fun q => additiveEndRingHom (DerivedCategory.Plus.homologyFunctor C q) A)

/-- On every bounded derived object the actual all-cohomology evaluation
has a pointwise nil kernel, exactly as required by evaluated-projector lifting. -/
theorem cohomologyEndEvaluation_nil_kernel (A : DerivedCategory.Plus C) (a b : ℤ)
    (hA : ∀ q : ℤ, q < a ∨ b < q →
      IsZero ((DerivedCategory.Plus.homologyFunctor C q).obj A)) :
    ∀ f : End A, cohomologyEndEvaluation A f = 0 → IsNilpotent f := by
  intro f hf
  apply plus_ghost_isNilpotent A a b hA f
  intro q
  have hq := congrFun hf q
  exact congrArg End.asHom hq

end
end Submission.Obl.hs304_concrete_character_measures
