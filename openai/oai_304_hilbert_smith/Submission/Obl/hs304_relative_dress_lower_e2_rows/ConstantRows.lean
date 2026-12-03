/- Adapted from this LOT tree, obligation o094, session x0425,
commit cdba01f93eacaa382271890191555ff68638bc42, Submission/Obl/hs304_relative_dress_fiber_model/ConstantRows.lean.
This helper was shared before gate acceptance and is checked as part of o152.
The original file and its provenance comments are retained below. -/

import Submission.Obl.hs304_relative_dress_lower_e2_rows.RowSpaces
import Submission.Obl.hs304_relative_dress_lower_e2_rows.HomologyTools

namespace Submission.Obl.hs304_relative_dress_lower_e2_rows

open CategoryTheory CategoryTheory.Limits ContinuousMap

noncomputable section

variable {A E B : Type} [TopologicalSpace A] [TopologicalSpace E] [TopologicalSpace B]

/-- A vertex-independent version of the constant-projection mapping space. -/
abbrev ConstantRowSpace (p : C(E, B)) (A : Type) [TopologicalSpace A] :=
  {f : C(A, E) // ∀ x y, p (f x) = p (f y)}

/-- Pointed and vertex-independent constant-projection predicates give
the same compact-open subspace. -/
def constantRowHomeomorph (p : C(E, B)) (a₀ : A) :
    ConstantRowSpace p A ≃ₜ RowSpace p a₀ where
  toFun f := ⟨f.val, fun a => f.property a a₀⟩
  invFun f := ⟨f.val, fun x y => (f.property x).trans (f.property y).symm⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

/-- Evaluation equivalence for the vertex-independent row-space predicate. -/
def constantRowHomotopyEquiv [LocallyCompactSpace A] (p : C(E, B)) (a₀ : A)
    (h : (ContinuousMap.id A).Homotopy (ContinuousMap.const A a₀)) :
    ConstantRowSpace p A ≃ₕ E :=
  (constantRowHomeomorph p a₀).toHomotopyEquiv.trans (rowHomotopyEquiv p a₀ h)

/-- The common value of the projection, evaluated at any chosen point. -/
def constantRowProjection (p : C(E, B)) (a₀ : A) : C(ConstantRowSpace p A, B) :=
  p.comp ⟨fun f => f.val a₀, (continuous_eval_const a₀).comp continuous_subtype_val⟩

/-- The common-value projection is independent of its evaluation point. -/
theorem constantRowProjection_eq (p : C(E, B)) (a₀ a₁ : A) :
    constantRowProjection p a₀ = constantRowProjection p a₁ := by
  ext f
  exact f.property a₀ a₁

universe v u

/-- The exact common-value row projection induces an isomorphism on
singular homology when the original map does. -/
theorem constantRowProjection_homology_isIso
    {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{0} C]
    [CategoryWithHomology C] [LocallyCompactSpace A] (M : C) (q : ℕ)
    (p : C(E, B)) (a₀ : A)
    (h : (ContinuousMap.id A).Homotopy (ContinuousMap.const A a₀))
    [IsIso (((AlgebraicTopology.singularHomologyFunctor C q).obj M).map (TopCat.ofHom p))] :
    IsIso (((AlgebraicTopology.singularHomologyFunctor C q).obj M).map
      (TopCat.ofHom (constantRowProjection p a₀))) := by
  let F := (AlgebraicTopology.singularHomologyFunctor C q).obj M
  have : IsIso (F.map (TopCat.ofHom (constantRowHomotopyEquiv p a₀ h).toFun)) :=
    singularHomology_isIso_of_homotopyEquiv M q (constantRowHomotopyEquiv p a₀ h)
  change IsIso (F.map (TopCat.ofHom (constantRowHomotopyEquiv p a₀ h).toFun ≫
    TopCat.ofHom p))
  rw [F.map_comp]
  infer_instance

end

end Submission.Obl.hs304_relative_dress_lower_e2_rows
