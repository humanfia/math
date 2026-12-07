import Mathlib
import ChallengeDeps
import Submission.Obl.dsol_d1_free_profinite_corepresentable
import Submission.Obl.dsol_d1_partial_domain_triangulated
import Submission.Obl.dsol_d1_solid_derived_coproducts
import Submission.Obl.dsol_d1_ambient_derived_generation

/-!
# Existence of derived solidification

The partial left adjoint is defined on the free profinite generators. Its
triangulated and coproduct closure, together with generation of the ambient
unbounded derived category, shows that it is defined everywhere.
-/

namespace Submission.Obl.dsol_d1_derived_left_adjoint

open CategoryTheory Limits

universe v₁ v₂ u₁ u₂

/-- Corepresentability of the restricted coyoneda functor is invariant under
isomorphisms of its parameter. -/
lemma partialDomain_isoClosed {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] (F : D ⥤ C) :
    F.leftAdjointObjIsDefined.IsClosedUnderIsomorphisms where
  of_iso {X Y} e hX := by
    have : (F ⋙ coyoneda.obj (Opposite.op X)).IsCorepresentable := hX
    exact corepresentable_of_natIso _
      (Functor.isoWhiskerLeft F (coyoneda.mapIso e.symm.op))

/-- The existing partial-adjoint colimit construction applies to coproducts
once the target has them. -/
lemma partialDomain_coproductClosed {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] (F : D ⥤ C) (J : Type)
    [HasCoproductsOfShape J D] :
    F.leftAdjointObjIsDefined.IsClosedUnderColimitsOfShape (Discrete J) := by
  have := partialDomain_isoClosed F
  apply ObjectProperty.IsClosedUnderColimitsOfShape.mk'
  rintro _ ⟨R, hR⟩
  exact Functor.leftAdjointObjIsDefined_colimit R hR

end Submission.Obl.dsol_d1_derived_left_adjoint

open CategoryTheory in
theorem Submission.dsol_d1_derived_left_adjoint :
    LightCondensed.Solid.derivedInclusion.IsRightAdjoint := by
  let P := LightCondensed.Solid.derivedInclusion.leftAdjointObjIsDefined
  have : P.IsClosedUnderIsomorphisms :=
    Submission.Obl.dsol_d1_derived_left_adjoint.partialDomain_isoClosed _
  have : P.IsTriangulated := Submission.dsol_d1_partial_domain_triangulated
  have : Limits.HasCoproducts.{0} LightCondensed.Solid.DSolid :=
    Submission.dsol_d1_solid_derived_coproducts
  apply Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
  exact Submission.dsol_d1_ambient_derived_generation P inferInstance inferInstance
    (fun J ↦ Submission.Obl.dsol_d1_derived_left_adjoint.partialDomain_coproductClosed _ J)
    Submission.dsol_d1_free_profinite_corepresentable
