import Mathlib
import ChallengeDeps
import Submission.Obl.dsol_d1_partial_domain_triangulated.PartialAdjoint
set_option linter.unusedVariables false

/-!
# `Submission.dsol_d1_partial_domain_triangulated`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.dsol_d1_partial_domain_triangulated`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/dsol_d1_partial_domain_triangulated/`
belong to this obligation.

The statement is an instance of the general fact
`Submission.Obl.dsol_d1_partial_domain_triangulated.leftAdjointObjIsDefined_isTriangulated`
(in `Submission/Obl/dsol_d1_partial_domain_triangulated/PartialAdjoint.lean`): for any
triangulated functor `F` between pretriangulated categories, the domain of definition of
the partial left adjoint of `F` is a triangulated subcategory. Here `F` is the derived
inclusion `isSolid.ι.mapDerivedCategory`, which is triangulated by Mathlib.
-/

theorem Submission.dsol_d1_partial_domain_triangulated : CategoryTheory.ObjectProperty.IsTriangulated (CategoryTheory.Functor.leftAdjointObjIsDefined LightCondensed.Solid.derivedInclusion) :=
  Submission.Obl.dsol_d1_partial_domain_triangulated.leftAdjointObjIsDefined_isTriangulated _
