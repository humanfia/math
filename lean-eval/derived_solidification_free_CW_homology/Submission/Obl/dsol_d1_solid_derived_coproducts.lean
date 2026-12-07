import Mathlib
import ChallengeDeps
import Submission.Seed.LeanCondensed.Projects.LightSolid
import Submission.Lib.DerivedCoproducts

/-! Small coproducts in the unbounded derived category of light solid abelian groups. -/

namespace Submission.Obl.dsol_d1_solid_derived_coproducts

open CategoryTheory CategoryTheory.Limits

/-- The exact inclusion into light condensed abelian groups transfers exactness of coproducts. -/
lemma solid_exact_coproducts (J : Type) :
    HasExactColimitsOfShape (Discrete J) LightCondensed.Solid :=
  HasExactColimitsOfShape.domain_of_functor (Discrete J) LightCondensed.isSolid.ι

/-- Exact small coproducts descend to the derived category. -/
lemma solid_derived_coproducts : HasCoproducts.{0} LightCondensed.Solid.DSolid := by
  intro J
  have := solid_exact_coproducts J
  exact Submission.Lib.DerivedCoproducts.derivedCategory_hasCoproducts (C := LightCondensed.Solid) (J := J)

end Submission.Obl.dsol_d1_solid_derived_coproducts

theorem Submission.dsol_d1_solid_derived_coproducts :
    CategoryTheory.Limits.HasCoproducts.{0} LightCondensed.Solid.DSolid :=
  Submission.Obl.dsol_d1_solid_derived_coproducts.solid_derived_coproducts
