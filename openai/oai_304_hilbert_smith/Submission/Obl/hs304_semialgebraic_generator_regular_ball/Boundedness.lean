import Submission.Lib.HS304SphereWittInputs
import Submission.Obl.hs304_compact_source_bounded

set_option autoImplicit false

namespace Submission.Obl.hs304_semialgebraic_generator_regular_ball

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs

noncomputable section

local instance (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X

local instance {X U : TestSpace} (i : C(U.top, X.top))
    (hi : Topology.IsOpenEmbedding i) : (openSheafRestriction i hi).Additive :=
  openRestrictionAdditive i hi

/-- Forgetting the graph condition makes a semialgebraic generator an actual
compact-source test object. -/
theorem semialgebraicGenerator_mem_testObjects (d : ℕ)
    (A : Ambient (TestSpace.sphere d).top) (hA : semialgebraicGenerators d A) :
    testObjects (TestSpace.sphere d).top A := by
  apply ObjectProperty.le_triangEnvelope (generators (TestSpace.sphere d).top)
  rcases hA with hA | ⟨N, K, hK, f, hgraph, e⟩
  · exact Or.inl hA
  · exact Or.inr ⟨N, K, hK, f, e⟩

/-- Boundedness of each generator is already global and needs no regularity
or semialgebraic geometry. -/
theorem semialgebraicGenerator_bounded (d : ℕ)
    (A : Ambient (TestSpace.sphere d).top) (hA : semialgebraicGenerators d A) :
    ∃ a b : ℤ, ∀ r : ℤ, r < a ∨ b < r →
      IsZero (cohomologySheaf (TestSpace.sphere d).top A r) :=
  Submission.hs304_compact_source_bounded (TestSpace.sphere d)
    ⟨A, semialgebraicGenerator_mem_testObjects d A hA⟩

/-- The global cohomological bound survives restriction to any open chart. -/
theorem semialgebraicGenerator_restriction_bounded (d : ℕ)
    (A : Ambient (TestSpace.sphere d).top) (hA : semialgebraicGenerators d A)
    (U : TestSpace) (i : C(U.top, (TestSpace.sphere d).top))
    (hi : Topology.IsOpenEmbedding i) :
    ∃ a b : ℤ, ∀ r : ℤ, r < a ∨ b < r →
      IsZero ((openSheafRestriction i hi).obj
        (cohomologySheaf (TestSpace.sphere d).top A r)) := by
  obtain ⟨a, b, h⟩ := semialgebraicGenerator_bounded d A hA
  exact ⟨a, b, fun r hr => (openSheafRestriction i hi).map_isZero (h r hr)⟩

end
end Submission.Obl.hs304_semialgebraic_generator_regular_ball
