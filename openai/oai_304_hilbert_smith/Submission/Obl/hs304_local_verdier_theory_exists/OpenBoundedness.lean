-- Adapted from this LOT tree, o180, session x0660, commit
-- 14b55e2317c5203dac93e6e253d5756baf8bd198,
-- Submission/Obl/hs304_local_verdier_construction/OpenBoundedness.lean.
import Submission.Obl.hs304_local_verdier_theory_exists.BoundedDevissage
import Submission.Obl.hs304_compact_source_bounded.BoundedClosure
import Submission.Lib.HS304CompactSourceFunctors.OpenRestriction

/-! Exact open restriction preserves the bounded local ambient category. -/

set_option autoImplicit false

namespace Submission.Obl.hs304_local_verdier_theory_exists

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt
open Submission.Obl.hs304_compact_source_bounded

noncomputable section

local instance openBoundDerivedChoice (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X

local instance openBoundAdditive {X U : TestSpace} (i : C(U.top, X.top))
    (hi : Topology.IsOpenEmbedding i) :
    (openSheafRestriction i hi).Additive := openRestrictionAdditive i hi

local instance openBoundExact {X U : TestSpace} (i : C(U.top, X.top))
    (hi : Topology.IsOpenEmbedding i) :
    (openSheafRestriction i hi).PreservesHomology :=
  Submission.Lib.HS304TestTopology.openRestriction_exact ℝ (TopCat.ofHom i) hi

/-- The actual ambient open restriction sends every bounded object to a
bounded object. No compact support in the open region is assumed. -/
theorem openRestriction_boundedAbove (X U : TestSpace)
    (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i) (A : Ambient X.top)
    (hA : boundedAbove X.top A) :
    boundedAbove U.top
      ((Submission.Lib.HS304CompactSourceFunctors.ambientOpenRestriction X U i hi).functor.obj A) := by
  let R := Submission.Lib.HS304CompactSourceFunctors.ambientOpenRestriction X U i hi
  let P : ObjectProperty (Ambient X.top) :=
    (boundedAbove U.top).inverseImage R.functor
  have : P.IsTriangulated := by
    dsimp [P, R, boundedAbove, Submission.Lib.HS304CompactSourceFunctors.ambientOpenRestriction]
    infer_instance
  have : P.IsClosedUnderIsomorphisms := by
    dsimp [P, boundedAbove]
    infer_instance
  have : (boundedAbove U.top).IsClosedUnderIsomorphisms := by
    dsimp [boundedAbove]
    infer_instance
  obtain ⟨b, hb⟩ := hA
  change P A
  apply boundedPlus_mem_of_singles P _ A b hb
  intro F n
  exact (boundedAbove U.top).prop_of_iso
    (Submission.Lib.HS304DerivedSheaves.exactDerivedSingleIso (openSheafRestriction i hi) n F).symm
    ⟨n, inferInstance⟩

/-- Boundedness in the literal cohomology-sheaf formulation survives open restriction. -/
theorem openRestriction_cohomology_bounded (X U : TestSpace)
    (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i) (A : Ambient X.top)
    (hA : ∃ a b : ℤ, ∀ r : ℤ,
      r < a ∨ b < r → IsZero (cohomologySheaf X.top A r)) :
    ∃ a b : ℤ, ∀ r : ℤ, r < a ∨ b < r →
      IsZero (cohomologySheaf U.top
        ((Submission.Lib.HS304CompactSourceFunctors.ambientOpenRestriction X U i hi).functor.obj A) r) := by
  apply cohomology_bounded_of_boundedAbove
  apply openRestriction_boundedAbove X U i hi A
  apply (boundedAbove_iff X.top A).mpr
  obtain ⟨a, b, h⟩ := hA
  exact ⟨b, fun r hr => h r (Or.inr hr)⟩

end
end Submission.Obl.hs304_local_verdier_theory_exists
