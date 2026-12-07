-- Adapted from this LOT tree, o164, session x0609, commit
-- 69b94def4bc4841bd0b7bc76e344a2890dfa93c6,
-- Submission/Obl/hs304_compact_source_duality/Dimension/ConvexOpenCompact.lean.
-- Original source attributions are retained below.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension.EuclideanBallCompact
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension.ConvexOpenHomeomorph

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt

noncomputable section

local instance convexOpenCompactChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X

variable [HasDerivedCategory (ModuleCat.{0} ℝ)]

/-- Actual compact-support cohomology of a nonempty bounded convex open
subset of n-dimensional Euclidean space is a scalar line in degree n. -/
def boundedConvexOpenCompactTopIso (n : ℕ) (s : Set (Hemisphere.E n))
    (hs : IsOpen s) (hc : Convex ℝ s) (hb : Bornology.IsBounded s) (hne : s.Nonempty) :
    constantCompactCohomology (TopCat.of s) n ≅ ModuleCat.of ℝ ℝ :=
  compactConstantCohomologyHomeoIso
      (boundedConvexOpenBallHomeomorph s hs hc hb hne).symm n ≪≫
    euclideanBallCompactTopIso n 0 1 (by norm_num)

/-- Every other actual native compact-support cohomology group vanishes. -/
theorem boundedConvexOpenCompactCohomology_isZero (n : ℕ) (s : Set (Hemisphere.E n))
    (hs : IsOpen s) (hc : Convex ℝ s) (hb : Bornology.IsBounded s) (hne : s.Nonempty)
    (q : ℤ) (hqn : q ≠ (n : ℤ)) :
    IsZero (constantCompactCohomology (TopCat.of s) q) :=
  (euclideanBallCompactCohomology_isZero n 0 1 (by norm_num) q hqn).of_iso
    (compactConstantCohomologyHomeoIso
      (boundedConvexOpenBallHomeomorph s hs hc hb hne).symm q)

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension
