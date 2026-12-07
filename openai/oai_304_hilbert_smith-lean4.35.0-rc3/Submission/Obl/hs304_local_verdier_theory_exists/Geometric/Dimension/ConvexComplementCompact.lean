-- Adapted from this LOT tree, o164, session x0609, commit
-- 69b94def4bc4841bd0b7bc76e344a2890dfa93c6,
-- Submission/Obl/hs304_compact_source_duality/Dimension/ConvexComplementCompact.lean.
-- Original source attributions are retained below.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension.CompactConvex
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension.RelativeCompactSupport
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension.BallBoundary
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension.OpenConstantCompact

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SheafCharacters

noncomputable section

local instance convexComplementCompactChoice (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X

attribute [local instance] unitBallCompact

variable [HasDerivedCategory (ModuleCat.{0} ℝ)]

/-- The actual compact cohomology of an open part of a closed ball vanishes
if its closed complement is nonempty and convex in the ambient Euclidean
space. This applies to the thin boundary caps of o208/x0748's BoundaryCaps. -/
theorem constantCompactCohomology_isZero_of_convex_complement
    (n : ℕ) (U : Opens (unitBallTop n))
    (hc : Convex ℝ ((Subtype.val : unitBallTop n → Hemisphere.E n) ''
      (U : Set (unitBallTop n))ᶜ))
    (hne : ((U : Set (unitBallTop n))ᶜ).Nonempty) (q : ℤ) :
    IsZero (compactDerivedSectionCohomology (⊤ : Opens (TopCat.of U))
      ((DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of U)) 0).obj
        (locallyConstantModuleSheaf ℝ (TopCat.of U))) q) := by
  let C := (U : Set (unitBallTop n))ᶜ
  have hC : IsClosed C := U.isOpen.isClosed_compl
  have hS : IsCompact ((Subtype.val : unitBallTop n → Hemisphere.E n) '' C) :=
    hC.isCompact.image continuous_subtype_val
  have hCp : _root_.IsPreconnected C := IsInducing.subtypeVal.isPreconnected_image.mp
    hc.isPreconnected
  let e := (IsEmbedding.subtypeVal (p := fun x : Hemisphere.E n => x ∈ Metric.closedBall 0 1)).homeomorphImage C
  have hCacy (k : ℤ) (hk : 0 < k) : IsZero ((H k (unitBallTop n)).obj (L C)) := by
    have hz := compact_convex_cohomology_isZero_of_equiv (EuclideanSpace.equiv (Fin n) ℝ)
      ((Subtype.val : unitBallTop n → Hemisphere.E n) '' C) hS hc k hk
    exact hz.of_iso (closedSubsetCohomologyIso C hC k ≪≫
      (locallyConstantCohomologyHomeoIso e k).symm)
  exact compactConstant_cohomology_isZero U (unitBall_preconnected n) hCp
    ⟨hne.choose, hne.choose_spec⟩
    (fun k hk => closedBall_cohomology_isZero n 0 1 k hk) hCacy q

/-- The same vanishing holds for the actual ambient constant coefficient
object on that open, by the actual derived open-restriction comparison. -/
theorem ambientBallConstantCompactCohomology_isZero_of_convex_complement
    (n : ℕ) (U : Opens (unitBallTop n))
    (hc : Convex ℝ ((Subtype.val : unitBallTop n → Hemisphere.E n) ''
      (U : Set (unitBallTop n))ᶜ))
    (hne : ((U : Set (unitBallTop n))ᶜ).Nonempty) (q : ℤ) :
    IsZero (compactDerivedSectionCohomology U
      ((DerivedCategory.Plus.singleFunctor (RealSheaf (unitBallTop n)) 0).obj
        (locallyConstantModuleSheaf ℝ (unitBallTop n))) q) :=
  (constantCompactCohomology_isZero_of_convex_complement n U hc hne q).of_iso
    (ambientConstantCompactCohomologyOpenIso U q)

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension
