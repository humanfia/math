-- Adapted from this LOT tree, o164, session x0609, commit
-- 69b94def4bc4841bd0b7bc76e344a2890dfa93c6,
-- Submission/Obl/hs304_compact_source_duality/CompactDual/EuclideanConstant.lean.
-- Original source attributions are retained below.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactDual.ConstantComplex
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension.EuclideanBallCompact
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension.OpenConstantCompact

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SheafCharacters
open Dimension

noncomputable section

local instance euclideanConstantDualChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X

variable [HasDerivedCategory (ModuleCat.{0} ℝ)]

/-- The literal locally constant coefficient sheaf in degree zero. -/
abbrev locallyConstantComplex (X : TopCat.{0}) : DerivedCategory.Plus (RealSheaf X) :=
  (DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).obj (locallyConstantModuleSheaf ℝ X)

/-- Actual native compact cohomology of the Euclidean constant has the
required vanishing on arbitrarily small ball neighborhoods. -/
theorem euclideanConstantCompactLocalVanishing (n : ℕ) (q : ℤ) (hq : q ≠ (n : ℤ)) :
    ∀ (x : TopCat.of (Hemisphere.E n)) (V : Opens (TopCat.of (Hemisphere.E n))), x ∈ V →
      ∃ U : Opens (TopCat.of (Hemisphere.E n)), x ∈ U ∧ U ≤ V ∧
        IsZero (compactDerivedSectionCohomology U
          (locallyConstantComplex (TopCat.of (Hemisphere.E n))) q) := by
  intro x V hxV
  obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.mp V.isOpen x hxV
  let U : Opens (TopCat.of (Hemisphere.E n)) := ⟨Metric.ball x ε, Metric.isOpen_ball⟩
  refine ⟨U, Metric.mem_ball_self hε, hεV, ?_⟩
  exact (euclideanBallCompactCohomology_isZero n x ε hε q hq).of_iso
    (ambientConstantCompactCohomologyOpenIso U q)

/-- The actual Euclidean constant's native raw dual has no cohomology
outside degree -n, including in dimension zero. -/
theorem rawDerivedEuclideanConstantHomology_isZero (n : ℕ) (s : ℤ) (hs : s ≠ -(n : ℤ)) :
    IsZero ((DerivedCategory.homologyFunctor (RealSheaf (TopCat.of (Hemisphere.E n))) s).obj
      (rawDerivedCompactDual.obj (op (locallyConstantComplex (TopCat.of (Hemisphere.E n)))))) :=
  rawDerivedCompactDualHomology_isZero_of_local_compactCohomology _ s
    (euclideanConstantCompactLocalVanishing n (-s) (by omega))

/-- The only remaining Euclidean object input is invertibility of the
ACTUAL top corestrictions on a neighborhood basis. All other local H_c
calculations here are unconditional. -/
def rawDerivedEuclideanConstantSingleIso (n : ℕ)
    (hcore : ∀ (x : TopCat.of (Hemisphere.E n)) (V : Opens (TopCat.of (Hemisphere.E n))),
      x ∈ V → ∃ U : Opens (TopCat.of (Hemisphere.E n)), x ∈ U ∧ U ≤ V ∧
        IsIso ((compactDerivedCohomologyDiagram
          (locallyConstantComplex (TopCat.of (Hemisphere.E n))) n).map
            (homOfLE (show U ≤ ⊤ from le_top)))) :
    rawDerivedCompactDual.obj (op (locallyConstantComplex (TopCat.of (Hemisphere.E n)))) ≅
      (DerivedCategory.singleFunctor (RealSheaf (TopCat.of (Hemisphere.E n))) (-(n : ℤ))).obj
        (realConstant (TopCat.of (Hemisphere.E n))) :=
  rawDerivedCompactDualConstantSingleIso _ (-(n : ℤ))
    (by simpa only [neg_neg] using euclideanCompactTopIso n)
    (by
      intro x V hxV
      obtain ⟨U, hxU, hUV, hU⟩ := hcore x V hxV
      refine ⟨U, hxU, hUV, ?_⟩
      convert hU using 1 <;> congr 2 <;> omega)
    (fun s hs => euclideanConstantCompactLocalVanishing n (-s) (by omega))

/-- The same object identification uses the literal sheafification-defined
real constant of the fixed geometric theory, via the accepted canonical
comparison with the locally constant coefficient model. -/
def rawDerivedEuclideanRealConstantSingleIso (n : ℕ)
    (hcore : ∀ (x : TopCat.of (Hemisphere.E n)) (V : Opens (TopCat.of (Hemisphere.E n))),
      x ∈ V → ∃ U : Opens (TopCat.of (Hemisphere.E n)), x ∈ U ∧ U ≤ V ∧
        IsIso ((compactDerivedCohomologyDiagram
          (locallyConstantComplex (TopCat.of (Hemisphere.E n))) n).map
            (homOfLE (show U ≤ ⊤ from le_top)))) :
    rawDerivedCompactDual.obj (op (realConstantComplex (TopCat.of (Hemisphere.E n)))) ≅
      (DerivedCategory.singleFunctor (RealSheaf (TopCat.of (Hemisphere.E n))) (-(n : ℤ))).obj
        (realConstant (TopCat.of (Hemisphere.E n))) := by
  let e := (DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of (Hemisphere.E n))) 0).mapIso
    (constantSheafLocallyConstantIso ℝ (TopCat.of (Hemisphere.E n)))
  exact (rawDerivedCompactDual.mapIso e.op).symm ≪≫ rawDerivedEuclideanConstantSingleIso n hcore

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric
