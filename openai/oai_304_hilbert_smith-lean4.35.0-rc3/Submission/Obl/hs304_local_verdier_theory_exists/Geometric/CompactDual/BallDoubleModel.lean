-- Adapted from this LOT tree, o164, session x0609, commit
-- 69b94def4bc4841bd0b7bc76e344a2890dfa93c6,
-- Submission/Obl/hs304_compact_source_duality/CompactDual/BallDoubleModel.lean.
-- Original source attributions are retained below.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactDual.BallExtensionDuality
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactDual.BallInteriorLine
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactSections.ShiftDiagram

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SheafCharacters
open Submission.Lib.HS304TestTopology
open Dimension

noncomputable section

local instance ballDoubleModelChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X

attribute [local instance] unitBallCompact

variable [HasDerivedCategory (ModuleCat.{0} ℝ)]

/-- The actual first-dual model in the bounded-below category, using
locally constant coefficients in its actual degree -n. -/
abbrev ballInteriorShiftedLCComplex (n : ℕ) : DerivedCategory.Plus (RealSheaf (unitBallTop n)) :=
  (DerivedCategory.Plus.singleFunctor (RealSheaf (unitBallTop n)) (-(n : ℤ))).obj
    ((compactOpenExtension (Dimension.ballInteriorOpen n)).obj
      (locallyConstantModuleSheaf ℝ (TopCat.of (Dimension.ballInteriorOpen n))))

/-- The native degree-zero compact-cohomology diagram of the shifted
first-dual model is the native degree-n diagram already computed above. -/
def ballInteriorShiftedCompactZeroDiagramIso (n : ℕ) :
    compactDerivedCohomologyDiagram (ballInteriorShiftedLCComplex n) 0 ≅
      compactDerivedCohomologyDiagram (ballInteriorExtensionLCComplex n) n := by
  simpa only [add_zero] using compactDerivedCohomologyDiagramSingleShiftIso
    ((compactOpenExtension (Dimension.ballInteriorOpen n)).obj
      (locallyConstantModuleSheaf ℝ (TopCat.of (Dimension.ballInteriorOpen n)))) (n : ℤ) 0

/-- Dualizing the first ball model in its actual degree -n gives the
constant closed ball in degree zero. The proof uses native shifted
compact-cohomology diagrams and keeps every actual corestriction. -/
def rawDerivedBallInteriorShiftedLCIso (n : ℕ) :
    rawDerivedCompactDual.obj (op (ballInteriorShiftedLCComplex n)) ≅
      (DerivedCategory.singleFunctor (RealSheaf (unitBallTop n)) 0).obj
        (realConstant (unitBallTop n)) := by
  refine rawDerivedCompactDualConstantSingleIso (ballInteriorShiftedLCComplex n) 0 ?_ ?_ ?_
  · exact (ballInteriorShiftedCompactZeroDiagramIso n).app ⊤ ≪≫
      ballInteriorExtensionCompactTopIso n
  · intro x V hxV
    obtain ⟨U, hxU, hUV, hU⟩ := ballInteriorExtensionCompactCorestrictionsBasis_isIso n x V hxV
    refine ⟨U, hxU, hUV, ?_⟩
    exact (NatIso.isIso_map_iff (ballInteriorShiftedCompactZeroDiagramIso n)
      (homOfLE (show U ≤ ⊤ from le_top))).mpr hU
  · intro s hs x V hxV
    obtain ⟨U, hxU, hUV, hU⟩ :=
      ballInteriorExtensionCompactLocalVanishing n ((n : ℤ) + -s) (by omega) x V hxV
    let e := compactDerivedCohomologyDiagramSingleShiftIso
      ((compactOpenExtension (Dimension.ballInteriorOpen n)).obj
        (locallyConstantModuleSheaf ℝ (TopCat.of (Dimension.ballInteriorOpen n)))) (n : ℤ) (-s)
    exact ⟨U, hxU, hUV, hU.of_iso (e.app U)⟩

/-- The first ball model using the literal frozen constant coefficient. -/
abbrev ballInteriorShiftedRealComplex (n : ℕ) : DerivedCategory.Plus (RealSheaf (unitBallTop n)) :=
  (DerivedCategory.Plus.singleFunctor (RealSheaf (unitBallTop n)) (-(n : ℤ))).obj
    ((compactOpenExtension (Dimension.ballInteriorOpen n)).obj
      (realConstant (TopCat.of (Dimension.ballInteriorOpen n))))

/-- The SAME computation for the literal real-constant first ball model. -/
def rawDerivedBallInteriorShiftedRealIso (n : ℕ) :
    rawDerivedCompactDual.obj (op (ballInteriorShiftedRealComplex n)) ≅
      (realConstantComplex (unitBallTop n)).obj := by
  let e := (DerivedCategory.Plus.singleFunctor (RealSheaf (unitBallTop n)) (-(n : ℤ))).mapIso
    ((compactOpenExtension (Dimension.ballInteriorOpen n)).mapIso
      (constantSheafLocallyConstantIso ℝ (TopCat.of (Dimension.ballInteriorOpen n))))
  exact (rawDerivedCompactDual.mapIso e.op).symm ≪≫ rawDerivedBallInteriorShiftedLCIso n

/-- The ACTUAL native first compact dual belongs to the bounded-below
category, by its proved single-degree object computation. -/
def rawDerivedRealBallConstantPlus (n : ℕ) : DerivedCategory.Plus (RealSheaf (unitBallTop n)) :=
  ⟨rawDerivedCompactDual.obj (op (realConstantComplex (unitBallTop n))), by
    exact ⟨-(n : ℤ), DerivedCategory.TStructure.t.isGE_of_iso
      (rawDerivedRealBallConstantIso n).symm (-(n : ℤ))⟩⟩

/-- The actual first-dual object has the computed model also inside the
bounded-below category, by full faithfulness of the actual inclusion. -/
def rawDerivedRealBallConstantPlusIso (n : ℕ) :
    rawDerivedRealBallConstantPlus n ≅ ballInteriorShiftedRealComplex n :=
  DerivedCategory.Plus.ι.preimageIso (rawDerivedRealBallConstantIso n)

/-- The actual native compact dual, applied TWICE (with its actual
bounded-below first output), returns the literal constant closed-ball
complex. This is an object computation, before asserting anything about
the specified evaluation morphism. -/
def rawDerivedRealBallConstantDoubleIso (n : ℕ) :
    rawDerivedCompactDual.obj (op (rawDerivedRealBallConstantPlus n)) ≅
      (realConstantComplex (unitBallTop n)).obj :=
  (rawDerivedCompactDual.mapIso (rawDerivedRealBallConstantPlusIso n).op).symm ≪≫
    rawDerivedBallInteriorShiftedRealIso n

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric
