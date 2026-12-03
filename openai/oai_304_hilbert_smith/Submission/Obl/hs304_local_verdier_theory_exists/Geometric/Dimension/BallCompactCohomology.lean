-- Adapted from this LOT tree, o164, session x0609, commit
-- 69b94def4bc4841bd0b7bc76e344a2890dfa93c6,
-- Submission/Obl/hs304_compact_source_duality/Dimension/BallCompactCohomology.lean.
-- Original source attributions are retained below.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension.BallBoundary
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension.SphereTopLine
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension.RelativeCompactSupport
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension.RelativeTwoPoint

/-! Actual compactly supported cohomology of the open Euclidean unit ball. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SheafCharacters
open Submission.Obl.hs304_verdier_core_stability
open scoped Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

noncomputable section

local instance ballDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance ballCohomologyCompact (n : ℕ) : CompactSpace (unitBallTop n) :=
  isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Hemisphere.E n) 1)

variable [HasDerivedCategory (ModuleCat.{0} ℝ)]

/-- Actual compact derived sections of the actual constant sheaf on the
open interior subspace, read through native cohomology. -/
abbrev ballCompactCohomology (n : ℕ) (q : ℤ) : ModuleCat.{0} ℝ :=
  compactDerivedSectionCohomology (⊤ : Opens (TopCat.of (ballInteriorOpen n)))
    ((DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of (ballInteriorOpen n))) 0).obj
      (locallyConstantModuleSheaf ℝ (TopCat.of (ballInteriorOpen n)))) q

/-- The actual relative-pair connecting isomorphism reduces the positive
compact-support groups to the preceding sphere groups. -/
def ballCompactBoundaryCohomologyIso (n : ℕ) (q : ℤ) (hq : 0 < q) :
    ballCompactCohomology (n + 1) (q + 1) ≅
      (H q (sphereTop n)).obj (locallyConstantModuleSheaf ℝ (sphereTop n)) :=
  compactConstantConnectingIso (ballInteriorOpen (n + 1)) q (q + 1) rfl
      (closedBall_cohomology_isZero (n + 1) 0 1 q hq)
      (closedBall_cohomology_isZero (n + 1) 0 1 (q + 1) (by omega)) ≪≫
    ballBoundaryCohomologyIso n q

/-- The actual top compact cohomology group in dimension at least two is
one real line, through the actual relative and hemisphere connecting maps. -/
def ballCompactTopCohomologyIso (n : ℕ) :
    ballCompactCohomology (n + 2) (n + 2) ≅ ModuleCat.of ℝ ℝ := by
  have e := ballCompactBoundaryCohomologyIso (n + 1) (n + 1) (by omega)
  simpa only [Nat.cast_add, Nat.cast_one, add_assoc,
    show (1 : ℕ) + 1 = 2 from rfl, show (1 : ℤ) + 1 = 2 from rfl]
      using e ≪≫ sphereTopCohomologyIso n

theorem ballCompactCohomology_negative_isZero (n : ℕ) (q : ℤ) (hq : q < 0) :
    IsZero (ballCompactCohomology n q) :=
  (isZero_H_neg q hq _).of_iso (compactConstantRelativeCohomologyIso (ballInteriorOpen n) q)

/-- Compact H0 vanishes in every positive dimension. -/
theorem ballCompactH0_isZero (n : ℕ) : IsZero (ballCompactCohomology (n + 1) 0) :=
  (vanishingSheaf_H0_isZero (unitBall_preconnected (n + 1)) (ballBoundaryPoint n)).of_iso
    (compactConstantRelativeCohomologyIso (ballInteriorOpen (n + 1)) 0)

/-- Compact H1 vanishes in every dimension at least two. -/
theorem ballCompactH1_isZero (n : ℕ) : IsZero (ballCompactCohomology (n + 2) 1) :=
  (vanishingSheaf_H1_isZero (ballInteriorOpen (n + 2)).isOpen.isClosed_compl
      (unitBall_preconnected (n + 2)) (ballBoundary_preconnected n) (ballBoundaryPoint (n + 1))
      (closedBall_cohomology_isZero (n + 2) 0 1 1 (by norm_num))).of_iso
    (compactConstantRelativeCohomologyIso (ballInteriorOpen (n + 2)) 1)

/-- All compact-support groups in positive dimension vanish away from
the dimension. The one-dimensional top line is computed separately. -/
theorem ballCompactCohomology_off_top_isZero (n : ℕ) (q : ℤ) (hqn : q ≠ n + 1) :
    IsZero (ballCompactCohomology (n + 1) q) := by
  by_cases hqneg : q < 0
  · exact ballCompactCohomology_negative_isZero (n + 1) q hqneg
  by_cases hq0 : q = 0
  · subst q
    exact ballCompactH0_isZero n
  by_cases hq1 : q = 1
  · subst q
    cases n with
    | zero => exact (hqn (by norm_num)).elim
    | succ m => exact ballCompactH1_isZero m
  have e := ballCompactBoundaryCohomologyIso n (q - 1) (by omega)
  have hz := sphere_positive_cohomology_isZero n (q - 1) (by omega) (by omega)
  simpa only [sub_add_cancel] using hz.of_iso e

/-- The interval's actual top compact cohomology line is normalized by
the difference of its two actual endpoint values. -/
def intervalCompactTopCohomologyIso : ballCompactCohomology 1 1 ≅ ModuleCat.of ℝ ℝ :=
  compactConstantRelativeCohomologyIso (ballInteriorOpen 1) 1 ≪≫
    relativeTwoPointH1Iso (ballInteriorOpen 1).isOpen.isClosed_compl
      (unitBall_preconnected 1) (intervalBoundaryPoint true) (intervalBoundaryPoint false)
      intervalBoundaryPoint_ne intervalBoundary_cases
      (closedBall_cohomology_isZero 1 0 1 1 (by norm_num))

/-- In dimension zero, the open interior is the whole compact point. -/
def ballCompactZeroCoefficientIso (q : ℤ) : ballCompactCohomology 0 q ≅
    (H q (unitBallTop 0)).obj (locallyConstantModuleSheaf ℝ (unitBallTop 0)) := by
  have e : vanishingSheaf (ballInteriorOpen 0 : Set (unitBallTop 0))ᶜ ≅
      locallyConstantModuleSheaf ℝ (unitBallTop 0) := by
    rw [ballInteriorOpen_zero]
    simpa only [Opens.coe_top, Set.compl_univ] using vanishingEmptyIso (unitBallTop 0)
  exact compactConstantRelativeCohomologyIso (ballInteriorOpen 0) q ≪≫ (H q _).mapIso e

def zeroBallCompactTopCohomologyIso : ballCompactCohomology 0 0 ≅ ModuleCat.of ℝ ℝ :=
  ballCompactZeroCoefficientIso 0 ≪≫ (H 0 (unitBallTop 0)).mapIso (ambientToUnivIso _) ≪≫
    (H0PreconnectedLine (unitBall_preconnected 0) ⟨Hemisphere.center 0, trivial⟩).toModuleIso

/-- The actual compact-support top cohomology of an open n-ball is one
real line, including dimensions zero and one. -/
def ballCompactTopIso (n : ℕ) : ballCompactCohomology n n ≅ ModuleCat.of ℝ ℝ := by
  cases n with
  | zero => exact zeroBallCompactTopCohomologyIso
  | succ n =>
    cases n with
    | zero => exact intervalCompactTopCohomologyIso
    | succ m => exact ballCompactTopCohomologyIso m

/-- Actual compact-support cohomology of the open n-ball is concentrated
in degree n, for every integer degree and every n. -/
theorem ballCompactCohomology_isZero (n : ℕ) (q : ℤ) (hqn : q ≠ (n : ℤ)) :
    IsZero (ballCompactCohomology n q) := by
  cases n with
  | zero =>
    by_cases hqneg : q < 0
    · exact ballCompactCohomology_negative_isZero 0 q hqneg
    exact (closedBall_cohomology_isZero 0 0 1 q (by omega)).of_iso (ballCompactZeroCoefficientIso q)
  | succ m => exact ballCompactCohomology_off_top_isZero m q (by simpa only [Nat.cast_add, Nat.cast_one] using hqn)

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension
