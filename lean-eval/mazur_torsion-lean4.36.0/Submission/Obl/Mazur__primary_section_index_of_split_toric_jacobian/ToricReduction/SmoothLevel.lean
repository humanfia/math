-- From o093/x0213 at a169448.
-- Adapted from the working branch o035/x0178, SmoothLevel.
import Mathlib
import Submission.Lib.SplitToricReduction
import Mathlib.RingTheory.WittVector.Complete
namespace Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction
open AlgebraicGeometry CategoryTheory Limits IsLocalRing
noncomputable section
set_option backward.isDefEq.respectTransparency false
/-- The Witt trait at the geometric point of the level. -/
abbrev levelWittRing := Submission.Lib.SplitToricReduction.wittRing
scoped instance levelWittCharZero (p : ℕ) [Fact p.Prime] : CharZero (levelWittRing p) :=
  Submission.Lib.SplitToricReduction.wittCharZero p
theorem witt_residue_algClosed (p : ℕ) [Fact p.Prime] : IsAlgClosed (ResidueField (levelWittRing p)) := by
  let hπ : Irreducible (p : levelWittRing p) := WittVector.irreducible p
  let e : ResidueField (levelWittRing p) ≃+* AlgebraicClosure (ZMod p) :=
    (Ideal.quotEquivOfEq hπ.maximalIdeal_eq).trans WittVector.quotientPEquiv
  exact IsAlgClosed.of_ringEquiv _ _ e.symm
end
end Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction
