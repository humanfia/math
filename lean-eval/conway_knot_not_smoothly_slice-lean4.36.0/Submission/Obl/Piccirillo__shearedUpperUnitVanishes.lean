import Mathlib
import ChallengeDeps
import Submission.Lib.LeeMovieRank
import Submission.Lib.RibbonPresentation
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskPrimitive
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ScanCrossingEdit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SchurChecked
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskMatchingChecks
set_option linter.unusedVariables false

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes
open CompanionScan ColorBundle DiskReplay
open scoped Classical
noncomputable section
attribute [local instance] ColorBundle.finiteGen ColorBundle.fiberFinite

-- The assembly of the two disks follows o145/x0319 at 8620f1f.
-- Retain the full ordinary row identity for restriction to the upper region.
set_option maxRecDepth 6000
set_option maxHeartbeats 1500000

private theorem verifiedDisk (r : Bool) (H : Valid r) :
    DiskReduction r H (reducedAt r) (expandedAt r) where
  start := reduced_zero r
  attach := scan_attach r H
  cancel := DiskSchur.scan_cancel r

/-- The ordinary all-unit row on the full braid is a rational coboundary. -/
theorem braid_hasFullPrimitive : HasFullPrimitive braid := by
  let L := DiskMatchingChecks.verified false
  let R := DiskMatchingChecks.verified true
  exact fullPrimitive_of_disk_reductions L R
    (DiskReduction.prefixes false L (verifiedDisk false L) 31)
    (DiskReduction.prefixes true R (verifiedDisk true R) 31)

end
end Submission.Obl.Piccirillo__shearedUpperUnitVanishes

open Submission.Obl.Piccirillo__shearedUpperUnitVanishes in
theorem Submission.Piccirillo.shearedUpperUnitVanishes : ∀ (d : Submission.Lib.RibbonPresentation.Diagram) (i j : Submission.Lib.LeeMovieRank.Crossing d), d = Submission.Lib.RibbonPresentation.Diagram.mk 9 [-6, -7, -8, 5, 4, 3, -2, -3, -4, 3, 2, -1, -2, -3, 2, 1, 2, 7, 6, 5, 4, 7, 6, 5, 4, -3, -4, -5, -6, -7, 6, 5, 4, 3, -2, -3, -4, -5, -6, 5, 4, -1, 8, 7, -6, -7, -8, 7, 6, -2, 3, -4, -5, -6, -7, -4, -5, -6, -3, -4, -5, -5] → i.val = 51 → j.val = 58 → (fun B : ℤ → Set (Submission.Lib.LeeMovieRank.Enhancement d) => ∀ x : B 0 → ℚ, (fun z : B 1 => ∑ a ∈ @Finset.univ (B 0) (Fintype.ofFinite _), Submission.Lib.LeeMovieRank.coefficient a.val z.val * x a) = 0 → ∀ a : B 0, a.val = ⟨Submission.Lib.LeeMovieRank.oriented d, fun _ => false⟩ → x a = 0) (fun h => {a | ¬ (a.1 i = false ∧ a.1 j = false) ∧ Submission.Lib.LeeMovieRank.homDegree a = h ∧ Submission.Lib.LeeMovieRank.quantumDegree a = 1}) := by
  rintro d i j rfl _ _ x cycle u hu
  exact upperBraid_of_solved braid braid_hasFullPrimitive 1 (by decide +kernel) i j x cycle u hu
