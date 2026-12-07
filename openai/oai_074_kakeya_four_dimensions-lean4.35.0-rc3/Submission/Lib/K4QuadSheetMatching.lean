import Mathlib
import Submission.Lib.K4QuadSheetMatching.Basic
import Submission.Lib.K4QuadSheetMatching.Jets
import Submission.Lib.K4QuadSheetMatching.Lines
import Submission.Lib.K4QuadSheetMatching.Slicing
import Submission.Lib.K4QuadSheetMatching.Matching

/-!
# Local matching of quadratic sheets

Adapted from: here:o078 (session x0262, branch x0262 of o078).

The version-1 form of the paper's local graph matching (Corollary 3.4): two lists of
quadratic sheets on the unit square, of sizes at most `R^{d₀+ε₀}` and bounded by `R^{ε₀}`,
cannot carry a pair law of mass `≥ R^{-ε₀}` with colour-marginal densities `≤ R^{ε₀} π`, on whose
events the sheets agree to `R^{-1+ε₀}` while differing by `≥ R^{-ε₀}` somewhere on the square
(`Submission.Lib.K4QuadSheetMatching.quad_sheet_matching`, from the frozen two-colour matching
statement `TwoColorStatement` = o015). Also: jet selection for quadratics
(`exists_large_jet`), line families with measure-preserving transverse coordinates
(`jetLine`), and slicing of two-colour pair laws with marginal density bounds
(`exists_good_slice`).
-/
