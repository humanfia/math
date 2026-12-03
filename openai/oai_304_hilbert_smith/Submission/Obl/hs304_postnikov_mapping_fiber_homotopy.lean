import Mathlib
import ChallengeDeps
import Submission.Lib.HS304HomotopyMaps
import Submission.Obl.hs304_postnikov_mapping_fiber_homotopy.PostnikovFiber
import Submission.Obl.hs304_postnikov_mapping_fiber_homotopy.FiberFibration
import Submission.Obl.hs304_postnikov_mapping_fiber_homotopy.HomotopyInvariance

/-!
# The homotopy groups of a concrete Postnikov mapping fiber

The fiber exact sequence kills the first nonzero group and preserves the
higher ones. Explicit group-valued path transport covers every basepoint.
-/

theorem Submission.hs304_postnikov_mapping_fiber_homotopy :
    ∀ (Z B : TopCat.{0}) (z : Z) (r : ℕ) (f : C(Z, B)),
    SimplyConnectedSpace Z →
    (∀ (w : Z) (i : ℕ), i < r → Subsingleton (HomotopyGroup.Pi (i + 2) Z w)) →
    SimplyConnectedSpace B →
    (∀ (w : B) (i : ℕ), i ≠ r → Subsingleton (HomotopyGroup.Pi (i + 2) B w)) →
    Function.Bijective (Submission.Lib.HS304HomotopyMaps.inducedMapHom (r + 1) z f) →
    ∃ y : {p : Z × C(unitInterval, B) // p.2 0 = f p.1 ∧ p.2 1 = f z},
      SimplyConnectedSpace ({p : Z × C(unitInterval, B) // p.2 0 = f p.1 ∧ p.2 1 = f z}) ∧
      (∀ (w : {p : Z × C(unitInterval, B) // p.2 0 = f p.1 ∧ p.2 1 = f z}) (i : ℕ),
        i < r + 1 → Subsingleton (HomotopyGroup.Pi (i + 2)
          ({p : Z × C(unitInterval, B) // p.2 0 = f p.1 ∧ p.2 1 = f z}) w)) ∧
      (∀ (m : ℕ) (w : Z), r + 2 < m + 1 → Nonempty
        (HomotopyGroup.Pi (m + 1)
          ({p : Z × C(unitInterval, B) // p.2 0 = f p.1 ∧ p.2 1 = f z}) y ≃*
            HomotopyGroup.Pi (m + 1) Z w)) := by
  exact Submission.Obl.hs304_postnikov_mapping_fiber_homotopy.postnikov_mapping_fiber_homotopy
