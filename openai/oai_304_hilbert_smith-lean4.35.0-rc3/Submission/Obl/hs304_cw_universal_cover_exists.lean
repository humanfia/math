import Mathlib
import ChallengeDeps
import Submission.Obl.hs304_cw_universal_cover_exists.Assembly
import Submission.Obl.hs304_cw_universal_cover_exists.CWLocal

/-!
# Universal coverings of path-connected Hausdorff CW spaces

The CW star neighborhoods have ambiently nullhomotopic loops. The endpoint-fixed
path-class construction therefore gives a simply connected surjective covering.
-/

theorem Submission.hs304_cw_universal_cover_exists : ∀ C : TopCat.{0}, PathConnectedSpace C → T2Space C → Nonempty (Topology.CWComplex (Set.univ : Set C)) → ∃ W : TopCat.{0}, SimplyConnectedSpace W ∧ ∃ p : ContinuousMap W C, IsCoveringMap p ∧ Function.Surjective p := by
  intro C hpc hhaus hcw
  let : T2Space C := hhaus
  let : Topology.CWComplex (Set.univ : Set C) := Classical.choice hcw
  exact Submission.Obl.hs304_cw_universal_cover_exists.cw_cover_of_semilocal C hpc hhaus hcw
    Submission.Obl.hs304_cw_universal_cover_exists.exists_open_loops_null
