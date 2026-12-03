import Mathlib
import ChallengeDeps
import Submission.Lib.RankedDilation
import Submission.Lib.ResidueArcs
import Submission.Obl.E197__balanced_arcs_of_stable_factor.Descent
set_option linter.unusedVariables false

/-!
# `Submission.E197.balanced_arcs_of_stable_factor`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.E197__balanced_arcs_of_stable_factor`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/E197__balanced_arcs_of_stable_factor/`
belong to this obligation.
-/

theorem Submission.E197.balanced_arcs_of_stable_factor : ∀ (e : Bool → ℕ → ℕ) (d m : Submission.Lib.RankedDilation.Model) (i : ℕ → ℕ), Submission.Lib.RankedDilation.AvoidingPartition e → d.Full e → m.Full e → Submission.Lib.RankedDilation.IsFactor d m i → m.Regular → Submission.Lib.RankedDilation.Inherits m.law (Submission.Lib.RankedDilation.projectLaw i d.law) m.haar Set.univ → ∀ c : Bool, Submission.Lib.ResidueArcs.BalancedArcs d d.law c → Submission.Lib.ResidueArcs.BalancedArcs m (Submission.Lib.RankedDilation.projectLaw i d.law) c := by
  intro e d m i he hd hm hf hreg hi c ha
  exact Submission.Obl.E197__balanced_arcs_of_stable_factor.descent he hd hm hf hreg hi c ha
