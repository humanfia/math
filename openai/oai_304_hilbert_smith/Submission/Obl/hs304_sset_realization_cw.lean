import Mathlib
import ChallengeDeps
import Submission.Obl.hs304_sset_realization_cw.Hausdorff
import Submission.Obl.hs304_sset_realization_cw.UniquenessAssembly
set_option linter.unusedVariables false

/-!
# `Submission.hs304_sset_realization_cw`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_sset_realization_cw`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_sset_realization_cw/`
belong to this obligation.
-/

theorem Submission.hs304_sset_realization_cw : ∀ X : SSet.{0}, ∃ c : Topology.CWComplex (Set.univ : Set (SSet.toTop.obj X)), T2Space (SSet.toTop.obj X) ∧ ∀ n : ℕ, Nonempty (@Topology.CWComplex.cell _ _ _ c n ≃ ↥(SSet.nonDegenerate X n)) := by
  intro X
  have := Submission.Obl.hs304_sset_realization_cw.NormalForms.t2Space_toTop X
  obtain ⟨c, hc⟩ := Submission.Obl.hs304_sset_realization_cw.exists_realization_cwComplex X
  exact ⟨c, inferInstance, hc⟩
