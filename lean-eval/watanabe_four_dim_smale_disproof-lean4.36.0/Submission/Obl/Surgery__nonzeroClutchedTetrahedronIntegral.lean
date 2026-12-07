import Mathlib
import Submission.Lib.TetrahedronIntegral
import Submission.Lib.TetrahedronDegree
import Submission.Obl.Configuration__existsClutchingPropagator
import Submission.Obl.Configuration__existsPoweredPairDirection
import Submission.Obl.Surgery__sphericalTetrahedronSignedCount
import Submission.Obl.Configuration__poweredAngularComparison
import Submission.Obl.Configuration__tetrahedronSignedAreaFormula
set_option linter.unusedVariables false

/-!
# `Submission.Surgery.nonzeroClutchedTetrahedronIntegral`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.Surgery__nonzeroClutchedTetrahedronIntegral`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/Surgery__nonzeroClutchedTetrahedronIntegral/`
belong to this obligation.
-/

theorem Submission.Surgery.nonzeroClutchedTetrahedronIntegral : ∃ (p : Submission.Lib.TetrahedronIntegral.SmoothLoop) (w : Submission.Lib.TetrahedronIntegral.Propagator p), Submission.Lib.TetrahedronIntegral.Propagator.integral w ≠ 0 := by
  obtain ⟨p, hp⟩ := Submission.Surgery.sphericalTetrahedronSignedCount
  obtain ⟨G⟩ := Submission.Configuration.existsPoweredPairDirection p
  obtain ⟨k, hk, hcount⟩ := hp G
  obtain ⟨w⟩ := Submission.Configuration.existsClutchingPropagator p
  have h := (Submission.Configuration.poweredAngularComparison p G w).trans
    (Submission.Configuration.tetrahedronSignedAreaFormula p G k hcount)
  refine ⟨p, w, fun hw ↦ hk ?_⟩
  rw [hw, mul_zero] at h
  exact_mod_cast h.symm
