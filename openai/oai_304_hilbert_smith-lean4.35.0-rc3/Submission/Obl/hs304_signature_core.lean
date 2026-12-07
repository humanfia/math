import Mathlib
import ChallengeDeps
import Submission.Lib.HS304LocalInterfaces
import Submission.Obl.hs304_signature_core.Adapters
import Submission.Obl.hs304_signature_core.CharacterContradiction
set_option linter.unusedVariables false

/-!
# `Submission.hs304_signature_core`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_signature_core`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_signature_core/`
belong to this obligation.
-/

theorem Submission.hs304_signature_core : Submission.Lib.HS304LocalInterfaces.Compactification → Submission.Lib.HS304LocalInterfaces.PinchTransport → Submission.Lib.HS304LocalInterfaces.OrbitNullhomotopy → Submission.Lib.HS304LocalInterfaces.LocalToolkit → ∀ (n p : ℕ) [Fact p.Prime] (O : Set (EuclideanSpace ℝ (Fin n))) (T : PadicInt p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)), 1 ≤ n → IsOpen O → IsConnected O → (∀ a, Set.MapsTo (T a) O O) → (∀ x ∈ O, T 0 x = x) → (∀ a b, ∀ x ∈ O, T (a + b) x = T a (T b x)) → ContinuousOn (fun q : PadicInt p × EuclideanSpace ℝ (Fin n) => T q.1 q.2) (Set.univ ×ˢ O) → (∀ a : PadicInt p, a ≠ 0 → ∃ x ∈ O, T a x ≠ x) → False := by
  intro hcompact hpinch horbitnull htoolkit n p _ O T hn hO hconn hmaps hzero hadd hcts hfaith
  rcases htoolkit with ⟨haverage, hextend, hsheets, horbits⟩
  obtain ⟨M, a, hfaithM, hpinchM, hdegree⟩ :=
    Submission.Obl.hs304_signature_core.prepare_test_bundled hcompact haverage horbits
      n p O T hn hO hconn hmaps hzero hadd hcts hfaith
  exact Submission.Obl.hs304_signature_core.character_contradiction
    Submission.Obl.hs304_signature_core.character_theory_bundled p n M a hdegree
    (Submission.Obl.hs304_signature_core.concentrate_test_bundled hpinch horbitnull hextend hsheets
      p n M a hfaithM hpinchM)
