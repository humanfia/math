import Mathlib
import Submission.TubeChosenValues

/-!
# Bridge-specific diagonal normalization

The final inverse Pontryagin--Thom argument never needs normalization of an
arbitrary signed framed level set.  It only compares the signed fibers of two
`BridgeData` presentations.  Moreover, the comparison is indexed solely by
their northern `ZMod 2` invariant.

This file records the corresponding sharp contract.  For each of the two
values of `ZMod 2`, choose one signed standard presentation and normalize every
bridge fiber to the standard indexed by its northern delta.  Two bridges with
equal northern deltas are then joined by normalizing both and reversing the
second normalization.

This is strictly weaker than `SignedDeltaNormalizationData`: there is no
obligation for arbitrary framed level sets, no independent positive/negative
pair, and no raw component ledger.  It is nevertheless sufficient for the
benchmark theorem.
-/

noncomputable section

namespace Submission

set_option autoImplicit false

/-- The exact normalization datum needed by the final bridge argument.

The geometric field has only bridge presentations as sources.  Its target is
one of two fixed signed standards, selected by the northern framed delta. -/
structure BridgeDiagonalNormalizationData (n : ℕ) where
  standardX : ZMod 2 → FramedLevelSet n
  standardSign : (d : ZMod 2) → FiberSign (standardX d)
  normalize : ∀ {z : StableSpherePi n} (B : BridgeData n z),
    Nonempty
      (SignedFramedLevelCobordism B.fiberSign (standardSign B.northDelta))

namespace BridgeDiagonalNormalizationData

variable {n : ℕ}

/-- Normalize two bridge presentations to their common northern-delta
standard and reverse the target normalization. -/
theorem nonempty_cobordism_of_northDelta_eq
    (G : BridgeDiagonalNormalizationData n)
    {z z' : StableSpherePi n} (B : BridgeData n z) (B' : BridgeData n z')
    (h : B.northDelta = B'.northDelta) :
    Nonempty (SignedFramedLevelCobordism B.fiberSign B'.fiberSign) := by
  have hB := G.normalize B
  have hB' := G.normalize B'
  rw [← h] at hB'
  exact SignedFramedLevelCobordism.nonempty_trans hB
    (SignedFramedLevelCobordism.nonempty_symm hB')

/-- A finite northern-ledger trace implies equality of northern deltas, so the
bridge-specific normalizer supplies the geometric field of the final ledger
contract. -/
def toBridgeLedgerCobordismData
    (G : BridgeDiagonalNormalizationData n) (hn : 0 < n)
    (zeroClass oneClass : StableSpherePi n)
    (zero_ledger_value :
      ((chosenBridge hn zeroClass).northFrameLedger
        (chosenBridge hn zeroClass).canonicalTamedField).delta = 0)
    (one_ledger_value :
      ((chosenBridge hn oneClass).northFrameLedger
        (chosenBridge hn oneClass).canonicalTamedField).delta = 1) :
    BridgeLedgerCobordismData n hn where
  realizeCobordism := by
    intro z z' B B' V V' trace
    have hframed : B.northFramedDelta V = B'.northFramedDelta V' := by
      rw [← B.northFrameLedger_delta V, ← B'.northFrameLedger_delta V']
      exact trace.delta_eq
    have hnorth : B.northDelta = B'.northDelta := by
      rw [B.northDelta_eq V, B'.northDelta_eq V']
      exact hframed
    exact G.nonempty_cobordism_of_northDelta_eq B B' hnorth
  zeroClass := zeroClass
  oneClass := oneClass
  zero_ledger_value := zero_ledger_value
  one_ledger_value := one_ledger_value

/-- Final classification from the bridge-specific two-standard normalizer and
the already-computed tube values.  Global signed-delta invariance is used only
to transport those explicit values to the globally chosen bridges. -/
theorem pi_succ_sphere_n_mulEquiv_zmod_two_of_bridgeNormalization
    (I : SignedCobordismDeltaInvariant n)
    (G : BridgeDiagonalNormalizationData n)
    (hn : 0 < n) (h2 : 2 ≤ n)
    (x : UnitSphere (EuclideanSpace ℝ (Fin (n + 1)))) :
    Nonempty
      (HomotopyGroup.Pi (n + 1)
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) x ≃*
        Multiplicative (ZMod 2)) := by
  obtain ⟨hzero, hone⟩ := I.tubeBridgeLedgerValues hn h2
  exact BridgeLedgerCobordismData.pi_succ_sphere_n_mulEquiv_zmod_two_of_bridgeLedgerCobordism
    (G.toBridgeLedgerCobordismData hn
      (tubeDeltaZeroClass n h2) (tubeDeltaOneClass n h2) hzero hone) x

end BridgeDiagonalNormalizationData

end Submission
