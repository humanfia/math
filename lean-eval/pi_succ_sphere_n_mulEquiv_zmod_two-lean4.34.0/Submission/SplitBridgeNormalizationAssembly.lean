import Mathlib
import Submission.SplitDiagonalStandard
import Submission.BridgeDiagonalNormalization

/-!
# The bridge normalizer built on the split diagonal normal form

`SplitDiagonalStandard` replaced the terminal object of the ledger reduction
by the *split* normal form `SplitDiagonalStandard.standard`, and proved

* `standard_positiveDelta` / `standard_negativeDelta` unconditionally (no
  `SignedCobordismDeltaInvariant` is needed to see that the normal form
  realizes its index on both sheets), and
* `nonempty_normalize`: a bridge fiber possessing an **entry connector** to
  the standard circle configuration of *its own* ledgers is signed cobordant
  to the split normal form of its northern delta,

thereby eliminating the `splitToOne` input of
`StandardCircleMoveKit.PieceKillInput` — the Pontryagin--Thom class of the
compact Hopf pair, which is a genuinely new framed-cobordism theorem and is
not available in this development.

That elimination was never wired into the final contract.  The committed
bridge packaging
`ConcreteConfigurationBridgeCobordismTrace.toBridgeDiagonalNormalizationData`
still terminates at `DiagonalStandardConfiguration.standard`, and the *only*
route to a `CobordismTrace` with that target is
`StandardCircleLedgerCobordismTrace.Data.ofStandardLedgerKit`, whose `finish`
field is exactly the `splitToOne` connector again
(`StandardCircleLedgerCobordismTrace.cobordismTraceOfLedgers`, `finish`).  So
the entry-jet chain
(`ConcreteConfigurationEntryRotationField.ofFrameMatchAndTrace` and its
siblings) carries **two** open obligations, not one: its `trace` argument is
unreachable.

This file closes that gap.  It packages `SplitDiagonalStandard.nonempty_normalize`
directly as the `BridgeDiagonalNormalizationData` consumed by the final
theorem, so that:

* the standard pair is the split normal form, whose two sheets realize their
  index unconditionally;
* no `CompactMoveKit`, no `CobordismTrace`, no `finish` connector and no
  `splitToOne` appear anywhere;
* **the single remaining bridge-side obligation is the entry connector**, in
  exactly the currency already used by
  `StandardCircleLedgerCobordismTrace.Data.ofStandardLedgerKit`'s `entry`
  field.

Main results:

* `bridgeDiagonalNormalizationDataOfEntry` — the normalizer from a
  bridge-indexed supply of entry connectors;
* `pi_succ_sphere_n_mulEquiv_zmod_two_of_entryConnectors` — the benchmark
  conclusion from the global signed-cobordism delta invariant and that supply
  alone.
-/

set_option autoImplicit false

noncomputable section

namespace Submission
namespace SplitBridgeNormalizationAssembly

open ConcreteConfigurationMorseReduction

variable (m : ℕ)

/-- The bridge-indexed entry-connector supply: for every bridge presentation,
a signed connector onto the standard circle configuration realizing that
bridge's own positive and negative frame ledgers.

This is literally the `entry` field of
`StandardCircleLedgerCobordismTrace.Data.ofStandardLedgerKit`, and it is the
sole geometric input of the whole bridge side once the split normal form is
used. -/
abbrev EntrySupply (hm : 0 < m) : Prop :=
  ∀ {z : StableSpherePi (m + 2)} (B : BridgeData (m + 2) z),
    SignedConnector B.fiberSign
      (StandardCircleLedgerConfiguration.flatConfigOfLedgers m hm
        (ConcreteConfigurationConfigure.positiveLedger m B.fiberSign)
        (ConcreteConfigurationConfigure.negativeLedger m B.fiberSign)).sign

/-- **The bridge normalizer from entry connectors alone.**  The two standards
are the split normal forms of the two `ZMod 2` values; every bridge is
normalized onto the one indexed by its northern delta through
`SplitDiagonalStandard.nonempty_normalize`.

No `PieceKillInput`, no `splitToOne`, no compact move kit and no cobordism
trace occur: the standard-to-diagonal reduction used here is the
unconditional `SplitDiagonalStandard.nonempty_standard_to_diagonal`, whose
only geometric ingredients are the two proved kills
`PieceKill.exists_oneKill` and `PieceKill.exists_saddleTargetKill`. -/
def bridgeDiagonalNormalizationDataOfEntry (hm : 0 < m)
    (entry : EntrySupply m hm) :
    BridgeDiagonalNormalizationData (m + 2) where
  standardX d := (SplitDiagonalStandard.standard m hm d).X
  standardSign d := (SplitDiagonalStandard.standard m hm d).sign
  normalize B := SplitDiagonalStandard.nonempty_normalize hm (entry B)

/-- **The benchmark conclusion from the global invariant and the entry
connectors.**

`SignedCobordismDeltaInvariant` is the saddle-side datum; `entry` is the
bridge-side datum.  Everything between them — the ledger enumeration, the
four killable standard pieces, the split normal form, both of its sheet
deltas, the northern-delta comparison and the tube values — is already
proved. -/
theorem pi_succ_sphere_n_mulEquiv_zmod_two_of_entryConnectors
    (hm : 0 < m)
    (I : SignedCobordismDeltaInvariant (m + 2))
    (entry : EntrySupply m hm)
    (x : UnitSphere (EuclideanSpace ℝ (Fin (m + 2 + 1)))) :
    Nonempty
      (HomotopyGroup.Pi (m + 2 + 1)
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 2 + 1))) 1) x ≃*
        Multiplicative (ZMod 2)) :=
  BridgeDiagonalNormalizationData.pi_succ_sphere_n_mulEquiv_zmod_two_of_bridgeNormalization
    I (bridgeDiagonalNormalizationDataOfEntry m hm entry)
    (by omega) (by omega) x

end SplitBridgeNormalizationAssembly
end Submission
