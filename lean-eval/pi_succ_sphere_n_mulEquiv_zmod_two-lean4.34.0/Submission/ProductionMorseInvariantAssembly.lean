import Submission.ProductionMorseDefiniteCanonicalPairing
import Submission.ProductionMorseSaddleCanonicalGeometry
import Submission.BridgeSouthDelta

/-!
# Final invariant assembly from production Morse event geometry

The retained value-separated Morse package already supplies the global
chronological schedule, all regular-window transports, sign control, and the
local frame calculations.  This file records the final three-way dispatcher:
flow-induced definite pairings and the merge-or-split saddle geometry give the
uniform signed-cobordism delta invariant.

The structure below contains no duplicated ledger data.  Each field is the
smallest production-facing geometric input left by the corresponding event
adapter, and `toSignedCobordismDeltaInvariant` consumes those fields directly.
-/

set_option autoImplicit false

noncomputable section

namespace Submission

/-- The three remaining production event constructions in dimension `a + 2`.

The dimension is written in this form because the definite-event frame-class
calculation is stable starting in codimension two. -/
structure ProductionMorseEventGeometryKit (a : ℕ) where
  minimum : ∀ {X Y : FramedLevelSet (a + 2)}
    {S : FiberSign X} {T : FiberSign Y}
    (C : SignedFramedLevelCobordism S T)
    (D : ValueSeparatedSignedMorsePackage C)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hpositive : D.position.eventCenter t ht ∈
      (D.signedOutput.labelMorsePosition D.position).positiveCenters)
    (hindex : (D.position.eventModel t ht).index = .minimum),
      Nonempty
        (D.ChronologicalMinimumFlowInducedPairing
          t ht hpositive hindex)
  saddle : ∀ {X Y : FramedLevelSet (a + 2)}
    {S : FiberSign X} {T : FiberSign Y}
    (C : SignedFramedLevelCobordism S T)
    (D : ValueSeparatedSignedMorsePackage C)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hpositive : D.position.eventCenter t ht ∈
      (D.signedOutput.labelMorsePosition D.position).positiveCenters)
    (hindex : (D.position.eventModel t ht).index = .saddle),
      Nonempty
        (D.ChronologicalSaddleMergeCanonicalGeometry
            t ht hpositive hindex ⊕
          D.ChronologicalSaddleSplitCanonicalGeometry
            t ht hpositive hindex)
  maximum : ∀ {X Y : FramedLevelSet (a + 2)}
    {S : FiberSign X} {T : FiberSign Y}
    (C : SignedFramedLevelCobordism S T)
    (D : ValueSeparatedSignedMorsePackage C)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hpositive : D.position.eventCenter t ht ∈
      (D.signedOutput.labelMorsePosition D.position).positiveCenters)
    (hindex : (D.position.eventModel t ht).index = .maximum),
      Nonempty
        (D.ChronologicalMaximumFlowInducedPairing
          t ht hpositive hindex)

namespace ProductionMorseEventGeometryKit

variable {a : ℕ}

/-- Resolve every actual production event and obtain the global invariant.
All chronological bookkeeping and all negative events are discharged by the
existing value-separated assembly theorem. -/
def toSignedCobordismDeltaInvariant
    (K : ProductionMorseEventGeometryKit a) :
    SignedCobordismDeltaInvariant (a + 2) :=
  signedCobordismDeltaInvariant_of_valueSeparatedIndexedPositiveMoves
    (fun C D t ht hpositive hindex => by
      obtain ⟨H⟩ := K.minimum C D t ht hpositive hindex
      exact ⟨D.minimumPositiveLedgerMove_of_flowInducedPairing
        t ht hpositive hindex H⟩)
    (fun C D t ht hpositive hindex => by
      obtain ⟨H⟩ := K.saddle C D t ht hpositive hindex
      exact D.nonempty_saddlePositiveLedgerMove_of_canonicalGeometry
        t ht hpositive hindex (by omega) H)
    (fun C D t ht hpositive hindex => by
      obtain ⟨H⟩ := K.maximum C D t ht hpositive hindex
      exact ⟨D.maximumPositiveLedgerMove_of_flowInducedPairing
        t ht hpositive hindex H⟩)

/-- Final benchmark adapter once the production event geometry and the
configuration normalizer have both been constructed. -/
theorem pi_succ_sphere_n_mulEquiv_zmod_two
    (K : ProductionMorseEventGeometryKit a)
    (N : ConfigurationReductionKit (a + 2))
    (x : UnitSphere (EuclideanSpace ℝ (Fin (a + 3)))) :
    Nonempty
      (HomotopyGroup.Pi (a + 3)
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin (a + 3))) 1) x ≃*
        Multiplicative (ZMod 2)) :=
  K.toSignedCobordismDeltaInvariant
    |>.pi_succ_sphere_n_mulEquiv_zmod_two_of_deltaInvariant_and_normalization
      N.toSignedDeltaNormalizationData (by omega) (by omega) x

end ProductionMorseEventGeometryKit

end Submission
