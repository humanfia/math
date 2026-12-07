import Mathlib
import Submission.BridgeCubicalClass
import Submission.BridgeLedgerAssembly

/-!
# Final ledger realization reduced to a signed cobordism

The inverse signed Pontryagin--Thom theorem now turns an actual signed framed
cobordism between bridge presentations directly into equality of their stable
sphere classes.  Consequently the remaining ledger realization contract no
longer needs to assert equality in a homotopy group: it only has to construct
the geometric cobordism implementing a certified finite event trace.
-/

noncomputable section

namespace Submission

variable {n : ℕ} {hn : 0 < n}

/-- The sharpened final contract.  Its only non-algebraic field constructs the
signed cobordism implementing a ledger trace. -/
structure BridgeLedgerCobordismData (n : ℕ) (hn : 0 < n) where
  realizeCobordism : ∀ {z z' : StableSpherePi n}
    (B : BridgeData n z) (B' : BridgeData n z')
    (V : TamedField B.fls) (V' : TamedField B'.fls),
    MorseLedgerTrace (B.northFrameLedger V) (B'.northFrameLedger V') →
      Nonempty (SignedFramedLevelCobordism B.fiberSign B'.fiberSign)
  zeroClass : StableSpherePi n
  oneClass : StableSpherePi n
  zero_ledger_value :
    ((chosenBridge hn zeroClass).northFrameLedger
      (chosenBridge hn zeroClass).canonicalTamedField).delta = 0
  one_ledger_value :
    ((chosenBridge hn oneClass).northFrameLedger
      (chosenBridge hn oneClass).canonicalTamedField).delta = 1

namespace BridgeLedgerCobordismData

/-- Inverse signed PT discharges the old equality-valued realization field. -/
def toBridgeLedgerRealizationData (D : BridgeLedgerCobordismData n hn) :
    BridgeLedgerRealizationData n hn where
  realize := by
    intro z z' B B' V V' trace
    obtain ⟨C⟩ := D.realizeCobordism B B' V V' trace
    exact B.eq_of_signedCobordism B' C
  zeroClass := D.zeroClass
  oneClass := D.oneClass
  zero_ledger_value := D.zero_ledger_value
  one_ledger_value := D.one_ledger_value

/-- The benchmark follows once the concrete finite event trace has been spliced
into one signed cobordism. -/
theorem pi_succ_sphere_n_mulEquiv_zmod_two_of_bridgeLedgerCobordism
    (D : BridgeLedgerCobordismData n hn)
    (x : UnitSphere (EuclideanSpace ℝ (Fin (n + 1)))) :
    Nonempty
      (HomotopyGroup.Pi (n + 1)
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) x ≃*
        Multiplicative (ZMod 2)) :=
  BridgeLedgerRealizationData.pi_succ_sphere_n_mulEquiv_zmod_two_of_bridgeLedgerRealization
    D.toBridgeLedgerRealizationData x

end BridgeLedgerCobordismData

end Submission
