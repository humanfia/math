import Mathlib
import Submission.BridgeDeltaAssembly
import Submission.MorseLedgerGeometry

/-!
# Final bridge classification through realized Morse ledgers

`MorseLedger` has already proved that equality of the two-valued delta invariant
is equivalent to an abstract finite sequence of standard framed-circle moves.
This file isolates the remaining geometric assertion: realizing such a sequence
as Pontryagin--Thom cobordisms identifies the represented stable sphere classes.
It also states the two explicit value computations directly on the ledgers of the
chosen bridge representatives.  Everything else in the final classification is
derived here.
-/

noncomputable section

namespace Submission

variable {n : ℕ} {hn : 0 < n}

/-- The final geometric realization contract after all finite parity algebra has
been discharged. -/
structure BridgeLedgerRealizationData (n : ℕ) (hn : 0 < n) where
  /-- Every certified standard-move trace is realized by a framed cobordism, hence
  the inverse PT classes at its endpoints agree. -/
  realize : ∀ {z z' : StableSpherePi n}
    (B : BridgeData n z) (B' : BridgeData n z')
    (V : TamedField B.fls) (V' : TamedField B'.fls),
    MorseLedgerTrace (B.northFrameLedger V) (B'.northFrameLedger V') → z = z'
  zeroClass : StableSpherePi n
  oneClass : StableSpherePi n
  /-- The explicit once-twisted tube representative has ledger value zero:
  its frame class and the single component contribution cancel mod two. -/
  zero_ledger_value :
    ((chosenBridge hn zeroClass).northFrameLedger
      (chosenBridge hn zeroClass).canonicalTamedField).delta = 0
  /-- The explicit untwisted tube representative has ledger value one, coming
  from the single component term in `delta`. -/
  one_ledger_value :
    ((chosenBridge hn oneClass).northFrameLedger
      (chosenBridge hn oneClass).canonicalTamedField).delta = 1

namespace BridgeLedgerRealizationData

/-- Ledger realization separates arbitrary bridge representatives. -/
theorem separates (D : BridgeLedgerRealizationData n hn) {z z' : StableSpherePi n}
    (B : BridgeData n z) (B' : BridgeData n z')
    (hδ : B.northDelta = B'.northDelta) : z = z' := by
  let V := B.canonicalTamedField
  let V' := B'.canonicalTamedField
  have hframed : B.northFramedDelta V = B'.northFramedDelta V' := by
    rw [← B.northDelta_eq V, ← B'.northDelta_eq V']
    exact hδ
  obtain ⟨trace⟩ :=
    (B.nonempty_northLedgerTrace_iff B' V V').mpr hframed
  exact BridgeLedgerRealizationData.realize D B B' V V' trace

/-- The zero ledger computation is exactly the zero value required by the final
two-valued invariant. -/
theorem zero_value (D : BridgeLedgerRealizationData n hn) :
    stableNorthDelta hn D.zeroClass = Multiplicative.ofAdd 0 := by
  rw [stableNorthDelta_apply]
  apply congrArg Multiplicative.ofAdd
  let B := chosenBridge hn D.zeroClass
  let V := B.canonicalTamedField
  calc
    B.northDelta = B.northFramedDelta V := B.northDelta_eq V
    _ = (B.northFrameLedger V).delta := (B.northFrameLedger_delta V).symm
    _ = 0 := D.zero_ledger_value

/-- The once-twisted ledger computation gives the nonzero value. -/
theorem one_value (D : BridgeLedgerRealizationData n hn) :
    stableNorthDelta hn D.oneClass = Multiplicative.ofAdd 1 := by
  rw [stableNorthDelta_apply]
  apply congrArg Multiplicative.ofAdd
  let B := chosenBridge hn D.oneClass
  let V := B.canonicalTamedField
  calc
    B.northDelta = B.northFramedDelta V := B.northDelta_eq V
    _ = (B.northFrameLedger V).delta := (B.northFrameLedger_delta V).symm
    _ = 1 := D.one_ledger_value

/-- Discharge the previous final assembly contract from the sharper ledger-level
geometric data. -/
def toBridgeDeltaClassificationData (D : BridgeLedgerRealizationData n hn) :
    BridgeDeltaClassificationData n hn where
  separates := separates D
  zeroClass := D.zeroClass
  oneClass := D.oneClass
  zero_value := zero_value D
  one_value := one_value D

/-- The south-pole stable sphere classes are therefore classified by two values. -/
def toStableSphereClassification (D : BridgeLedgerRealizationData n hn) :
    StableSphereClassification n :=
  (toBridgeDeltaClassificationData D).toStableSphereClassification

/-- Once the remaining geometric realization data is constructed, the benchmark
statement at an arbitrary sphere basepoint follows with no further topology. -/
theorem pi_succ_sphere_n_mulEquiv_zmod_two_of_bridgeLedgerRealization
    (D : BridgeLedgerRealizationData n hn)
    (x : UnitSphere (EuclideanSpace ℝ (Fin (n + 1)))) :
    Nonempty
      (HomotopyGroup.Pi (n + 1)
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) x ≃*
        Multiplicative (ZMod 2)) :=
  pi_succ_sphere_n_mulEquiv_zmod_two_of_classification n
    (toStableSphereClassification D) x

end BridgeLedgerRealizationData

end Submission
