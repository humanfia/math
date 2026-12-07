import Submission.ProductionMorseSaddleGeometryExistence
import Submission.ProductionMorseSaddlePairingExistence
import Submission.ProductionMorseSaddleFlipSecondRecoveryExistence

/-!
# Existence of the saddle pairing family, unconditionally

`ProductionMorseSaddleGeometryExistence` reduced the production saddle
frontier to two family-level inputs: `ProductionMorseSaddlePairingFamily`
(per chronological saddle event, the punctured critical-arc pairing data at
the chronological boundary radius) and `ProductionMorseSaddleTopologyFrameSupplies`.
This file discharges the first of the two unconditionally, by composing two
already-committed unconditional results:

* `ValueSeparatedSignedMorsePackage.chronologicalSaddleOrientedCutParity`
  (`ProductionMorseSaddleFlipSecondRecoveryExistence`) produces the oriented
  cut parity at every chronological saddle event, with no hypothesis beyond
  the event data itself.
* `ValueSeparatedSignedMorsePackage.nonempty_saddlePuncturedCriticalArcPairingData_of_parity`
  (`ProductionMorseSaddlePairingExistence`) turns that parity into the
  punctured critical-arc pairing data asked for by the family.

Composing the two at each event, with no further hypotheses, proves
`ProductionMorseSaddlePairingFamily a` for every `a`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

noncomputable section

namespace Submission

/-- **The saddle pairing family, unconditionally.**  Per chronological
saddle event, the punctured critical-arc pairing data at the chronological
boundary radius exists outright: the oriented cut parity is unconditional
(`chronologicalSaddleOrientedCutParity`), and the parity alone produces the
pairing data (`nonempty_saddlePuncturedCriticalArcPairingData_of_parity`). -/
theorem productionMorseSaddlePairingFamily (a : ℕ) :
    ProductionMorseSaddlePairingFamily a := by
  intro X Y S T C D t ht _hpositive hindex
  exact D.nonempty_saddlePuncturedCriticalArcPairingData_of_parity t ht hindex
    (D.chronologicalSaddleOrientedCutParity t ht hindex)

end Submission
