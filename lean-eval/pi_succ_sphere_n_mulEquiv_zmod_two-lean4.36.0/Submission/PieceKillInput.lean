import Mathlib
import Submission.PieceKillSaddle

/-!
# Assembling `StandardCircleMoveKit.PieceKillInput`

Two of the three residual geometric interfaces of
`StandardCircleMoveKit.PieceKillInput` are discharged in this development:

* `oneKill` by `PieceKill.exists_oneKill` — the harmonized class-one tube
  circle is literally of the tube form `PieceKill.level (oneParams m) 0`, and
  the tube-form comparison cobordism `PieceKill.signedCob` collapses it onto
  the compact birth circle inside the spatial ball of radius `5/2`;
* `saddleTargetKill` by `PieceKill.exists_saddleTargetKill` — the harmonized
  pants target is joined to the harmonized reflected tube by the reversed
  fixed-fiber comparison homotopy, and the reflected tube is of the tube form
  `PieceKill.level (reflParams m hm) 0`.

The remaining field `splitToOne` is recorded here as an explicit hypothesis.
After `flatConfigOfLedgers_eq_zeroSplit` it is exactly

`SignedConnector (StandardCircleLedgerConfiguration.zeroSplit k).sign`
`  (DiagonalStandardConfiguration.one (k + 1)).sign`

i.e. the split (one positive, one negative component) compact Hopf link is
signed cobordant to the harmonized once-twisted explicit bridge.  Both sides
carry positive ledger `[0]` and negative ledger `[0]`; what is missing is the
geometry, not the bookkeeping.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

namespace Submission
namespace PieceKill

/-- The `[0] / [0]` standard circle configuration is the single split
class-zero Hopf pair. -/
theorem flatConfigOfLedgers_eq_zeroSplit (k : ℕ) (hm : 0 < k + 1) :
    StandardCircleLedgerConfiguration.flatConfigOfLedgers (k + 1) hm
        [(0 : ZMod 2)] [(0 : ZMod 2)] =
      StandardCircleLedgerConfiguration.zeroSplit k := by
  show StandardCircleLedgerConfiguration.flatConfigOfLedgersSucc k
    [(0 : ZMod 2)] [(0 : ZMod 2)] = _
  have h01 : ([(0 : ZMod 2)]).count (1 : ZMod 2) = 0 := by decide
  have h00 : ([(0 : ZMod 2)]).count (0 : ZMod 2) = 1 := by decide
  show FlatSignedConfiguration.assemble _ _
    (StandardCircleLedgerConfiguration.pieces k
      [(0 : ZMod 2)] [(0 : ZMod 2)]) = _
  rw [StandardCircleLedgerConfiguration.pieces, h01, h00]
  norm_num

/-- **The two bare kill connectors are discharged.**  Only the split
identification remains as an input. -/
theorem pieceKillInput_of_splitToOne (m : ℕ) (hm : 0 < m)
    (split : SignedConnector
      (StandardCircleLedgerConfiguration.flatConfigOfLedgers m hm
        [(0 : ZMod 2)] [(0 : ZMod 2)]).sign
      (DiagonalStandardConfiguration.one m).sign) :
    StandardCircleMoveKit.PieceKillInput m hm where
  oneKill := exists_oneKill m hm
  saddleTargetKill := exists_saddleTargetKill m hm
  splitToOne := split

/-- The same statement with the source already reduced to the split Hopf
pair. -/
theorem pieceKillInput_of_split (k : ℕ) (hm : 0 < k + 1)
    (split : SignedConnector
      (StandardCircleLedgerConfiguration.zeroSplit k).sign
      (DiagonalStandardConfiguration.one (k + 1)).sign) :
    StandardCircleMoveKit.PieceKillInput (k + 1) hm := by
  apply pieceKillInput_of_splitToOne
  rw [flatConfigOfLedgers_eq_zeroSplit k hm]
  exact split

end PieceKill
end Submission

