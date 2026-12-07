import Submission.ConcreteConfigurationMorseReduction

/-!
# Minimal geometric core for the class-zero saddle

`ConcreteConfigurationMorseReduction.ZeroPairSaddleModel` deliberately records
the final signed object used by the finite reducer.  For constructing that
object, however, its sign data are not additional geometry: the required
source and target are all-positive, so the constant function `1` supplies both
endpoint signs and their extension across the whole pair of pants.

This file removes that bookkeeping from the remaining construction problem.
`UnsignedZeroPairSaddleCore` asks only for

* one spatially flat *unsigned* framed cobordism;
* tamed fields computing the two exact endpoint ledgers `[0, 0]` and `[1]`.

Everything else -- signed endpoint states, positivity, the nonvanishing
space-time label, and the final `ZeroPairSaddleModel` -- is constructed below.
Thus any future explicit twisted-Cassini calculation has a small, exact target
and cannot accidentally hide a sign-extension assumption.
-/

set_option autoImplicit false

noncomputable section

namespace Submission
namespace ConcreteConfigurationMorseReduction

open Set Function

variable (m : ℕ)

/-- The genuinely geometric remainder of an all-positive `0,0 -> 1` saddle.

The endpoint presentations are the literal endpoints of `cobordism`, so no
endpoint equality or transport field is included.  Spatial flatness is stated
against the same compact-birth background used by all other concrete moves.
-/
structure UnsignedZeroPairSaddleCore where
  cobordism : FramedLevelCobordism (m + 2)
  sourceField : TamedField cobordism.X₀
  targetField : TamedField cobordism.X₁
  sourceLedger :
    (FiberSign.allPositive cobordism.X₀).positiveFrameLedger sourceField =
      [(0 : ZMod 2), 0]
  targetLedger :
    (FiberSign.allPositive cobordism.X₁).positiveFrameLedger targetField =
      [(1 : ZMod 2)]
  center : EuclideanSpace ℝ (Fin (m + 3))
  radius : ℝ
  radius_nonneg : 0 ≤ radius
  flatOutside : cobordism.SpatialFlatOutside
    (compactBackground m) center radius

namespace UnsignedZeroPairSaddleCore

/-- The incoming exact ledger state; its sign is definitionally constant
positive. -/
def sourceState (K : UnsignedZeroPairSaddleCore m) :
    SignedLedgerState (m + 2) [(0 : ZMod 2), 0] where
  X := K.cobordism.X₀
  sign := FiberSign.allPositive K.cobordism.X₀
  field := K.sourceField
  ledger_eq := K.sourceLedger

/-- The outgoing exact ledger state; its sign is definitionally constant
positive. -/
def targetState (K : UnsignedZeroPairSaddleCore m) :
    SignedLedgerState (m + 2) [(1 : ZMod 2)] where
  X := K.cobordism.X₁
  sign := FiberSign.allPositive K.cobordism.X₁
  field := K.targetField
  ledger_eq := K.targetLedger

/-- Constant `1` turns the unsigned pair of pants into the required signed
cobordism.  No further extension theorem or choice is involved. -/
def signedCobordism (K : UnsignedZeroPairSaddleCore m) :
    SignedFramedLevelCobordism K.sourceState.sign K.targetState.sign where
  cobordism := K.cobordism
  source_eq := rfl
  target_eq := rfl
  toFun := fun _ => 1
  continuous := continuous_const
  nonzero := by simp
  collar_zero := by simp [sourceState, FiberSign.allPositive]
  collar_one := by simp [targetState, FiberSign.allPositive]

/-- The reduced unsigned contract fills the exact residual model consumed by
the deterministic finite Morse reducer. -/
def toZeroPairSaddleModel (K : UnsignedZeroPairSaddleCore m) :
    ZeroPairSaddleModel m where
  source := K.sourceState
  target := K.targetState
  source_positive := by
    intro x hx
    simp [sourceState, FiberSign.allPositive]
  target_positive := by
    intro x hx
    simp [targetState, FiberSign.allPositive]
  cobordism := K.signedCobordism
  center := K.center
  radius := K.radius
  radius_nonneg := K.radius_nonneg
  flatOutside := by
    change K.cobordism.SpatialFlatOutside
      (compactBackground m) K.center K.radius
    exact K.flatOutside

theorem nonempty_zeroPairSaddleModel (K : UnsignedZeroPairSaddleCore m) :
    Nonempty (ZeroPairSaddleModel m) :=
  ⟨K.toZeroPairSaddleModel⟩

end UnsignedZeroPairSaddleCore

end ConcreteConfigurationMorseReduction
end Submission

