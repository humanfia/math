import Mathlib
import Submission.TubeBridgeValues
import Submission.TubeExplicitOrbitClass

/-!
# Dimension-uniform values of the explicit tube bridges

This module is deliberately downstream of both `TubeBridgeValues` and the
intrinsic orbit computation, avoiding the older frame-module import cycle.
-/

noncomputable section

namespace Submission

/-- Transport bridge data together with its stable-class index across an
equality of dimensions. -/
def BridgeData.castDimension {n n' : ℕ} (h : n = n')
    {z : StableSpherePi n} (B : BridgeData n z) :
    BridgeData n' (stableSpherePiCast h z) := by
  subst n'
  exact B

/-- The intrinsic northern value is unchanged by a dimension equality cast. -/
@[simp] theorem BridgeData.castDimension_northDelta {n n' : ℕ} (h : n = n')
    {z : StableSpherePi n} (B : BridgeData n z) :
    (B.castDimension h).northDelta = B.northDelta := by
  subst n'
  rfl

/-- Dimension-uniform form of the explicit affine tube bridge. -/
def tubeExplicitBridgeInDim (n : ℕ) (h2 : 2 ≤ n) (k : ℕ) :
    BridgeData n (tubeTwistStableClass n h2 k) := by
  let hdim : n - 2 + 2 = n := Nat.sub_add_cancel h2
  exact (tubeExplicitBridge (m := n - 2) k).castDimension hdim

/-- The dimension-uniform explicit bridge has the expected northern invariant. -/
@[simp] theorem tubeExplicitBridgeInDim_northDelta
    (n : ℕ) (h2 : 2 ≤ n) (k : ℕ) :
    (tubeExplicitBridgeInDim n h2 k).northDelta = (k : ZMod 2) := by
  rw [tubeExplicitBridgeInDim, BridgeData.castDimension_northDelta]
  exact tubeExplicitBridge_northDelta (m := n - 2) k

/-- Its actual canonical northern ledger has the same explicit value. -/
@[simp] theorem tubeExplicitBridgeInDim_ledger_delta
    (n : ℕ) (h2 : 2 ≤ n) (k : ℕ) :
    ((tubeExplicitBridgeInDim n h2 k).northFrameLedger
      (tubeExplicitBridgeInDim n h2 k).canonicalTamedField).delta =
        (k : ZMod 2) := by
  let B := tubeExplicitBridgeInDim n h2 k
  let V := B.canonicalTamedField
  calc
    (B.northFrameLedger V).delta = B.northFramedDelta V :=
      B.northFrameLedger_delta V
    _ = B.northDelta := (B.northDelta_eq V).symm
    _ = (k : ZMod 2) := tubeExplicitBridgeInDim_northDelta n h2 k

/-- Explicit bridge witness for value zero. -/
def tubeExplicitDeltaZeroBridge (n : ℕ) (h2 : 2 ≤ n) :
    BridgeData n (tubeDeltaZeroClass n h2) :=
  tubeExplicitBridgeInDim n h2 0

/-- Explicit bridge witness for value one. -/
def tubeExplicitDeltaOneBridge (n : ℕ) (h2 : 2 ≤ n) :
    BridgeData n (tubeDeltaOneClass n h2) :=
  tubeExplicitBridgeInDim n h2 1

@[simp] theorem tubeExplicitDeltaZeroBridge_ledger_value
    (n : ℕ) (h2 : 2 ≤ n) :
    ((tubeExplicitDeltaZeroBridge n h2).northFrameLedger
      (tubeExplicitDeltaZeroBridge n h2).canonicalTamedField).delta = 0 := by
  change ((tubeExplicitBridgeInDim n h2 0).northFrameLedger
    (tubeExplicitBridgeInDim n h2 0).canonicalTamedField).delta = 0
  exact tubeExplicitBridgeInDim_ledger_delta n h2 0

@[simp] theorem tubeExplicitDeltaOneBridge_ledger_value
    (n : ℕ) (h2 : 2 ≤ n) :
    ((tubeExplicitDeltaOneBridge n h2).northFrameLedger
      (tubeExplicitDeltaOneBridge n h2).canonicalTamedField).delta = 1 := by
  change ((tubeExplicitBridgeInDim n h2 1).northFrameLedger
    (tubeExplicitBridgeInDim n h2 1).canonicalTamedField).delta = 1
  exact tubeExplicitBridgeInDim_ledger_delta n h2 1

end Submission
