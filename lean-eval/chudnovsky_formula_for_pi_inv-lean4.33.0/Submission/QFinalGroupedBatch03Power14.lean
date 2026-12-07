import Submission.QFinalGroupedBatch03Power12

namespace Submission.Helpers

set_option maxRecDepth 10000000
set_option exponentiation.threshold 5000
set_option maxHeartbeats 0

def phi41GroupedPowerStates03_13 : List (Nat × Nat) :=
  eval% phi41GroupedAdvancePowerStatesFor
    phi41GroupedModuli03 12 phi41GroupedPowerStates03_12

theorem phi41GroupedPowerStates03_13_eq :
    phi41GroupedPowerStatesFor phi41GroupedModuli03 13 =
      phi41GroupedPowerStates03_13 := by
  rw [show 13 = 12 + 1 by omega,
    phi41GroupedPowerStatesFor_succ,
    phi41GroupedPowerStates03_12_eq]
  decide

def phi41GroupedPowerStates03_14 : List (Nat × Nat) :=
  eval% phi41GroupedAdvancePowerStatesFor
    phi41GroupedModuli03 13 phi41GroupedPowerStates03_13

theorem phi41GroupedPowerStates03_14_eq :
    phi41GroupedPowerStatesFor phi41GroupedModuli03 14 =
      phi41GroupedPowerStates03_14 := by
  rw [show 14 = 13 + 1 by omega,
    phi41GroupedPowerStatesFor_succ,
    phi41GroupedPowerStates03_13_eq]
  decide

def phi41GroupedPowerSeeds03 : List Nat :=
  eval% phi41GroupedPowerSeedsFromStates
    phi41GroupedModuli03 phi41GroupedPowerStates03_14

theorem phi41GroupedPowerSeeds03_eq :
    phi41GroupedPowerSeedsFor phi41GroupedModuli03 =
      phi41GroupedPowerSeeds03 := by
  rw [phi41GroupedPowerSeedsFor_eq,
    phi41GroupedPowerStates03_14_eq]
  decide

end Submission.Helpers
